import MixedLoewner.AngularJetChange

/-! Invariance of differential subresultants in a coordinate chart centered
at the point of evaluation. The input-jet change is triangular in the test
monomials. The output jets change separately in the two operator blocks. -/
noncomputable section
open Matrix Finset Filter
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

private theorem regularN {p : Row} {x : ℝ} (h : RegularAt p x) (m : ℕ) : RegularAt (prolongN m p) x := by
  induction m with
  | zero => exact h
  | succ m ih => rw [prolongN_succ]; exact regular_prolong ih

private theorem boundN {p : Row} {d : ℕ} (h : Bounded p d) (m : ℕ) : Bounded (prolongN m p) (d+m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro j hj
    rw [prolongN_succ]
    cases j with
    | zero => omega
    | succ j => funext z; simp [prolong, ih (j+1) (by omega),ih j (by omega)]

private theorem evaluateN (m d : ℕ) {p : Row} {x : ℝ} {f : ℝ → ℝ}
    (hp : RegularAt p x) (hb : Bounded p d) (hf : AnalyticAt ℝ f x) :
    iteratedDeriv m (applyRow d p f) =ᶠ[𝓝 x] applyRow (d+m) (prolongN m p) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,prolongN_succ]
    exact ih.deriv.trans (applyRow_prolong (d+m) (regularN hp m) (boundN hb m) hf).symm

private def idx {k : ℕ} (j : Fin k ⊕ Fin k) : ℕ := (finSumFinEquiv j).val
private def exponent (d : ℕ) {k : ℕ} (j : Fin k ⊕ Fin k) : ℕ := d+k-1-idx j
private def imatrix (d k : ℕ) (x : ℝ) (φ : Fin k ⊕ Fin k → ℝ → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun r j => iteratedDeriv (exponent d r) (φ j) x

private def single {k : ℕ} (p : Row) (x : ℝ) (r : Fin k) (j : Fin k ⊕ Fin k) :=
  if r.val ≤ idx j then prolongN (k-1-r.val) p (idx j-r.val) x else 0

private theorem evaluate_cut (d k : ℕ) (hk : k≤d) {p : Row} {f : ℝ → ℝ} {x : ℝ}
    (hp : RegularAt p x) (hb : Bounded p d) (hf : AnalyticAt ℝ f x)
    (hz : ∀ h < d-k, iteratedDeriv h f x=0) (r : Fin k) :
    iteratedDeriv r.rev.val (applyRow d p f) x =
      ∑ j : Fin k ⊕ Fin k, single p x r j * iteratedDeriv (exponent d j) f x := by
  let L := k-1-r.val
  let A := prolongN L p
  let w (j : ℕ) := A j x * iteratedDeriv (d+L-j) f x
  let u (c : ℕ) := (if r.val ≤ c then A (c-r.val) x else 0) * iteratedDeriv (d+k-1-c) f x
  have hr := r.isLt
  have hL : r.rev.val=L := by simp only [L,Fin.val_rev]; omega
  rw [hL,(evaluateN L d hp hb hf).self_of_nhds]
  change ∑ i ∈ range (d+L+1), w i = ∑ j : Fin k ⊕ Fin k, u (finSumFinEquiv j).val
  rw [Equiv.sum_comp finSumFinEquiv (fun c => u c.val),Fin.sum_univ_eq_sum_range u]
  have cut : ∑ c ∈ Ico r.val (k+k), u c = ∑ c ∈ range (k+k), u c := by
    apply Finset.sum_subset (fun c hc => mem_range.mpr (mem_Ico.mp hc).2)
    intro c hc hn
    have h : ¬r.val≤c := fun h => hn (mem_Ico.mpr ⟨h,mem_range.mp hc⟩)
    simp [u,h]
  rw [←cut,sum_Ico_eq_sum_range]
  have idx' (i : ℕ) : u (r.val+i)=w i := by
    simp [u,w,show d+k-1-(r.val+i) = d+L-i by dsimp [L];omega]
  simp only [idx']
  symm
  apply Finset.sum_subset (Finset.range_mono (by dsimp [L];omega))
  intro i hi hn
  have hi' := Finset.mem_range.mp hi
  rw [Finset.mem_range] at hn
  have h : d+L-i < d-k := by dsimp [L] at *; omega
  simp [w,hz _ h]

private def omatrix (k : ℕ) (P Q : ℝ → ℝ) (τ : ℝ → ℝ) (x : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fromBlocks (fun r s : Fin k => changeJet P τ r.rev.val s.rev.val x) 0 0
    (fun r s : Fin k => changeJet Q τ r.rev.val s.rev.val x)

private theorem omatrix_det (k : ℕ) (P Q τ : ℝ → ℝ) (x : ℝ) (hP : P x=1) (hQ : Q x=1) (hτ : deriv τ x=1) :
    (omatrix k P Q τ x).det = 1 := by
  have det (a : ℝ → ℝ) (ha : a x=1) : (show Matrix (Fin k) (Fin k) ℝ from fun r s => changeJet a τ r.rev.val s.rev.val x).det = 1 := by
    let M : Matrix (Fin k) (Fin k) ℝ := fun r s => changeJet a τ r.rev.val s.rev.val x
    have hM : M.BlockTriangular id := fun i j h => congrFun (changeJet_above _ _ _ _ (Fin.rev_lt_rev.mpr h)) x
    change M.det=1
    rw [Matrix.det_of_upperTriangular hM]
    simp only [M,changeJet_diag,ha,hτ,one_pow,one_mul,Finset.prod_const_one]
  rw [omatrix,Matrix.det_fromBlocks_zero₂₁,det P hP,det Q hQ,one_mul]

private theorem output_span {k : ℕ} {a τ f : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hτ : AnalyticAt ℝ τ x) (hf : AnalyticAt ℝ f (τ x)) (r : Fin k) :
    iteratedDeriv r.rev.val (fun z => a z*f (τ z)) x =
      ∑ s : Fin k, changeJet a τ r.rev.val s.rev.val x * iteratedDeriv s.rev.val f (τ x) := by
  rw [iterated_coordinate_product ha hτ hf]
  let u (i : ℕ) := changeJet a τ r.rev.val i x * iteratedDeriv i f (τ x)
  change ∑ i ∈ range (r.rev.val+1), u i = ∑ s : Fin k, u s.rev.val
  have hsum : (∑ s : Fin k, u s.rev.val) = ∑ s : Fin k, u s.val :=
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k)) (fun i => u i.val)
  rw [hsum,Fin.sum_univ_eq_sum_range u]
  apply Finset.sum_subset (Finset.range_mono r.rev.isLt)
  intro i _ hi
  have h : r.rev.val < i := by rw [mem_range] at hi; omega
  exact mul_eq_zero_of_left (congrFun (changeJet_above _ _ _ _ h) x) _

/-- At a chart center, amplitude and speed one imply determinant equality.
The two operator actions only have to agree on the indicated finite family
of divided powers. P and Q are allowed to have different output amplitudes. -/
theorem delta_centered_gauge (d k : ℕ) (hk : k≤d) (P Q p q : Row) (x : ℝ)
    (g a b τ : ℝ → ℝ) (hg : AnalyticAt ℝ g x) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (ht : AnalyticAt ℝ τ x) (hg0 : g x=1) (ha0 : a x=1) (hb0 : b x=1) (ht1 : deriv τ x=1)
    (rp : RegularAt p (τ x)) (rq : RegularAt q (τ x)) (rP : RegularAt P x) (rQ : RegularAt Q x)
    (bp : Bounded p d) (bq : Bounded q d) (bP : Bounded P d) (bQ : Bounded Q d)
    (f : Fin k ⊕ Fin k → ℝ → ℝ) (hf : ∀ j, AnalyticAt ℝ (f j) (τ x))
    (jet : ∀ j h, iteratedDeriv h (f j) (τ x) = if h=d+k-1-(finSumFinEquiv j).val then 1 else 0)
    (hp : ∀ j, applyRow d P (fun z => g z*f j (τ z)) =ᶠ[𝓝 x] fun z => a z*applyRow d p (f j) (τ z))
    (hq : ∀ j, applyRow d Q (fun z => g z*f j (τ z)) =ᶠ[𝓝 x] fun z => b z*applyRow d q (f j) (τ z)) :
    delta k P Q x = delta k p q (τ x) := by
  let T (j : Fin k ⊕ Fin k) (z : ℝ) := g z*f j (τ z)
  let J := imatrix d k x T
  have exp_ge (j : Fin k ⊕ Fin k) : d-k≤exponent d j := by
    have hj := (finSumFinEquiv j).isLt; dsimp [exponent,idx]; omega
  have exp_inj : Function.Injective (@exponent d k) := by
    intro u v h; apply finSumFinEquiv.injective; apply Fin.ext
    have hu := (finSumFinEquiv u).isLt; have hv := (finSumFinEquiv v).isLt
    dsimp [exponent,idx] at h; omega
  have jT (m : ℕ) (j : Fin k ⊕ Fin k) : iteratedDeriv m (T j) x = changeJet g τ m (exponent d j) x :=
    changeJet_test hg ht (hf j) (jet j) m
  have Jdet : J.det=1 := by
    have tr : J.BlockTriangular (fun j => finSumFinEquiv j) := by
      intro i j hj
      change iteratedDeriv (exponent d i) (T j) x = 0
      rw [jT]; apply congrFun (changeJet_above _ _ _ _ ?_) x
      have hi := (finSumFinEquiv i).isLt; have hj' := (finSumFinEquiv j).isLt
      change (finSumFinEquiv j).val < (finSumFinEquiv i).val at hj
      dsimp [exponent,idx]; omega
    let S := J.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have ts : S.BlockTriangular id := by
      intro i j hij
      apply tr
      simpa using hij
    rw [←Matrix.det_submatrix_equiv_self finSumFinEquiv.symm J,Matrix.det_of_upperTriangular ts]
    apply Finset.prod_eq_one
    intro i _
    change iteratedDeriv (exponent d _) (T _) x = 1
    rw [jT,changeJet_diag,hg0,ht1,one_pow,one_mul]
  have test (R : Row) (hR : RegularAt R (τ x)) (hBR : Bounded R d) (r : Fin k) (j : Fin k ⊕ Fin k) :
      iteratedDeriv r.rev.val (applyRow d R (f j)) (τ x) = single R (τ x) r j := by
    rw [evaluate_cut d k hk hR hBR (hf j) (fun h hh => by rw [jet]; exact if_neg (by have := exp_ge j; change h ≠ exponent d j; omega))]
    simp_rw [jet]
    have condition (i : Fin k ⊕ Fin k) : (exponent d i = d+k-1-(finSumFinEquiv j).val) ↔ i=j := exp_inj.eq_iff
    simp [condition]
  have line (R r₀ : Row) (c : ℝ → ℝ) (hR : RegularAt R x) (hbR : Bounded R d)
      (hrow : RegularAt r₀ (τ x)) (hbr : Bounded r₀ d) (hc : AnalyticAt ℝ c x)
      (he : ∀ j, applyRow d R (T j) =ᶠ[𝓝 x] fun z => c z * applyRow d r₀ (f j) (τ z))
      (r : Fin k) (j : Fin k ⊕ Fin k) :
      (∑ i : Fin k ⊕ Fin k, single R x r i * J i j) = ∑ s : Fin k, changeJet c τ r.rev.val s.rev.val x * single r₀ (τ x) s j := by
    have hlow (h : ℕ) (hh : h < d-k) : iteratedDeriv h (T j) x = 0 := by
      rw [jT]; exact congrFun (changeJet_above _ _ _ _ (hh.trans_le (exp_ge j))) x
    change (∑ i : Fin k ⊕ Fin k, single R x r i * iteratedDeriv (exponent d i) (T j) x) = _
    rw [← evaluate_cut d k hk (f:=T j) hR hbR (hg.fun_mul ((hf j).comp ht)) hlow r,
      (he j).iteratedDeriv_eq r.rev.val,output_span hc ht (applyRow_regular d hrow (hf j))]
    simp_rw [test r₀ hrow hbr _ j]
  have prod : minorMatrix k P Q x * J = omatrix k a b τ x * minorMatrix k p q (τ x) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type (f:=fun s => omatrix k a b τ x i s * minorMatrix k p q (τ x) s j)]
    cases i with
    | inl r =>
      simpa only [omatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero] using line P p a rP bP rp bp ha hp r j
    | inr r =>
      simpa only [omatrix,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,sum_const_zero,zero_add] using line Q q b rQ bQ rq bq hb hq r j
  have eq := congrArg Matrix.det prod
  simpa only [Matrix.det_mul,Jdet,omatrix_det k a b τ x ha0 hb0 ht1,mul_one,one_mul,delta] using eq

end MixedLoewner.AngularSubresultant
