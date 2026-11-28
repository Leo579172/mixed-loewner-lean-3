import MixedLoewner.AngularSubresultantBase

/-! Changes of the two coefficient rows of an ordinary differential
subresultant by a matrix of variable analytic functions. -/
noncomputable section
open Matrix Finset Filter
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

abbrev RegularAt (p : Row) (t : ℝ) := ∀ i, AnalyticAt ℝ (p i) t

private def extendRow (p : Row) (j : ℤ) : ℝ → ℝ := if j < 0 then 0 else p j.toNat

private theorem ext_step (p : Row) (j : ℤ) (t : ℝ) :
    extendRow (prolong p) (j+1) t = extendRow p (j+1) t + deriv (extendRow p j) t := by
  rcases j with n | n
  · simp [extendRow,prolong,show ¬(n:ℤ)+1<0 by omega,show ¬(n:ℤ)<0 by omega]
  · cases n with
    | zero => simp [extendRow,prolong]
    | succ n => have h : (Int.negSucc (n+1))+1 < 0 := by omega
                simp [extendRow,h]

private def level (m : ℕ) (p : Row) (j : ℤ) : ℝ → ℝ := extendRow (prolongN m p) (j+m)

private theorem level_succ (m : ℕ) (p : Row) (j : ℤ) (t : ℝ) :
    level (m+1) p j t = level m p (j+1) t + deriv (level m p j) t := by
  simpa [level,prolongN_succ,add_assoc,add_comm,add_left_comm] using ext_step (prolongN m p) (j+m) t

private theorem level_an {p : Row} {t : ℝ} (hp : RegularAt p t) (m : ℕ) (j : ℤ) :
    AnalyticAt ℝ (level m p j) t := by
  induction m generalizing j with
  | zero => dsimp [level,extendRow]; split <;> first | exact analyticAt_const | exact hp _
  | succ m ih =>
    rw [show level (m+1) p j = fun x => level m p (j+1) x + deriv (level m p j) x from
      funext (level_succ m p j)]
    exact (ih _).fun_add (ih _).deriv

private def weight (a : ℝ → ℝ) : ℕ → ℕ → (ℝ → ℝ)
  | 0,0 => a
  | 0,_+1 => 0
  | m+1,0 => deriv (weight a m 0)
  | m+1,i+1 => fun t => deriv (weight a m (i+1)) t + weight a m i t

private theorem weight_hi (a : ℝ → ℝ) (m i : ℕ) (h : m < i) : weight a m i = 0 := by
  induction m generalizing i with
  | zero => cases i <;> simp_all [weight]
  | succ m ih => cases i with
    | zero => omega
    | succ i => funext t; simp [weight,ih i (by omega),ih (i+1) (by omega)]

private theorem weight_diag (a : ℝ → ℝ) (m : ℕ) : weight a m m = a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [weight,weight_hi a m (m+1) (by omega),ih]

private theorem weight_an {a : ℝ → ℝ} {t : ℝ} (ha : AnalyticAt ℝ a t) (m i : ℕ) :
    AnalyticAt ℝ (weight a m i) t := by
  induction m generalizing i with
  | zero => cases i <;> first | exact ha | exact analyticAt_const
  | succ m ih => cases i with
    | zero => exact (ih 0).deriv
    | succ i => exact (ih (i+1)).deriv.fun_add (ih i)

private theorem weight_sum (a : ℝ → ℝ) (m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ range (m+2), weight a (m+1) i t * v i =
      (∑ i ∈ range (m+1), deriv (weight a m i) t * v i) +
      ∑ i ∈ range (m+1), weight a m i t * v (i+1) := by
  let d (i : ℕ) := deriv (weight a m i) t
  let b (i : ℕ) := if i=0 then 0 else weight a m (i-1) t
  have h (i : ℕ) : weight a (m+1) i t = d i + b i := by cases i <;> simp [d,b,weight]
  simp_rw [h,add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ]
    simp [d,weight_hi a m (m+1) (by omega)]
  · rw [Finset.sum_range_succ']
    simp [b]

private theorem level_scale {t : ℝ} (a : ℝ → ℝ) (p : Row) (ha : AnalyticAt ℝ a t)
    (hp : RegularAt p t) (m : ℕ) (j : ℤ) :
    level m (scale a p) j =ᶠ[𝓝 t] fun x => ∑ i ∈ range (m+1), weight a m i x * level i p j x := by
  induction m generalizing j with
  | zero =>
    apply Filter.Eventually.of_forall; intro x
    simp [level,extendRow,scale,weight]; split <;> first | rfl | simp
  | succ m ih =>
    have an : ∀ᶠ x in 𝓝 t, ∀ i ∈ range (m+1), AnalyticAt ℝ (weight a m i) x ∧
        AnalyticAt ℝ (level i p j) x := (Filter.eventually_all_finset _).mpr fun i _ =>
      (weight_an ha m i).eventually_analyticAt.and (level_an hp i j).eventually_analyticAt
    filter_upwards [ih (j+1),(ih j).deriv,an] with x h1 h2 hx
    have hd := (HasDerivAt.sum (u:=range (m+1)) fun i hi =>
      (hx i hi).1.differentiableAt.hasDerivAt.mul (hx i hi).2.differentiableAt.hasDerivAt).deriv
    rw [level_succ,h1,h2,weight_sum]
    simp only [Pi.mul_apply] at hd
    rw [hd]
    simp_rw [level_succ]
    simp only [mul_add,Finset.sum_add_distrib]
    ring

private theorem level_add {p q : Row} {t : ℝ} (hp : RegularAt p t) (hq : RegularAt q t)
    (m : ℕ) (j : ℤ) : level m (p+q) j =ᶠ[𝓝 t] fun x => level m p j x + level m q j x := by
  induction m generalizing j with
  | zero =>
    apply Filter.Eventually.of_forall; intro x
    dsimp [level,extendRow]; split <;> simp
  | succ m ih =>
    filter_upwards [ih (j+1),(ih j).deriv,(level_an hp m j).eventually_analyticAt,
       (level_an hq m j).eventually_analyticAt] with x h1 h2 hp' hq'
    simp only [level_succ,h1,h2,(hp'.differentiableAt.hasDerivAt.add hq'.differentiableAt.hasDerivAt).deriv]
    ring

/-- Prolongation is additive as a germ whenever the component germs are analytic. -/
theorem prolongN_add {p q : Row} {t : ℝ} (hp : RegularAt p t) (hq : RegularAt q t) (m j : ℕ) :
    prolongN m (p+q) j =ᶠ[𝓝 t] fun x => prolongN m p j x + prolongN m q j x := by
  simpa [level,extendRow,not_lt.mpr (Int.natCast_nonneg j)] using level_add hp hq m ((j:ℤ)-m)

private def oneRow {k : ℕ} (p : Row) (t : ℝ) (r : Fin k) (j : Fin k ⊕ Fin k) :=
  if r.val ≤ (finSumFinEquiv j).val then
    prolongN (k-1-r.val) p ((finSumFinEquiv j).val-r.val) t else 0

private theorem oneRow_level {k : ℕ} (p : Row) (t : ℝ) (r : Fin k) (j : Fin k ⊕ Fin k) :
    oneRow p t r j = level r.rev.val p ((finSumFinEquiv j).val+1-(k:ℤ)) t := by
  let v := (finSumFinEquiv j).val
  change (if r.val ≤ v then prolongN (k-1-r.val) p (v-r.val) t else 0) = _
  have hr := r.isLt
  have h : k-1-r.val = r.rev.val := by simp [Fin.val_rev]; omega
  have h' : (v:ℤ)+1-k+r.rev.val = (v:ℤ)-r.val := by rw [Fin.val_rev]; omega
  change _ = extendRow (prolongN r.rev.val p) ((v:ℤ)+1-k+r.rev.val) t
  rw [h',h]
  by_cases he : r.val ≤ v
  · simp [extendRow,he,show ¬(v:ℤ)-r.val<0 by omega,Int.toNat_sub]
  · simp [extendRow,he,show (v:ℤ)-r.val<0 by omega]

private def block {k : ℕ} (a : ℝ → ℝ) (t : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun r s => weight a r.rev.val s.rev.val t

private theorem oneRow_scale {k : ℕ} (a : ℝ → ℝ) (p : Row) (t : ℝ) (r : Fin k) (j : Fin k ⊕ Fin k)
    (ha : AnalyticAt ℝ a t) (hp : RegularAt p t) :
    oneRow (scale a p) t r j = ∑ s : Fin k, block a t r s * oneRow p t s j := by
  let v : ℤ := (finSumFinEquiv j).val+1-(k:ℤ)
  let f (i : ℕ) := weight a r.rev.val i t * level i p v t
  simp only [oneRow_level,block]
  change level r.rev.val (scale a p) v t = ∑ s : Fin k, f s.rev.val
  rw [(level_scale a p ha hp r.rev.val v).self_of_nhds]
  change ∑ i ∈ range (r.rev.val+1), f i = ∑ s : Fin k, f s.rev.val
  have hsum : (∑ s : Fin k, f s.rev.val) = ∑ s : Fin k, f s.val :=
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k)) (fun i => f i.val)
  rw [hsum, Fin.sum_univ_eq_sum_range f]
  apply Finset.sum_subset (Finset.range_mono (by have := r.rev.isLt; omega))
  intro i _ hi
  have h : r.rev.val < i := by rw [Finset.mem_range] at hi; omega
  exact mul_eq_zero_of_left (congrFun (weight_hi a _ _ h) t) _

private theorem oneRow_add {k : ℕ} {p q : Row} {t : ℝ} (hp : RegularAt p t) (hq : RegularAt q t)
    (r : Fin k) (j : Fin k ⊕ Fin k) : oneRow (p+q) t r j = oneRow p t r j + oneRow q t r j := by
  simp only [oneRow_level]
  exact (level_add hp hq _ _).self_of_nhds

private def rank {k : ℕ} : Fin k ⊕ Fin k → Fin k := Sum.elim id id

private def basisMatrix (k : ℕ) (a b c d : ℝ → ℝ) (t : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (block a t) (block b t) (block c t) (block d t)

private theorem basis_mul (k : ℕ) (a b c d : ℝ → ℝ) (p q : Row) (t : ℝ)
    (ha : AnalyticAt ℝ a t) (hb : AnalyticAt ℝ b t) (hc : AnalyticAt ℝ c t) (hd : AnalyticAt ℝ d t)
    (hp : RegularAt p t) (hq : RegularAt q t) :
    minorMatrix k (scale a p+scale b q) (scale c p+scale d q) t =
      basisMatrix k a b c d t * minorMatrix k p q t := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  cases i with
  | inl r =>
    change oneRow (scale a p+scale b q) t r j =
      (∑ s : Fin k, block a t r s * oneRow p t s j) + ∑ s : Fin k, block b t r s * oneRow q t s j
    rw [oneRow_add (p:=scale a p) (q:=scale b q) (fun i => ha.mul (hp i)) (fun i => hb.mul (hq i)),
      oneRow_scale _ _ _ _ _ ha hp,oneRow_scale _ _ _ _ _ hb hq]
  | inr r =>
    change oneRow (scale c p+scale d q) t r j =
      (∑ s : Fin k, block c t r s * oneRow p t s j) + ∑ s : Fin k, block d t r s * oneRow q t s j
    rw [oneRow_add (p:=scale c p) (q:=scale d q) (fun i => hc.mul (hp i)) (fun i => hd.mul (hq i)),
      oneRow_scale _ _ _ _ _ hc hp,oneRow_scale _ _ _ _ _ hd hq]

private def fibre {k : ℕ} (i : Fin k) : Fin 2 ≃ {j : Fin k ⊕ Fin k // rank j = i} where
  toFun j := if j=0 then ⟨Sum.inl i,rfl⟩ else ⟨Sum.inr i,rfl⟩
  invFun j := j.val.elim (fun _ => 0) (fun _ => 1)
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | inl s => change s=i at hj; subst i; rfl
    | inr s => change s=i at hj; subst i; rfl

private theorem basis_det (k : ℕ) (a b c d : ℝ → ℝ) (t : ℝ) :
    (basisMatrix k a b c d t).det = (a t*d t-b t*c t)^k := by
  let M := basisMatrix k a b c d t
  have zero {r s : Fin k} (h : s < r) (a : ℝ → ℝ) : block a t r s = 0 := by
    have h' : r.rev.val < s.rev.val := (Fin.rev_lt_rev).mpr h
    exact congrFun (weight_hi a _ _ h') t
  have tri : M.BlockTriangular rank := by
    intro u v h
    cases u <;> cases v <;> exact zero h _
  have im : univ.image (@rank k) = univ := by
    ext r; simp only [mem_image,mem_univ,true_and,iff_true]; exact ⟨Sum.inl r,rfl⟩
  have diag (r : Fin k) : (M.toSquareBlock rank r).det = a t*d t-b t*c t := by
    rw [← Matrix.det_submatrix_equiv_self (fibre r)]
    have hm : (M.toSquareBlock rank r).submatrix (fibre r) (fibre r) = !![a t,b t; c t,d t] := by
      ext i j
      fin_cases i <;> fin_cases j <;> change weight _ r.rev.val r.rev.val t = _ <;> simp [weight_diag]
    rw [hm,Matrix.det_fin_two]; rfl
  change M.det = _
  rw [tri.det,im]
  simp [diag]

/-- Each differential subresultant gains the k-th power of the determinant
of a variable two-by-two change of basis. This includes singular changes. -/
theorem delta_change (k : ℕ) (a b c d : ℝ → ℝ) (p q : Row) (t : ℝ)
    (ha : AnalyticAt ℝ a t) (hb : AnalyticAt ℝ b t) (hc : AnalyticAt ℝ c t) (hd : AnalyticAt ℝ d t)
    (hp : RegularAt p t) (hq : RegularAt q t) :
    delta k (scale a p + scale b q) (scale c p + scale d q) t =
      (a t*d t-b t*c t)^k * delta k p q t := by
  simp only [delta,basis_mul k a b c d p q t ha hb hc hd hp hq,Matrix.det_mul,basis_det]

/-- Scaling just the first operator multiplies the determinant by a^k. -/
theorem delta_scale_left (k : ℕ) (a : ℝ → ℝ) (p q : Row) (t : ℝ)
    (ha : AnalyticAt ℝ a t) (hp : RegularAt p t) (hq : RegularAt q t) :
    delta k (scale a p) q t = a t^k * delta k p q t := by
  simpa [scale,Pi.add_def] using delta_change k a 0 0 1 p q t ha analyticAt_const analyticAt_const analyticAt_const hp hq

end MixedLoewner.AngularSubresultant
