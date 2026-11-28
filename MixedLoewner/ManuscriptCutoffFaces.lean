import MixedLoewner.ManuscriptCutoffAbsorption

/-! # The angular polynomial of the surviving physical modes

At each cutoff and every comparison weight below the surviving spectrum,
the polynomial of the entire complementary field is obtained from the
tied modes. Its coefficients are the very coefficients in (M2) and (M4).
In particular this includes zero fields and empty ties. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
open Characteristic

private theorem companion_zero_waves {d : ℕ} (v w : Fin d→ℝ) :
    characteristicY v w (kernel v (fun _ _=>0))=fun _=>0 := by
  have ker : kernel v (fun _ _=>0)=fun _=>0 := by funext z; simp [kernel,waves]
  have d0 (u : List ℂ) : directions u (fun _=>0)=fun _=>0 := by
    induction u with
    | nil => rfl
    | cons z u ih => funext p; simp [directions,ih]
  funext z
  simp [ker,characteristicY,d0]

/-- Absorbing all ranks before a cutoff makes its angular field the
sum of the remaining consecutive differences. -/
private theorem cutoff_telescope {d : ℕ} (R : Fin (d+1)) (s : Fin (d+1)→ℝ) :
    (∑ r : Fin d, if R.val≤r.val then s r.castSucc-s r.succ else 0) =
      s R-s (Fin.last d) := by
  let f (i : Fin (d+1)) := if i.val<R.val then s R else s i
  have diff (r : Fin d) : (if R.val≤r.val then s r.castSucc-s r.succ else 0)=f r.castSucc-f r.succ := by
    change (if R.val≤r.val then s r.castSucc-s r.succ else 0) =
      (if r.val<R.val then s R else s r.castSucc)-(if r.val+1<R.val then s R else s r.succ)
    by_cases hr : R.val≤r.val
    · have h₁ : ¬r.val<R.val := by omega
      have h₂ : ¬r.val+1<R.val := by omega
      simp [f,hr,h₁,h₂]
    · by_cases eq : r.val+1=R.val
      · have same : r.succ=R := Fin.ext eq
        simp only [if_neg hr,if_pos (show r.val<R.val by omega),eq,lt_irrefl,if_false,same,sub_self]
      · simp [f,hr,show r.val<R.val by omega,show r.val+1<R.val by omega]
  have lo : f 0=s R := by
    change (if (0:ℕ)<R.val then s R else s 0)=s R
    by_cases hr : R.val=0
    · have same : R=0 := Fin.ext hr
      simp [f,same]
    · rw [if_pos (show 0<R.val by omega)]
  have hi : f (Fin.last d)=s (Fin.last d) := by
    change (if d<R.val then s R else s (Fin.last d))=s (Fin.last d)
    rw [if_neg (show ¬d<R.val by have := R.isLt; omega)]
  simp_rw [diff]
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  rw [lo] at h₁
  rw [hi] at h₂
  linarith

/-- The polynomial on a comparison face is constructed on the same
ordinary cutoff waves as the input absorption. All coefficients at once
are fixed, including when several different ranks minimize together. -/
theorem cutoff_faces_of_pairs {d e k : ℕ} (he : 0<e) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    (S : Fin (d+1)→Fin d→ℝ→ℝ)
    (reg : ∀ R i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (S R i) x)
    (last : ∀ i, S (Fin.last d) i =ᶠ[𝓝[>] 0] fun _=>0)
    (pairs : ∀ r : Fin d, let φ i x := S r.castSucc i x-S r.succ i x
      (∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (PhysicalRankPair r e k v w hv hw B φ)) :
    ∃ (m : Fin d→ℕ) (c : Fin d→ℝ),
      (∀ r : Fin d, let φ i x := S r.castSucc i x-S r.succ i x
        (c r=0 ∧ ∀ i, φ i =ᶠ[𝓝[>] 0] fun _=>0) ∨
        ∃ T : PhysicalRankPair r e k v w hv hw B φ, m r=T.order ∧ c r=T.companionCoeff) ∧
      ∀ (R : Fin (d+1)) (δ n : ℕ), 0<δ →
        let W (r : Fin d) := k+m r-e*d+δ*r.val
        (∀ r : Fin d, R.val≤r.val → c r≠0 → n≤W r) →
        ∃ (Q : ℝ[X]) (A : ℝ×ℝ→ℝ),
          (∀ r : Fin d, Q.coeff r.val=if R.val≤r.val ∧ W r=n then c r/(r.val.factorial:ℝ) else 0) ∧
          (∀ j, d≤j → Q.coeff j=0) ∧
          ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=Q.eval a ∧
            Carries (centerHeight B e) e (e+δ) n a (characteristicY v w (kernel v (S R))) A := by
  classical
  let φ (r : Fin d) (i : Fin d) (x : ℝ) := S r.castSucc i x-S r.succ i x
  have existsMode (r : Fin d) : ∃ (u : ℕ) (c : ℝ),
      (c=0 ∧ ∀ i, φ r i =ᶠ[𝓝[>] 0] fun _=>0) ∨
        ∃ M : PhysicalRankPair r e k v w hv hw B (φ r), u=M.order ∧ c=M.companionCoeff := by
    have pr : (∀ i, φ r i =ᶠ[𝓝[>] 0] fun _=>0) ∨ Nonempty (PhysicalRankPair r e k v w hv hw B (φ r)) := pairs r
    rcases pr with hz|nM
    · exact ⟨0,0,Or.inl ⟨rfl,hz⟩⟩
    · let M := Classical.choice nM
      exact ⟨_,_,Or.inr ⟨M,rfl,rfl⟩⟩
  choose m c mode using existsMode
  refine ⟨m,c,mode,?_⟩
  intro R δ n hδ W below
  let act (r : Fin d) : Prop := R.val≤r.val ∧ c r≠0
  let ψ (r : Fin d) (i : Fin d) (x : ℝ) := if act r then φ r i x else 0
  let I := Finset.univ.filter act
  let f (r : Fin d) := c r/(r.val.factorial:ℝ)
  let Q : ℝ[X] := ∑ r ∈ I, if W r=n then monomial r.val (f r) else 0
  have absent (r : Fin d) (hz : c r=0) (i : Fin d) : φ r i =ᶠ[𝓝[>] 0] fun _=>0 := by
    rcases mode r with z|⟨M,_,mc⟩
    · exact z.2 i
    · exact (M.companion_ne (mc ▸ hz)).elim
  have all (r : Fin d) : ∃ G : ℝ×ℝ→ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      G (0,a)=a^r.val*(if act r then f r else 0) ∧
      Carries (centerHeight B e) e (e+δ) (W r) a (characteristicY v w (kernel v (ψ r))) G := by
    by_cases active : act r
    · obtain ⟨M,mo,mc⟩ := (mode r).resolve_left (fun z=> active.2 z.1)
      obtain ⟨_,G,charts⟩ := M.charts δ hδ
      refine ⟨G,fun a=>?_⟩
      simpa only [W,ψ,if_pos active,f,mo,mc] using (charts a).2.2.2
    · refine ⟨fun _=>0,fun a=>⟨analyticAt_const,by simp [active],?_⟩⟩
      have eq : ψ r=fun _ _=>0 := by funext i x; simp [ψ,active]
      filter_upwards with p _
      simp [eq,companion_zero_waves]
  choose G charts using all
  let A (p : ℝ×ℝ) := ∑ r ∈ I, p.1^(W r-n)*G r p
  have hsum (i : Fin d) : S R i =ᶠ[𝓝[>] 0] fun x=>∑ r, ψ r i x := by
    have sub (r : Fin d) : ∀ᶠ x in 𝓝[>] (0:ℝ), ψ r i x=if R.val≤r.val then φ r i x else 0 := by
      by_cases hr : R.val≤r.val <;> by_cases hz : c r=0
      · filter_upwards [absent r hz i] with x eq
        simp [ψ,act,hr,hz,eq]
      all_goals simp [ψ,act,hr,hz]
    filter_upwards [last i,eventually_all.mpr sub] with x lastzero subEq
    simp only [subEq]
    simpa only [φ,lastzero,sub_zero] using (cutoff_telescope R (fun j=>S j i x)).symm
  have sumChart (a : ℝ) := companion_chart_sum he (by omega : e<e+δ) hB v w hv (S R) ψ hsum
    (fun r i=>by
      by_cases ha : act r
      · filter_upwards [reg r.castSucc i,reg r.succ i] with x h₁ h₂
        simpa [ψ,act,ha,φ] using h₁.sub h₂
      · simp [ψ,ha,analyticAt_const]) a
  have inAct (r : Fin d) : r∈I ↔ act r := by simp [I]
  refine ⟨Q,A,?_,?_,?_⟩
  · intro r
    simp only [Q,finset_sum_coeff,I,Finset.sum_filter]
    rw [Finset.sum_eq_single r]
    · by_cases hr : R.val≤r.val <;> by_cases eq : W r=n <;> by_cases hz : c r=0 <;>
        simp [act,hr,eq,hz,f]
    · intro s _ neq
      have hval : s.val≠r.val := fun eq=>neq (Fin.ext eq)
      by_cases ha : act s <;> by_cases eq : W s=n <;> simp [ha,eq,coeff_monomial,hval,Ne.symm hval]
    · simp
  · intro j hj
    simp only [Q,finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro r _
    by_cases eq : W r=n <;> simp [eq,coeff_monomial,show r.val≠j by have := r.isLt; omega,show j≠r.val by have := r.isLt; omega]
  · intro a
    refine ⟨Finset.analyticAt_sum _ (fun r _=>(analyticAt_fst.pow _).mul (charts r a).1),?_,?_⟩
    · simp only [A,Q,eval_finset_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have ha := (inAct r).mp hr
      have ge := below r ha.1 ha.2
      by_cases eq : W r=n
      · simp [eq,(charts r a).2.1,ha,eval_monomial,mul_comm]
      · simp [eq,show W r-n≠0 by omega,ha]
    · filter_upwards [sumChart a,eventually_all.mpr fun r=>(charts r a).2.2] with p hs hc hp
      rw [hs hp]
      change (∑ r : Fin d, _) = p.1^n * ∑ r ∈ I, _
      rw [Finset.mul_sum,show I=Finset.univ.filter act from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases ha : act r
      · rw [if_pos ha,hc r hp,←mul_assoc,←pow_add,Nat.add_sub_of_le (below r ha.1 ha.2)]
      · have eq : ψ r=fun _ _=>0 := by funext i x; simp [ψ,ha]
        rw [if_neg ha,eq,companion_zero_waves]


/-- At a no-drift comparison the lowest surviving Taylor coefficient,
times its factorial, is the entire derivative at every angular point. -/
theorem cutoff_face_derivative {r : ℕ} (Q : ℝ[X]) (noDrift : Q.natDegree≤r) (a : ℝ) :
    iteratedDeriv r Q.eval a = (r.factorial:ℝ)*Q.coeff r := by
  have deg := natDegree_iterate_derivative Q r
  have const := eq_C_of_natDegree_eq_zero (show (derivative^[r] Q).natDegree=0 by omega)
  rw [Crossings.iterated_polynomial_eval]
  change (derivative^[r] Q).eval a = _
  conv_lhs => rw [const,eval_C,coeff_iterate_derivative]
  simp [Nat.descFactorial_self,nsmul_eq_mul]

/-- In the pure case of (M4) the absorbed input gains precisely the
r-th derivative of the actual cutoff polynomial, including a zero or
nonzero tied constant at all angular coordinates. -/
theorem PhysicalRankPair.absorb_cutoff_face {d e k : ℕ} {r : Fin d} (he : 0<e) (hk : e*(2*d-1)≤k)
    {v w : Fin d→ℝ} {hv : Function.Injective v} {hw : ∀ i,0<w i} {B : ℝ→ℝ}
    {φ ψ : Fin d→ℝ→ℝ} (M : PhysicalRankPair r e k v w hv hw B (fun i x=>φ i x-ψ i x))
    {h δ : ℕ} (hδ : 0<δ) (pure : h+(r.val+1)*δ≤M.order)
    (U : ℂ→ℝ) {G : ℝ×ℝ→ℝ}
    (old : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a (U-kernel v φ) G)
    (Q : ℝ[X]) (noDrift : Q.natDegree≤r.val)
    (face : Q.coeff r.val = if k+M.order-e*d+δ*r.val=k+(h+(r.val+1)*δ)-e*d+δ*r.val
      then M.companionCoeff/(r.val.factorial:ℝ) else 0) :
    let L := d-1-r.val
    let α := fittedRankMultiplier r he hk v w hv hw h δ
    ∃ N : ℝ×ℝ→ℝ, ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a (U-kernel v ψ) N ∧
      (∀ j, L<j → iteratedDeriv j (fun x=>N (0,x)) a=iteratedDeriv j (fun x=>G (0,x)) a) ∧
      α*iteratedDeriv L (fun x=>N (0,x)) a=α*iteratedDeriv L (fun x=>G (0,x)) a+
        iteratedDeriv r.val Q.eval a := by
  dsimp only
  obtain ⟨N, update⟩ := M.absorb_cutoff he hk hδ pure U old
  have base : e*d≤k := (Nat.mul_le_mul_left e (show d≤2*d-1 by have := r.isLt; omega)).trans hk
  have wt : k+M.order-e*d+δ*r.val=k+(h+(r.val+1)*δ)-e*d+δ*r.val ↔ M.order=h+(r.val+1)*δ := by omega
  rw [if_congr wt rfl rfl] at face
  refine ⟨N,fun a=>⟨(update a).1,(update a).2.1,(update a).2.2.2.1,?_⟩⟩
  rw [cutoff_face_derivative Q noDrift a,face,(update a).2.2.2.2]
  by_cases tie : M.order=h+(r.val+1)*δ
  · simp only [if_pos tie]
    have nz : (r.val.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r.val
    field_simp
  · simp [tie]

end MixedLoewner.RamifiedTrace
