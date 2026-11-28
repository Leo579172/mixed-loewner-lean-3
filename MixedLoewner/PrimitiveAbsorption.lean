import MixedLoewner.PairedMode
import MixedLoewner.RamifiedF1Cap

/-! # Absorbing a true-primitive mode preserves every previously used derivative -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem normalized_monomial_derivative (L j : ℕ) (h : L≤j) (f u : ℝ) :
    iteratedDeriv j (fun x : ℝ => x^L*(f/(L.factorial:ℝ))) u = if j=L then f else 0 := by
  let a := f/(L.factorial:ℝ)
  have eqf : (fun x : ℝ => x^L*(f/(L.factorial:ℝ))) = fun x => a * (X^L:ℝ[X]).eval x := by
    funext x; simp [a,mul_comm]
  have reg : ContDiffAt ℝ j (X^L:ℝ[X]).eval u := by
    simpa only [eval_pow,eval_X] using
      ((show AnalyticAt ℝ id u from analyticAt_id).pow L).contDiffAt (n:=j)
  rw [eqf,iteratedDeriv_const_mul reg a]
  change a * iteratedDeriv j (X^L:ℝ[X]).eval u = _
  rw [Crossings.iterated_polynomial_eval,iterate_derivative_X_pow_eq_C_mul]
  by_cases eq' : j=L
  · subst j
    simp [a,Nat.descFactorial_self,show (L.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero L]
  · simp [eq',Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_ne h (Ne.symm eq'))]

/-- The actual absorbed kernel remains at the old input weight. Its only
change on the boundary at a tie is the degree-L monomial; all old primitive
derivatives of higher order are preserved exactly, while the Lth receives
the input coefficient f. At strictly larger mode weight even this derivative
is unchanged. -/
theorem absorb_primitive_mode {d e δ k m h L r : ℕ} (dim : L+r+1=d)
    (v : Fin d → ℝ) {B : ℝ → ℝ} (φ : Fin d → ℝ → ℝ) (F : ℂ → ℝ) (G A : ℝ × ℝ → ℝ)
    (f : ℝ) (pure : h+(r+1)*δ ≤ m)
    (parent : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a F G)
    (mode : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=a^L*(f/(L.factorial:ℝ)) ∧
      Carries (centerHeight B e) e (e+δ) (k+m+δ*L) a (kernel v φ) A) :
    ∃ N : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a (F+kernel v φ) N ∧
      N (0,a)=G (0,a)+(if m=h+(r+1)*δ then a^L*(f/(L.factorial:ℝ)) else 0) ∧
      ∀ j, L≤j → iteratedDeriv j (fun u => N (0,u)) a =
        iteratedDeriv j (fun u => G (0,u)) a + (if m=h+(r+1)*δ ∧ j=L then f else 0) := by
  let adv := m-(h+(r+1)*δ)
  let N := fun p : ℝ × ℝ => G p + p.1^adv*A p
  have wb : k+h+d*δ+adv=k+m+δ*L := by
    rw [← dim,show (L+r+1)*δ = δ*L+(r+1)*δ by ring]
    dsimp [adv]; omega
  have val (u : ℝ) : N (0,u)=G (0,u)+(if m=h+(r+1)*δ then u^L*(f/(L.factorial:ℝ)) else 0) := by
    by_cases eq' : m=h+(r+1)*δ
    · simp [N,adv,eq',(mode u).2.1]
    · have pos : adv≠0 := (Nat.sub_pos_of_lt (lt_of_le_of_ne pure (Ne.symm eq'))).ne'
      simp [N,zero_pow pos,eq']
  refine ⟨N,fun a => ⟨(parent a).1.add ((analyticAt_fst.pow _).mul (mode a).1),?_,val a,?_⟩⟩
  · filter_upwards [(parent a).2,(mode a).2.2] with p old new ht
    change F _+kernel v φ _ = p.1^(k+h+d*δ)*(G p+p.1^adv*A p)
    rw [old ht,new ht,mul_add,← mul_assoc,← pow_add,wb]
  · intro j hj
    rw [funext val]
    by_cases eq' : m=h+(r+1)*δ
    · simp only [if_pos eq',eq',true_and]
      have hg : AnalyticAt ℝ (fun u => G (0,u)) a := (parent a).1.comp (analyticAt_const.prod analyticAt_id)
      have hm : AnalyticAt ℝ (fun u : ℝ => u^L*(f/(L.factorial:ℝ))) a :=
        (analyticAt_id.pow _).mul analyticAt_const
      change iteratedDeriv j ((fun u => G (0,u))+(fun u : ℝ => u^L*(f/(L.factorial:ℝ)))) a=_
      rw [iteratedDeriv_add hg.contDiffAt hm.contDiffAt,normalized_monomial_derivative L j hj]
    · simp [eq']

end
end MixedLoewner.RamifiedTrace
