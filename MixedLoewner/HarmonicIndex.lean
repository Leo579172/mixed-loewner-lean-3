import MixedLoewner.Harmonic
import MixedLoewner.CircleModes

/-! Unconditional analytic theorem for every admissible list of operators
and every harmonic monomial input of degree above the operator order. -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

private theorem prod_norm_le_one (bs : List ℂ) (h : ∀ b ∈ bs, ‖b‖ < 1) :
    ‖bs.prod‖ ≤ 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.prod_cons, norm_mul]
    have hb := h b (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    calc
      ‖b‖ * ‖bs.prod‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ ≤ 1 := by simpa using hb.le

theorem prod_norm_lt_one (bs : List ℂ) (hbs : bs ≠ []) (h : ∀ b ∈ bs, ‖b‖ < 1) :
    ‖bs.prod‖ < 1 := by
  cases bs with
  | nil => exact (hbs rfl).elim
  | cons b bs =>
    rw [List.prod_cons, norm_mul]
    have ht := prod_norm_le_one bs (fun a ha => h a (List.mem_cons_of_mem _ ha))
    calc
      ‖b‖ * ‖bs.prod‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ < 1 := by simpa using h b (by simp)

/-- A real-valued harmonic monomial, as a germ on the real plane. -/
def realHarmonic (M : ℕ) (z : ℂ) : ℝ := (z ^ M).re

theorem realHarmonic_analyticAt (M : ℕ) (z : ℂ) : AnalyticAt ℝ (realHarmonic M) z := by
  exact (Complex.reCLM.analyticAt _).comp (analyticAt_id.pow M)

theorem mixed_realHarmonic (bs : List ℂ) (k : ℕ) :
    mixed bs (asComplex (realHarmonic (k+bs.length))) =
      twoMode (derivMult k bs.length / 2) bs.prod k := by
  funext z
  exact mixed_re_pow bs k z

/-- For U = Re(z^(k+d)), d≥1 and k>0, the mixed output has an isolated
zero and its actual winding is k. No analytic separation certificate is used. -/
theorem mixed_realHarmonic_index (bs : List ℂ) (k : ℕ) (hk : 0 < k)
    (hbs : bs ≠ []) (hadm : ∀ b ∈ bs, ‖b‖ < 1) :
    IsolatedZero (mixed bs (asComplex (realHarmonic (k+bs.length)))) ∧
    HasLocalIndex (mixed bs (asComplex (realHarmonic (k+bs.length)))) (k : ℤ) := by
  rw [mixed_realHarmonic]
  have hc : (derivMult k bs.length / 2 : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (Nat.ne_of_gt (derivMult_pos k bs.length))) (by norm_num)
  have hprod := prod_norm_lt_one bs hbs hadm
  exact ⟨twoMode_isolatedZero _ _ hc hprod _ hk, twoMode_hasLocalIndex _ _ hc hprod _⟩

end MixedLoewner.Analytic
