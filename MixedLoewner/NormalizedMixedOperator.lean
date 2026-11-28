import MixedLoewner.CharacteristicGeometry

/-! # Characteristic normalization of the mixed Wirtinger operator

Every admissible factor is a nonzero scalar multiple of the operator
with symbol Y + cayley(β) X. The same equality for the composition is global.
-/
noncomputable section
open Complex
namespace MixedLoewner.Characteristic

def normalizedFactor (α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z I + α*fderiv ℝ f z 1

def normalizedMixed : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | α :: as, f => normalizedFactor α (normalizedMixed as f)

theorem normalizedMixed_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z)
    (l : List ℂ) : AnalyticAt ℝ (normalizedMixed l f) z := by
  induction l with
  | nil => exact hf
  | cons α l ih =>
    have h (w : ℂ) := ((ContinuousLinearMap.apply ℝ ℂ w).analyticAt _).comp ih.fderiv
    exact (h I).add (analyticAt_const.mul (h 1))

def prefactor (β : ℂ) : ℂ := -I*(1-β)/2

private theorem denominator_ne {β : ℂ} (h : ‖β‖ < 1) : 1-β ≠ 0 := by
  intro hz
  simp [← sub_eq_zero.mp hz] at h

theorem prefactor_ne {β : ℂ} (h : ‖β‖ < 1) : prefactor β ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (denominator_ne h)) (by norm_num)

theorem prefactor_prod_ne (bs : List ℂ) (hbs : ∀ β ∈ bs, ‖β‖ < 1) :
    (bs.map prefactor).prod ≠ 0 := by
  induction bs with
  | nil => simp
  | cons a as ih =>
    exact mul_ne_zero (prefactor_ne (hbs _ (by simp))) (ih fun b hb => hbs b (by simp [hb]))

theorem factor_eq_normalizedFactor {β : ℂ} (h : ‖β‖ < 1) (f : ℂ → ℂ) (z : ℂ) :
    Analytic.factor β f z = prefactor β * normalizedFactor (cayley β) f z := by
  unfold Analytic.factor Analytic.dz Analytic.dbar prefactor normalizedFactor cayley
  field_simp [denominator_ne h]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Scalar multiplication commutes with the normalized factor, including
at points where Lean's total derivative is defined to be zero. -/
theorem normalizedFactor_const_mul (α c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    normalizedFactor α (fun w => c*f w) z = c*normalizedFactor α f z := by
  by_cases hc : c = 0
  · simp [hc,normalizedFactor]
  by_cases hf : DifferentiableAt ℝ f z
  · simp only [normalizedFactor,fderiv_const_mul hf,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hs : ¬DifferentiableAt ℝ (fun w => c*f w) z := by
    intro h
    have hh := h.const_mul c⁻¹
    simp only [← mul_assoc,inv_mul_cancel₀ hc,one_mul] at hh
    exact hf hh
  simp [normalizedFactor,fderiv_zero_of_not_differentiableAt hs,fderiv_zero_of_not_differentiableAt hf]

theorem mixed_eq_normalizedMixed (bs : List ℂ) (hbs : ∀ β ∈ bs, ‖β‖ < 1)
    (f : ℂ → ℂ) (z : ℂ) :
    Analytic.mixed bs f z = (bs.map prefactor).prod * normalizedMixed (bs.map cayley) f z := by
  induction bs generalizing z with
  | nil => simp [Analytic.mixed,normalizedMixed]
  | cons β bs ih =>
    have hf : Analytic.mixed bs f = fun w => (bs.map prefactor).prod * normalizedMixed (bs.map cayley) f w :=
      funext fun w => ih (fun b hb => hbs b (by simp [hb])) w
    simp only [Analytic.mixed,List.map_cons,List.prod_cons,normalizedMixed]
    rw [factor_eq_normalizedFactor (hbs _ (by simp)),hf,normalizedFactor_const_mul,mul_assoc]

end MixedLoewner.Characteristic
