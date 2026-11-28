import MixedLoewner.LeadingTerm

/-! # Finite jets of mixed Wirtinger operators

One constant-coefficient mixed factor reads a single higher coefficient
of the input power series. The argument works with arbitrary multilinear
representatives, without a symmetry convention on Taylor coefficients. -/

noncomputable section
open Complex Filter Asymptotics
open scoped Topology
namespace MixedLoewner.Analytic

private def factorLinear (β : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  let x := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)
  let y := ContinuousLinearMap.apply ℝ ℂ I
  (2 : ℂ)⁻¹ • (x - I • y) + (β * 2⁻¹) • (x + I • y)

private theorem factorLinear_apply (β : ℂ) (f : ℂ → ℂ) :
    (factorLinear β) ∘ (fderiv ℝ f) = factor β f := by
  funext z
  simp [factorLinear, Function.comp_def, factor, dz, dbar, div_eq_mul_inv]
  ring

/-- The coefficient operation corresponding to the mixed differential. -/
def mixedSeries : List ℂ → FormalMultilinearSeries ℝ ℂ ℂ → FormalMultilinearSeries ℝ ℂ ℂ
  | [], p => p
  | β :: bs, p => (factorLinear β).compFormalMultilinearSeries (mixedSeries bs p).derivSeries

theorem mixed_hasFPowerSeriesOnBall {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    {x : ℂ} {r : ENNReal} (hf : HasFPowerSeriesOnBall f p x r) (bs : List ℂ) :
    HasFPowerSeriesOnBall (mixed bs f) (mixedSeries bs p) x r := by
  induction bs with
  | nil => exact hf
  | cons β bs ih =>
    simpa only [mixed, mixedSeries, factorLinear_apply] using
      (factorLinear β).comp_hasFPowerSeriesOnBall ih.fderiv

theorem mixed_hasFPowerSeriesAt {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ} {x : ℂ}
    (hf : HasFPowerSeriesAt f p x) (bs : List ℂ) :
    HasFPowerSeriesAt (mixed bs f) (mixedSeries bs p) x := by
  obtain ⟨r,hr⟩ := hf
  exact ⟨r,mixed_hasFPowerSeriesOnBall hr bs⟩

private theorem derivSeries_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : FormalMultilinearSeries ℝ ℂ F} {n : ℕ} (h : p (n+1) = q (n+1)) :
    p.derivSeries n = q.derivSeries n := by
  have h' : p (1+n) = q (1+n) := (congrArg (fun j => p j = q j) (Nat.add_comm 1 n)).mpr h
  simp only [FormalMultilinearSeries.derivSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries, FormalMultilinearSeries.changeOriginSeriesTerm, h']

/-- Exactly one input coefficient determines a given output coefficient. -/
theorem mixedSeries_congr (bs : List ℂ) {p q : FormalMultilinearSeries ℝ ℂ ℂ} (n : ℕ)
    (h : p (n+bs.length) = q (n+bs.length)) : mixedSeries bs p n = mixedSeries bs q n := by
  induction bs generalizing n with
  | nil => simpa [mixedSeries] using h
  | cons β bs ih =>
    have hh := ih (n+1) ((congrArg (fun j => p j = q j) (show n+1+bs.length = n+(β :: bs).length by simp; omega)).mpr h)
    simp only [mixedSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply,
      derivSeries_congr hh]

/-- The real-valued input embeds coefficient by coefficient into the
complex-valued analytic germ used in the operator definition. -/
theorem asComplex_hasFPowerSeriesAt {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} {x : ℂ}
    (hu : HasFPowerSeriesAt u p x) :
    HasFPowerSeriesAt (asComplex u) (Complex.ofRealCLM.compFormalMultilinearSeries p) x := by
  obtain ⟨r, hr⟩ := hu
  exact ⟨r, Complex.ofRealCLM.comp_hasFPowerSeriesOnBall hr⟩

end MixedLoewner.Analytic
