import MixedLoewner.ScaledSimpleRootCount
import MixedLoewner.SimpleRealPolynomialProfile

/-! # Automatic exact real-root count from polynomial and reciprocal profiles

The finite model roots and their compact enclosing interval are constructed
from the polynomial. Both the ordinary scaled germ and the reciprocal germ
are identities of the actual family. All sufficiently small fixed physical
intervals have the same eventual simple-root count.
-/
noncomputable section
namespace MixedLoewner.Analytic
open Filter Set Polynomial
open scoped Topology

/-- An actual family with a simple polynomial scaled limit and a nonzero
reciprocal profile has exactly the polynomial's real-root count. The
physical radius can subsequently be decreased, which permits input and
output families to use a common interval. -/
theorem scaled_polynomial_root_count (f : ℝ → ℝ → ℝ)
    (G H : ℝ × ℝ → ℝ) (m : ℕ) (P : ℝ[X]) (c : ℝ)
    (hP : P ≠ 0) (hc : c ≠ 0)
    (hA : ∀ u : ℝ, AnalyticAt ℝ G (0, u))
    (model : ∀ u : ℝ, G (0, u) = c * P.eval u)
    (simple : ∀ u : ℝ, P.eval u = 0 → P.rootMultiplicity u = 1)
    (scale : ∀ u : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
      p.1 ≠ 0 → f p.1 (p.1 * p.2) = p.1 ^ m * G p)
    (hH : ContinuousAt H (0, 0)) (hH0 : H (0, 0) ≠ 0)
    (reciprocal : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      p.2 ≠ 0 → f (p.1 * p.2) p.2 = p.2 ^ m * H p)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < rmax ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ S : Finset ℝ,
        (∀ x, x ∈ S ↔ x ∈ Icc (-r) r ∧ f ε x = 0) ∧
        S.card = P.roots.toFinset.card ∧
        (∀ x ∈ S, x ∈ Ioo (-r / 2) (r / 2)) ∧
        ∀ x ∈ S, deriv (f ε) x ≠ 0 := by
  classical
  obtain ⟨a, ha, M, hM, bound⟩ :=
    reciprocal_chart_zero_confinement_of_punctured_chart hH hH0 reciprocal
  obtain ⟨K, hK, Z, hZeq, hZ, hZin⟩ :=
    PolynomialModel.polynomial_real_root_profile P hP
  let L := M + K
  have hML : M < L := by dsimp [L]; linarith
  have hKL : K < L := by dsimp [L]; linarith
  have inside (u : ℝ) (hu : u ∈ Z) : u ∈ Ioo (-L) L :=
    abs_lt.mp ((hZin u hu).trans hKL)
  have zeros (u : ℝ) : u ∈ Z ↔ u ∈ Icc (-L) L ∧ G (0, u) = 0 := by
    constructor
    · intro hu
      refine ⟨Ioo_subset_Icc_self (inside u hu), ?_⟩
      rw [model, (hZ u).mp hu, mul_zero]
    · intro hu
      apply (hZ u).mpr
      rw [model] at hu
      exact (mul_eq_zero.mp hu.2).resolve_left hc
  have simples (u : ℝ) (hu : u ∈ Z) : fderiv ℝ G (0, u) (0, 1) ≠ 0 := by
    rw [←spatial_deriv_of_analyticAt (hA u)]
    have central : (fun v => G (0, v)) = fun v => c * P.eval v := funext model
    rw [central, ((P.hasDerivAt u).const_mul c).deriv]
    exact mul_ne_zero hc (PolynomialModel.derivative_eval_ne_zero_of_multiplicity_one hP
      ((hZ u).mp hu) (simple u ((hZ u).mp hu)))
  let r₀ := min a rmax / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀a : r₀ < a := by dsimp [r₀]; have := min_le_left a rmax; linarith
  have hr₀max : r₀ < rmax := by dsimp [r₀]; have := min_le_right a rmax; linarith
  refine ⟨r₀, hr₀, hr₀max, fun r hr hrr => ?_⟩
  have confine : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x : ℝ,
      ε ≠ 0 → |x| ≤ r → f ε x = 0 → |x| < M * |ε| :=
    Filter.Eventually.of_forall fun ε x hε hx hz =>
      bound ε x hε ((hx.trans hrr).trans_lt hr₀a) hz
  have result := scaled_simple_root_count f G m r M L Z hr hM.le hML
    (fun u _ => hA u) zeros inside simples (fun u _ => scale u) confine
  simpa only [hZeq] using result

end MixedLoewner.Analytic
