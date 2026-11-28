import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic

/-! # Finiteness of regular fibers on a compact planar set -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace MixedLoewner.Analytic

/-- Each point of a differentiably regular fiber is isolated in that fiber. -/
theorem isolated_regular_fiber {f : ℂ→ℂ} {a : ℂ} (smooth : ContDiffAt ℝ 1 f a)
    (regular : (fderiv ℝ f a).det≠0) :
    ∀ᶠ z : ℂ in 𝓝 a, f z=f a → z=a := by
  let E := (fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero regular
  have strict : HasStrictFDerivAt f (E:ℂ→L[ℝ]ℂ) a := by
    simpa only [E,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using smooth.hasStrictFDerivAt le_rfl
  filter_upwards [strict.eventually_left_inverse] with z hleft
  intro eq
  rw [←hleft,eq,strict.localInverse_apply_image]

/-- The smoothness and Jacobian hypotheses are required only at the fiber.
Continuity on the compact set ensures its fiber is compact. -/
theorem finite_regular_fiber_on_compact {f : ℂ→ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hc : ContinuousOn f K) (y : ℂ) (smooth : ∀ a∈K, f a=y → ContDiffAt ℝ 1 f a)
    (reg : ∀ a∈K, f a=y → (fderiv ℝ f a).det≠0) :
    {z : ℂ | z∈K ∧ f z=y}.Finite := by
  let S := {z : ℂ | z∈K ∧ f z=y}
  have compact : IsCompact S := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let T := {z : K | f z=y}
    have ct : IsClosed T := isClosed_eq hc.restrict continuous_const
    have eq : Subtype.val '' T = S := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,hw⟩
      · rintro ⟨hk,hy⟩
        exact ⟨⟨z,hk⟩,hy,rfl⟩
    rw [←eq]
    exact ct.isCompact.image continuous_subtype_val
  apply compact.finite
  apply discreteTopology_subtype_iff.mpr
  intro a ha
  rw [Filter.inf_principal_eq_bot]
  have isolated := isolated_regular_fiber (smooth a ha.1 ha.2) (reg a ha.1 ha.2)
  filter_upwards [isolated.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=({a}ᶜ : Set ℂ))] with z uniq nz
  intro hz
  exact nz (uniq (hz.2.trans ha.2.symm))

/-- In particular a regular value of a smooth planar field has finite
fiber in any closed disk, including disks centered away from the origin. -/
theorem finite_regular_fiber_closedBall {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (c : ℂ) (r : ℝ)
    (y : ℂ) (reg : ∀ a∈closedBall c r, f a=y → (fderiv ℝ f a).det≠0) :
    {z : ℂ | z∈closedBall c r ∧ f z=y}.Finite :=
  finite_regular_fiber_on_compact (isCompact_closedBall c r) hf.continuous.continuousOn y
    (fun _ _ _ => hf.contDiffAt) reg

end MixedLoewner.Analytic
