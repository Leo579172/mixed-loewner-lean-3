import MixedLoewner.BranchCountDefinitions
import MixedLoewner.AnalyticBranchDefinitions
import MixedLoewner.ProjectiveTangentBound
import MixedLoewner.ProjectiveCountShift
import MixedLoewner.EffectiveDegree

/-! # Counting both oriented rays on a fixed projective half-period -/

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace MixedLoewner
open Analytic Characteristic SlopeOperator

/-- Express the shifted half-branch estimate using the fixed projective angles. -/
theorem fixed_angle_bound {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (hn : angularInput P ≠ 0)
    (r : ℝ → ℕ) (B : ℤ)
    (bound : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
      (∀ t, t ∈ T ↔ t ∈ Ioo 0 Real.pi ∧ angularInput P (t + s) = 0) ∧
      ∑ t ∈ T, ((r (t + s) : ℤ) + r (t + s + Real.pi)) ≤ B) :
    ∃ T : Finset ℝ, (∀ t, t ∈ T ↔ t ∈ Ioc 0 Real.pi ∧ angularInput P t = 0) ∧
      ∑ t ∈ T, ((r t : ℤ) + r (t + Real.pi)) ≤ B := by
  classical
  have hperiod (t : ℝ) : angularInput P (t + Real.pi) = 0 ↔ angularInput P t = 0 := by
    simp [antipode_input]
  have hset := fixed_projective_zero_set (angularInput P) (avoid_input_zero P hn) hperiod
  obtain ⟨s, ⟨T, hT, hB⟩, hshift⟩ := (bound.and hset).exists
  refine ⟨T.image (fun t => t + s), hshift T hT, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ eq => add_right_cancel eq)]
  exact hB

/-- Any effective-degree ray family provides an actual prepared count at each angle. -/
theorem actualRayBranches_hasRealRayCount {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    {bs : List ℂ} {n : ℕ} (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) (t : ℝ) :
    HasRealRayCount (effectiveInput U p n) t (r t) := by
  obtain ⟨τ, A, hA, _, count⟩ := hr.2 t
  exact ⟨τ, A, by simpa only [effectiveInput, Nat.sub_add_cancel (effectiveDegree_output_order he).1] using hA, count⟩

theorem rayBranchCount_le {F : ℂ → ℝ} {t : ℝ} {h : ℕ} (hh : HasRealRayCount F t h) :
    rayBranchCount F t ≤ h := by
  classical
  have ex : ∃ n, HasRealRayCount F t n := ⟨h, hh⟩
  rw [rayBranchCount, dif_pos ex]
  exact Nat.find_min' ex hh

/-- A ray outside the tangent cone of the effective input has zero real half-branches. -/
theorem rayCount_zero_off_tangent {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    {bs : List ℂ} {n : ℕ} (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) {t : ℝ}
    (ht : angularInput (p n) t ≠ 0) : r t = 0 := by
  have ub := (hr.1 t).1
  rw [Nat.sub_add_cancel (effectiveDegree_output_order he).1] at ub
  have hz : ¬ (inputSlope (p n) (angle t)).IsRoot 0 := by
    change (inputSlope (p n) (angle t)).eval 0 ≠ 0
    rw [inputSlope_line]
    change p n (fun _ => angle t * 1) ≠ 0
    simpa only [mul_one] using ht
  rw [Polynomial.rootMultiplicity_eq_zero hz] at ub
  exact Nat.eq_zero_of_le_zero ub

/-- Evaluate the total branch count on the finite set of projective tangents. -/
theorem totalRealHalfBranches_eq_on_tangents {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    {bs : List ℂ} {n : ℕ} (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) (T : Finset ℝ)
    (hT : ∀ t, t ∈ T ↔ t ∈ Ioc 0 Real.pi ∧ angularInput (p n) t = 0) :
    let F := effectiveInput U p n
    totalRealHalfBranches F = ∑ t ∈ T, ((rayBranchCount F t : ℤ) + rayBranchCount F (t + Real.pi)) := by
  classical
  let F := effectiveInput U p n
  have hzero (t : ℝ) (ht : angularInput (p n) t ≠ 0) : rayBranchCount F t = 0 := by
    have bound := rayBranchCount_le (actualRayBranches_hasRealRayCount he hr t)
    exact Nat.eq_zero_of_le_zero (bound.trans_eq (rayCount_zero_off_tangent he hr ht))
  change (∑ᶠ t : ℝ, if t ∈ Ioc 0 Real.pi then
      ((rayBranchCount F t + rayBranchCount F (t + Real.pi) : ℕ) : ℤ) else 0) = _
  refine (finsum_eq_sum_of_support_subset _ (s := T) ?_).trans ?_
  · intro t ht
    change (if t ∈ Ioc 0 Real.pi then ((rayBranchCount F t + rayBranchCount F (t + Real.pi) : ℕ) : ℤ) else 0) ≠ 0 at ht
    by_cases hi : t ∈ Ioc 0 Real.pi
    · apply (hT t).mpr
      refine ⟨hi, ?_⟩
      by_contra hn
      have hanti : angularInput (p n) (t + Real.pi) ≠ 0 := by simpa [antipode_input] using hn
      simp [hi, hzero t hn, hzero _ hanti] at ht
    · simp [hi] at ht
  · apply Finset.sum_congr rfl
    intro t ht
    simp only [if_pos ((hT t).mp ht).1, Nat.cast_add, F]

end MixedLoewner
