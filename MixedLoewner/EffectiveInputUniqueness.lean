import MixedLoewner.AnalyticBranchDefinitions
import MixedLoewner.EffectiveDegreeUniqueness
import MixedLoewner.AdmissibleInputRows

/-! # The effective pair of Lemma 1.1 -/

namespace MixedLoewner
open Analytic Characteristic SlopeOperator
open Filter
open scoped Topology

/-- The analytic and isolation hypotheses of Theorem A produce exactly one
pair consisting of the effective degree and the effective input. -/
theorem existsUnique_effectiveInput {U : ℂ → ℝ} (ha : AnalyticAt ℝ U 0) (bs : List ℂ)
    (hi : IsolatedZero (mixed bs (asComplex U))) :
    ∃! nf : ℕ × (ℂ → ℝ), HasEffectiveInput U bs nf.1 nf.2 := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨n, ⟨hn, _⟩, _⟩ := exists_unique_effectiveDegree hp bs hi
  refine ⟨(n, effectiveInput U p n), ⟨p, hp, hn, rfl⟩, ?_⟩
  rintro ⟨m, F⟩ H
  change HasEffectiveInput U bs m F at H
  obtain ⟨q, hq, hm, rfl⟩ := H
  have eq := effectiveDegree_unique_of_series hq hp hm hn
  subst m
  exact Prod.ext rfl (by simp only [effectiveInput, taylor_partialSum_eq hq hp n])

/-- Removing the killed homogeneous terms leaves the analytic output germ of B unchanged. -/
theorem HasEffectiveInput.analyticAt_and_mixed_eq {U F : ℂ → ℝ} {bs : List ℂ} {n : ℕ}
    (h : HasEffectiveInput U bs n F) :
    AnalyticAt ℝ F 0 ∧ mixed bs (asComplex F) =ᶠ[𝓝 0] mixed bs (asComplex U) := by
  obtain ⟨p, hp, he, rfl⟩ := h
  have info := admissible_rows_of_effective_degree hp he
    (analyticAt_const (v := (0 : ℝ))) (show 0 < 1 by decide)
  exact ⟨info.1, info.2.1⟩

/-- Changing a function away from the origin leaves all of its possible
transverse ray counts unchanged. -/
theorem hasRealRayCount_congr_germ {F G : ℂ → ℝ} (h : F =ᶠ[𝓝 0] G) (t : ℝ) (n : ℕ) :
    HasRealRayCount F t n ↔ HasRealRayCount G t n := by
  have transfer {V W : ℂ → ℝ} (he : V =ᶠ[𝓝 0] W) :
      HasRealRayCount V t n → HasRealRayCount W t n := by
    rintro ⟨τ, A, eq, count⟩
    have lim : Tendsto (fun z : ℂ => angle t * tangentShear τ z) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero, mul_zero] using
        ((continuous_const.mul (tangentShear τ).continuous).continuousAt (x := (0 : ℂ))).tendsto
    exact ⟨τ, A, eq.trans (lim.eventually he), count⟩
  exact ⟨transfer h, transfer h.symm⟩

/-- The total branch number depends only on the germ of the effective input. -/
theorem branchNumber_congr_germ {F G : ℂ → ℝ} (h : F =ᶠ[𝓝 0] G) :
    branchNumber F = branchNumber G := by
  classical
  have pred (t : ℝ) : HasRealRayCount F t = HasRealRayCount G t :=
    funext (fun n => propext (hasRealRayCount_congr_germ h t n))
  have ray (t : ℝ) : rayBranchCount F t = rayBranchCount G t := by
    let select (P : ℕ → Prop) : ℕ := if h : ∃ n, P n then Nat.find h else 0
    exact congrArg select (pred t)
  simp only [branchNumber, totalRealHalfBranches, ray]

end MixedLoewner
