import MixedLoewner.AdditionalStatements
import MixedLoewner.Analytic
import MixedLoewner.AnalyticBranchSupport
import MixedLoewner.BranchNumberParity
import MixedLoewner.EffectiveInputUniqueness

/-! # From the proof-side branch number to the public Theorem B

* `realRayCount_iff`: the public `RealRayCount` (one prepared germ) is
  equivalent to the proof-side `HasRealRayCount` (a `GermPair`).
* `isRayCount_existsUnique`, `exists_tangentSupport`: existence, uniqueness
  and finite support of the counts, for every effective input.
* `branchNumber_eq_halfBranchTotal`: the selected `branchNumber` equals the
  relational half-total for every valid count and support.
* `halfBranchTotal_eq_of_support`: enlarging or changing a valid finite
  tangent support does not change the total.
* `theoremB_of_branchNumber`: `TheoremBBranchNumber → TheoremB`.

See `verification/VERIFICATION.md` for the build and axiom-audit results.
-/

noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace MixedLoewner
open Analytic Characteristic SlopeOperator PuiseuxSheets

theorem realRayCount_iff {F : ℂ → ℝ} {t : ℝ} {h : ℕ} :
    RealRayCount F t h ↔ HasRealRayCount F t h := by
  constructor
  · rintro ⟨τ, G, P, hG, hre, heq, hc⟩
    exact ⟨τ,
      { input := G, output := G, P := P, Q := P, common := rfl,
        analyticInput := hG, analyticOutput := hG,
        realInputGerm := hre, realOutputGerm := hre,
        cs := [], projection := by
          simpa only [List.map_nil, Characteristic.directions] using
            (Filter.EventuallyEq.rfl : realInput G =ᶠ[𝓝 0] realInput G) },
      heq, hc⟩
  · rintro ⟨τ, A, heq, hc⟩
    exact ⟨τ, A.input, A.P, A.analyticInput, A.realInputGerm, heq, hc⟩

theorem rayBranchCount_eq_of_isRayCount {F : ℂ → ℝ} {r : ℝ → ℕ}
    (hr : IsRayCount F r) (t : ℝ) : rayBranchCount F t = r t :=
  rayBranchCount_eq (realRayCount_iff.mp (hr t))

theorem isRayCount_existsUnique {U Ueff : ℂ → ℝ} {bs : List ℂ} {n : ℕ}
    (eff : HasEffectiveInput U bs n Ueff) (hd : 0 < bs.length)
    (hb : ∀ β ∈ bs, ‖β‖ < 1) (hi : IsolatedZero (mixed bs (asComplex U))) :
    ∃! r : ℝ → ℕ, IsRayCount Ueff r := by
  obtain ⟨p, hp, he, rfl⟩ := eff
  refine ⟨fun t => rayBranchCount (effectiveInput U p n) t, fun t => ?_, fun r hr => ?_⟩
  · obtain ⟨h, hh, _⟩ := existsUnique_realRayCount hp bs hd hb he hi t
    show RealRayCount (effectiveInput U p n) t (rayBranchCount (effectiveInput U p n) t)
    rw [rayBranchCount_eq hh]
    exact realRayCount_iff.mpr hh
  · funext t
    exact (rayBranchCount_eq_of_isRayCount hr t).symm

theorem exists_tangentSupport {U Ueff : ℂ → ℝ} {bs : List ℂ} {n : ℕ}
    (eff : HasEffectiveInput U bs n Ueff) (hd : 0 < bs.length)
    (hb : ∀ β ∈ bs, ‖β‖ < 1) (hi : IsolatedZero (mixed bs (asComplex U)))
    {r : ℝ → ℕ} (hr : IsRayCount Ueff r) :
    ∃ T : Finset ℝ, IsTangentSupport r T := by
  obtain ⟨p, hp, he, rfl⟩ := eff
  have degree : EffectiveDegree p bs (n - bs.length + bs.length) := by
    rwa [Nat.sub_add_cancel (effectiveDegree_output_order he).1]
  obtain ⟨r', hr'⟩ := exists_actual_ray_branches hp bs hd hb _ degree hi
  obtain ⟨T, hT⟩ := finite_projective_tangents _ (effective_input_angle_ne_zero he)
  have same (t : ℝ) : r t = r' t :=
    HasRealRayCount.unique (realRayCount_iff.mp (hr t))
      (actualRayBranches_hasRealRayCount he hr' t)
  refine ⟨T, fun t ht => ((hT t).mp (Finset.mem_coe.1 ht)).1, fun t hI hn => ?_⟩
  have h0 : angularInput (p n) t ≠ 0 := fun h => hn ((hT t).mpr ⟨hI, h⟩)
  have hanti : angularInput (p n) (t + Real.pi) ≠ 0 := by
    simpa [antipode_input] using h0
  exact ⟨(same t).trans (rayCount_zero_off_tangent he hr' h0),
    (same _).trans (rayCount_zero_off_tangent he hr' hanti)⟩

theorem branchNumber_eq_halfBranchTotal {F : ℂ → ℝ} {r : ℝ → ℕ} {T : Finset ℝ}
    (hr : IsRayCount F r) (hT : IsTangentSupport r T) :
    branchNumber F = (halfBranchTotal r T : ℚ) / 2 := by
  classical
  have ray (t : ℝ) : rayBranchCount F t = r t := rayBranchCount_eq_of_isRayCount hr t
  have tot : totalRealHalfBranches F = ((halfBranchTotal r T : ℕ) : ℤ) := by
    unfold totalRealHalfBranches
    simp only [ray]
    refine (finsum_eq_sum_of_support_subset _ (s := T) ?_).trans ?_
    · intro t ht
      change (if t ∈ Ioc 0 Real.pi then ((r t + r (t + Real.pi) : ℕ) : ℤ)
        else 0) ≠ 0 at ht
      by_contra hn
      by_cases hI : t ∈ Ioc 0 Real.pi
      · obtain ⟨h1, h2⟩ := hT.2 t hI (fun hm => hn (Finset.mem_coe.2 hm))
        simp [hI, h1, h2] at ht
      · simp [hI] at ht
    · rw [halfBranchTotal, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [if_pos (hT.1 (Finset.mem_coe.2 ht))]
  rw [branchNumber, tot, Int.cast_natCast]

/-- The finite total is independent of the valid tangent support chosen. -/
theorem halfBranchTotal_eq_of_support {F : ℂ → ℝ} {r : ℝ → ℕ}
    {T S : Finset ℝ} (hr : IsRayCount F r)
    (hT : IsTangentSupport r T) (hS : IsTangentSupport r S) :
    halfBranchTotal r T = halfBranchTotal r S := by
  have halves : (halfBranchTotal r T : ℚ) / 2 = (halfBranchTotal r S : ℚ) / 2 :=
    (branchNumber_eq_halfBranchTotal hr hT).symm.trans
      (branchNumber_eq_halfBranchTotal hr hS)
  have totals : (halfBranchTotal r T : ℚ) = (halfBranchTotal r S : ℚ) := by
    linarith
  exact_mod_cast totals

/-- The earlier `branchNumber` form of Theorem B implies the public relational form. -/
theorem theoremB_of_branchNumber (h : TheoremBBranchNumber) : TheoremB := by
  intro d hd U bs hlen hU hb hi
  refine ⟨existsUnique_effectiveInput hU bs hi, ?_⟩
  intro n Ueff eff
  have hd' : 0 < bs.length := by omega
  obtain ⟨k₀, ⟨hk₀, bound⟩, _⟩ := h d hd U bs hlen hU hb hi n Ueff eff
  refine ⟨⟨k₀, hk₀, fun j hj => localIndex_unique hj hk₀⟩,
    isRayCount_existsUnique eff hd' hb hi,
    fun r hr => exists_tangentSupport eff hd' hb hi hr, ?_⟩
  intro k r T hk hr hT
  rw [localIndex_unique hk hk₀, ← branchNumber_eq_halfBranchTotal hr hT]
  exact bound

end MixedLoewner
