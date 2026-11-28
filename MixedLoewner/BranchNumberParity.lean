import MixedLoewner.BranchNumberUniqueness
import MixedLoewner.RealMassParity
import MixedLoewner.AntipodalOutputContact

/-! # Integrality of the effective branch number

Conjugate nonreal sheets occur in pairs. The multiplicities of the tangent
cone on opposite rays agree, so the two real half-branch counts on each
projective tangent line have an even sum.
-/

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace MixedLoewner
open Analytic Characteristic SlopeOperator PuiseuxSheets

/-- The two ray counts of any actual preparation have the same parity. -/
theorem actualRayBranches_antipodal_parity {U : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {n : ℕ}
    (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) (t : ℝ) :
    r (t + Real.pi) % 2 = r t % 2 := by
  have ray (s : ℝ) : r s % 2 = (inputSlope (p n) (angle s)).rootMultiplicity 0 % 2 := by
    obtain ⟨_, A, _, mass, count⟩ := hr.2 s
    rw [Nat.sub_add_cancel (effectiveDegree_output_order he).1] at mass
    rw [← count, ← mass]
    have center : (fun _ : ℕ => ((0 : ℝ) : ℂ)) = 0 := by ext; simp
    simpa only [GermPair.axisRealCount, GermPair.axisMass, center] using
      A.P.real_packet_parity A.realInputGerm (fun _ => 0) (Nat.zero_lt_succ A.P.e) rfl
  rw [ray, ray, antipodal_input_multiplicity (p n) (effective_input_angle_ne_zero he) t]

/-- Summing the multiplicities of all oriented real branches gives twice a
natural number. -/
theorem totalRealHalfBranches_eq_two_mul_of_preparation {U : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {n : ℕ}
    (he : EffectiveDegree p bs n) {r : ℝ → ℕ}
    (hr : ActualRayBranches U p bs (n - bs.length) r) (T : Finset ℝ)
    (hT : ∀ t, t ∈ T ↔ t ∈ Ioc 0 Real.pi ∧ angularInput (p n) t = 0) :
    ∃ b : ℕ, totalRealHalfBranches (effectiveInput U p n) = 2 * (b : ℤ) := by
  refine ⟨∑ t ∈ T, (r t + r (t + Real.pi)) / 2, ?_⟩
  rw [totalRealHalfBranches_eq_of_preparation he hr T hT, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have parity := actualRayBranches_antipodal_parity he hr t
  exact_mod_cast (show r t + r (t + Real.pi) = 2 * ((r t + r (t + Real.pi)) / 2) by omega)

/-- The nonzero homogeneous leading term has finitely many projective tangent lines. -/
theorem finite_projective_tangents {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) (hn : angularInput P ≠ 0) :
    ∃ T : Finset ℝ, ∀ t, t ∈ T ↔ t ∈ Ioc 0 Real.pi ∧ angularInput P t = 0 := by
  classical
  let f := angularInput P
  have ha : AnalyticOnNhd ℝ f univ := fun t _ =>
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic t)
  have fin : ((Icc 0 Real.pi) ∩ {t | f t = 0}).Finite := by
    by_contra h
    obtain ⟨a, _, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_left
    have nonflat : ¬ f =ᶠ[𝓝 a] 0 := fun flat =>
      hn (funext fun x => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ a) flat (mem_univ x))
    have avoid := (ha a (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left nonflat
    obtain ⟨z, ⟨other, _, hz⟩, hne⟩ :=
      ((accPt_iff_frequently.mp hacc).and_eventually (eventually_nhdsWithin_iff.mp avoid)).exists
    exact hne other hz
  have tangents := fin.subset (Set.inter_subset_inter_left _ Ioc_subset_Icc_self)
  exact ⟨tangents.toFinset, fun _ => tangents.mem_toFinset⟩

/-- The half-branch normalization gives a natural branch number for every
effective degree of a real analytic input with isolated mixed output zero. -/
theorem branchNumber_eq_nat_of_effectiveInput {U F : ℂ → ℝ} {bs : List ℂ}
    {n : ℕ} (effective : HasEffectiveInput U bs n F) (hd : 0 < bs.length)
    (inside : ∀ a ∈ bs, ‖a‖ < 1) (isolated : IsolatedZero (mixed bs (asComplex U))) :
    ∃ b : ℕ, branchNumber F = (b : ℚ) := by
  obtain ⟨p, hp, he, rfl⟩ := effective
  have degree : EffectiveDegree p bs (n - bs.length + bs.length) := by
    rwa [Nat.sub_add_cancel (effectiveDegree_output_order he).1]
  obtain ⟨r, hr⟩ := exists_actual_ray_branches hp bs hd inside _ degree isolated
  obtain ⟨T, hT⟩ := finite_projective_tangents _ (effective_input_angle_ne_zero he)
  obtain ⟨b, hb⟩ := totalRealHalfBranches_eq_two_mul_of_preparation he hr T hT
  refine ⟨b, ?_⟩
  rw [branchNumber, hb]
  push_cast
  ring

end MixedLoewner
