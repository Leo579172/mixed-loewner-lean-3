import MixedLoewner.MainDefinitions
import MixedLoewner.MixedJets
import MixedLoewner.OrderBounds
import MixedLoewner.LocalIndex

/-! # Effective input degree and order of the mixed output

For a single homogeneous input term the formal expansion is supported in one
degree and converges on the entire plane. Applying the mixed differential
either annihilates it or moves its only possible nonzero coefficient down by
the length of the operator list. -/

noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.Analytic

private def selectDegree (p : FormalMultilinearSeries ℝ ℂ ℂ) (M : ℕ) :
    FormalMultilinearSeries ℝ ℂ ℂ := fun n => if n = M then p n else 0

private theorem selectDegree_entire (p : FormalMultilinearSeries ℝ ℂ ℂ) (M : ℕ) :
    HasFPowerSeriesOnBall (fun z => p M (fun _ => z)) (selectDegree p M) 0 ⊤ := by
  let q := selectDegree p M
  have hr : q.radius = ⊤ := q.radius_eq_top_of_eventually_eq_zero
    (eventually_atTop.mpr ⟨M+1, fun n hn => by simp [q, selectDegree, show n ≠ M by omega]⟩)
  refine ⟨hr.symm.le, ENNReal.zero_lt_top, fun {z} _ => ?_⟩
  have hs : HasSum (fun n : ℕ => q n (fun _ => z)) (q M (fun _ => z)) :=
    hasSum_single M fun n hn => by simp [q, selectDegree, hn]
  simpa [q, selectDegree] using hs

private theorem mixedSeries_eq_zero {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (bs : List ℂ) (n : ℕ) (h : p (n+bs.length) = 0) : mixedSeries bs p n = 0 := by
  induction bs generalizing n with
  | nil => simpa [mixedSeries] using h
  | cons β bs ih =>
    have he : p ((n+1)+bs.length) = 0 := by
      rw [show (n+1)+bs.length = n+(β::bs).length by simp; omega]
      exact h
    have hder := (mixedSeries bs p).derivSeries_eq_zero (ih (n+1) he)
    ext v
    simp [mixedSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply, hder]

/-- The mixed derivative of any homogeneous input term, evaluated on the whole
plane. This formula is valid for arbitrary multilinear representatives. -/
theorem mixed_homogeneous_component (p : FormalMultilinearSeries ℝ ℂ ℂ) (M : ℕ)
    (bs : List ℂ) (z : ℂ) :
    mixed bs (fun w => p M (fun _ => w)) z =
      if M < bs.length then 0 else mixedSeries bs p (M-bs.length) (fun _ => z) := by
  let q := selectDegree p M
  have hB := mixed_hasFPowerSeriesOnBall (selectDegree_entire p M) bs
  have hs := hB.hasSum (y := z) (by simp)
  let e := M-bs.length
  have hz (n : ℕ) (hne : n + bs.length ≠ M) : mixedSeries bs q n = 0 :=
    mixedSeries_eq_zero bs n (by simp [q, selectDegree, hne])
  have hone : HasSum (fun n : ℕ => mixedSeries bs q n (fun _ => z))
      (mixedSeries bs q e (fun _ => z)) := hasSum_single e (fun n hn => by
        rw [hz n (by dsimp [e] at hn; omega)]
        rfl)
  have heq := hs.unique hone
  rw [zero_add] at heq
  rw [heq]
  split_ifs with hm
  · rw [hz e (by omega)]
    rfl
  · have hM : e+bs.length = M := by dsimp [e]; omega
    rw [mixedSeries_congr bs e (p := q) (q := p) (by simp [q, selectDegree, hM])]

theorem effectiveDegree_output_order {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {M : ℕ}
    (he : EffectiveDegree p bs M) :
    bs.length ≤ M ∧
    (∀ j < M-bs.length, ∀ z : ℂ,
      mixedSeries bs (ofRealCLM.compFormalMultilinearSeries p) j (fun _ => z) = 0) ∧
    ∃ z : ℂ, mixedSeries bs (ofRealCLM.compFormalMultilinearSeries p) (M-bs.length) (fun _ => z) ≠ 0 := by
  let q := ofRealCLM.compFormalMultilinearSeries p
  obtain ⟨hlo,z,hfirst⟩ := he
  have hform (j : ℕ) (w : ℂ) :
      mixed bs (asComplex (fun y => p j (fun _ => y))) w =
        if j < bs.length then 0 else mixedSeries bs q (j-bs.length) (fun _ => w) :=
    mixed_homogeneous_component q j bs w
  rw [hform] at hfirst
  have hm : bs.length ≤ M := by
    by_contra! h
    simp [h] at hfirst
  refine ⟨hm, fun j hj w => ?_, z, by simpa [not_lt.mpr hm] using hfirst⟩
  have h := hlo (j+bs.length) (by omega) w
  rw [hform] at h
  let D (n : ℕ) := mixedSeries bs q n (fun _ => w)
  change (if j+bs.length < bs.length then 0 else D (j+bs.length-bs.length)) = 0 at h
  rw [if_neg (by omega)] at h
  exact (congrArg D (show j = j+bs.length-bs.length by omega)).trans h

theorem effectiveDegree_unique {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {M N : ℕ}
    (hM : EffectiveDegree p bs M) (hN : EffectiveDegree p bs N) : M = N := by
  obtain ⟨hloM,w,hw⟩ := hM
  obtain ⟨hloN,z,hz⟩ := hN
  rcases lt_trichotomy M N with h | h | h
  · exact (hw (hloN M h w)).elim
  · exact h
  · exact (hz (hloM N h z)).elim

/-- An isolated zero guarantees a unique effective input degree, strictly
greater than the differential order. -/
theorem exists_unique_effectiveDegree {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (bs : List ℂ) (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃! M : ℕ, EffectiveDegree p bs M ∧ bs.length < M := by
  let q := ofRealCLM.compFormalMultilinearSeries p
  obtain ⟨e,he,⟨z,hz⟩,hzero⟩ :=
    exists_first_nonzero_diagonal (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs) hi
  have hform (j : ℕ) (w : ℂ) :
      mixed bs (asComplex (fun y => p j (fun _ => y))) w =
        if j < bs.length then 0 else mixedSeries bs q (j-bs.length) (fun _ => w) :=
    mixed_homogeneous_component q j bs w
  have heff : EffectiveDegree p bs (e+bs.length) := by
    constructor
    · intro j hj w
      rw [hform]
      split_ifs with h
      · rfl
      · exact hzero _ (by omega) w
    · refine ⟨z, ?_⟩
      rw [hform, if_neg (by omega)]
      let D (j : ℕ) := mixedSeries bs q j (fun _ => z)
      have hD := congrArg D (show (e+bs.length)-bs.length = e by omega)
      exact hD.trans_ne hz
  exact ⟨_,⟨heff,by omega⟩, fun M hM => effectiveDegree_unique hM.1 heff⟩

/-- Two-sided output order bound in the original effective-degree convention. -/
theorem index_bounds_by_effective_degree {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) {bs : List ℂ} {M : ℕ} (he : EffectiveDegree p bs M)
    (hi : IsolatedZero (mixed bs (asComplex u))) {k : ℤ} (hk : HasLocalIndex (mixed bs (asComplex u)) k) :
    -(↑(M-bs.length) : ℤ) ≤ k ∧ k ≤ (↑(M-bs.length) : ℤ) := by
  obtain ⟨_,hlo,hfirst⟩ := effectiveDegree_output_order he
  exact analytic_index_bounds_by_output_order (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs)
    hlo hfirst hi hk

theorem mixed_bound_of_effective_degree_le_two_order {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) {bs : List ℂ} {M : ℕ} (he : EffectiveDegree p bs M)
    (hM : M ≤ 2*bs.length) (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k := by
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt bs hi
  have h := (index_bounds_by_effective_degree hp he hi hk).1
  exact ⟨k,hk,by omega⟩

end MixedLoewner.Analytic
