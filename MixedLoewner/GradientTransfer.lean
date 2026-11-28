import MixedLoewner.GradientCircle

/-! # From radial alignment on polynomial level curves to analytic one-factor inputs -/
noncomputable section
open Set Real Complex Filter Metric
open scoped Topology ComplexConjugate
namespace MixedLoewner.Analytic.Gradient

theorem local_bound_of_criticalSign {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (sign : criticalSign u) {k : ℤ} (hk : HasLocalIndex (dz (asComplex u)) k) : -1 ≤ k := by
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp
    (hu.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp sign))
  obtain ⟨R,hR,hw⟩ := hk
  let r := min R δ/2
  have hr : 0 < r := half_pos (lt_min hR hδ)
  have small : r < min R δ := half_lt_self (lt_min hR hδ)
  have sphereGood (z : ℂ) (hz : z ∈ sphere 0 r) := good (y:=z) (by
    rw [Metric.mem_sphere] at hz; exact hz ▸ small.trans_le (min_le_right _ _))
  apply gradient_circle_bound hr (fun z hz => (sphereGood z hz).1) _ (hw r hr (small.trans_le (min_le_left _ _)))
  intro z hz
  apply (sphereGood z hz).2
  intro e
  subst z
  exact hr.ne (by simpa using hz)

private theorem zero_factor_eq (u : ℂ → ℝ) : mixed [0] (asComplex u) = dz (asComplex u) := by
  funext z; simp [mixed,factor]

theorem factor_is_gradient_image (u : ℂ → ℝ) (β : ℂ) (z : ℂ) :
    mixed [β] (asComplex u) z = dz (asComplex u) z + β*conj (dz (asComplex u) z) := by
  have hc : (fun z => conj (asComplex u z)) = asComplex u := by funext x; simp [asComplex]
  have h := dbar_conj (asComplex u)
  rw [hc] at h
  simp [mixed,factor,h]

theorem gradient_image_zero_iff {β z : ℂ} (hb : ‖β‖ < 1) : z+β*conj z=0 ↔ z=0 := by
  refine ⟨fun eq => ?_,fun eq => by simp [eq]⟩
  by_contra hn
  have e : z = -(β*conj z) := eq_neg_of_add_eq_zero_left eq
  have ne := congrArg norm e
  simp only [norm_neg,norm_mul,norm_conj] at ne
  nlinarith [mul_pos (sub_pos.mpr hb) (norm_pos_iff.mpr hn)]

theorem isolated_gradient_of_single {u : ℂ → ℝ} {β : ℂ} (hb : ‖β‖ < 1)
    (hi : IsolatedZero (mixed [β] (asComplex u))) : IsolatedZero (dz (asComplex u)) := by
  simpa only [IsolatedZero,factor_is_gradient_image,ne_eq,gradient_image_zero_iff hb] using hi

theorem localIndex_single_iff {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {β : ℂ} (hb : ‖β‖ < 1)
    (hi : IsolatedZero (mixed [β] (asComplex u))) (k : ℤ) :
    HasLocalIndex (dz (asComplex u)) k ↔ HasLocalIndex (mixed [β] (asComplex u)) k := by
  apply hasLocalIndex_iff_of_close
  have hDz : AnalyticAt ℝ (dz (asComplex u)) 0 := zero_factor_eq u ▸ mixed_analyticAt ((ofRealCLM.analyticAt _).comp hu) [0]
  have hM := mixed_analyticAt ((ofRealCLM.analyticAt _).comp hu) [β]
  obtain ⟨_,R,hR,non⟩ := isolated_gradient_of_single hb hi
  obtain ⟨δ,hδ,cont⟩ := Metric.eventually_nhds_iff.mp (hDz.eventually_continuousAt.and hM.eventually_continuousAt)
  refine ⟨min R δ,lt_min hR hδ,fun z hz hs => ?_⟩
  have c := cont (y:=z) (by simpa only [dist_zero_right] using hs.trans_le (min_le_right _ _))
  refine ⟨c.1,c.2,?_⟩
  have good := norm_pos_iff.mpr (non z hz (hs.trans_le (min_le_left _ _)))
  rw [factor_is_gradient_image,add_sub_cancel_left,norm_mul,norm_conj]
  simpa using mul_lt_mul_of_pos_right hb good

/-- It suffices to prove the critical sign for the gradient of finite real
Cartesian polynomials. The index is preserved first under input truncation
and then under the admissible one-factor target change. -/
theorem single_factor_of_polynomial_criticalSign
    (poly : ∀ ts : List (ℝ × ℕ × ℕ), IsolatedZero (dz (asComplex (polynomialInput ts))) → criticalSign (polynomialInput ts))
    {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {β : ℂ} (hb : ‖β‖ < 1)
    (hi : IsolatedZero (mixed [β] (asComplex u))) :
    ∃ k, HasLocalIndex (mixed [β] (asComplex u)) k ∧ -1 ≤ k := by
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu [β] hi
  refine ⟨k,hk,?_⟩
  obtain ⟨ts,hp,ind⟩ := exists_index_preserving_polynomial hu [β] hi
  apply local_bound_of_criticalSign (polynomialInput_analyticAt ts 0) (poly ts (isolated_gradient_of_single hb hp))
  exact (localIndex_single_iff (polynomialInput_analyticAt ts 0) hb hp k).mpr ((ind k).mp hk)

end MixedLoewner.Analytic.Gradient
