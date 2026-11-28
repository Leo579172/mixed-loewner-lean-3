import MixedLoewner.CircleExistence
import MixedLoewner.LeadingTerm

/-! # Existence and uniqueness of the local index

Uniform continuity on a compact annulus makes nearby angular output paths
closer than their distance to zero. Their winding integers coincide. -/

noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace MixedLoewner.Analytic

private theorem circle_dist_radii (s r t : ℝ) :
    dist (circleMap 0 s t) (circleMap 0 r t) = dist s r := by
  rw [dist_eq_norm, circleMap_zero, circleMap_zero, ← sub_mul, norm_mul,
      norm_exp_ofReal_mul_I, mul_one, ← ofReal_sub, norm_real, Real.dist_eq, Real.norm_eq_abs]

/-- The radius interval can be any interval on which the field is continuous
and nonzero. No regularity of the field at the center is needed. -/
theorem exists_unique_localIndex_on_punctured_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f {z | 0 < ‖z‖ ∧ ‖z‖ < R})
    (hn : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → f z ≠ 0) :
    ∃! k : ℤ, HasLocalIndex f k := by
  classical
  let S := Ioo 0 R
  have hcs (r : ℝ) (hr : r ∈ S) : Continuous (fun t => f (circleMap 0 r t)) := by
    apply hc.comp_continuous (f := circleMap 0 r) (by unfold circleMap; fun_prop)
    intro t
    change 0 < ‖circleMap 0 r t‖ ∧ ‖circleMap 0 r t‖ < R
    exact ⟨by simpa [abs_of_pos hr.1] using hr.1, by simpa [abs_of_pos hr.1] using hr.2⟩
  have hex (r : ℝ) (hr : r ∈ S) : ∃ k : ℤ, circleWinding f r k :=
    exists_circleWinding (hcs r hr).continuousOn (fun t _ => hn _ (by simpa [abs_of_pos hr.1] using hr.1)
      (by simpa [abs_of_pos hr.1] using hr.2))
  let w (r : ℝ) : ℤ := if h : r ∈ S then (hex r h).choose else 0
  have hw (r : ℝ) (hr : r ∈ S) : circleWinding f r (w r) := by
    simpa [w, hr] using (hex r hr).choose_spec
  have hloc : ContinuousOn w S := by
    intro r hr
    let a := r/2
    let b := (r+R)/2
    have hr0 : 0 < r := hr.1
    have hrR : r < R := hr.2
    have ha : 0 < a := half_pos hr0
    have har : a < r := half_lt_self hr0
    have hrb : r < b := by dsimp [b]; linarith
    have hbR : b < R := by dsimp [b]; linarith
    let K := closedBall (0:ℂ) b \ ball 0 a
    have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
    have hsub : K ⊆ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} := by
      intro z hz
      have h1 : ‖z‖ ≤ b := by simpa using hz.1
      have h2 : a ≤ ‖z‖ := le_of_not_gt (by simpa using hz.2)
      exact ⟨lt_of_lt_of_le ha h2,lt_of_le_of_lt h1 hbR⟩
    have hsp : sphere (0:ℂ) r ⊆ K := by
      intro z hz
      have hz' : ‖z‖ = r := by simpa using hz
      exact ⟨by simpa [hz'] using hrb.le, by simpa [hz'] using (not_lt_of_ge har.le)⟩
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn
      ⟨_, circleMap_mem_sphere 0 hr0.le 0⟩ ((hc.mono (hsp.trans hsub)).norm)
    have hz0 := hsub (hsp hz)
    have hpos : 0 < ‖f z‖ := norm_pos_iff.mpr (hn z hz0.1 hz0.2)
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (hc.mono hsub)) ‖f z‖ hpos
    apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => w r) _ rfl
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhds har hrb, ball_mem_nhds r hδ] with s hs hsr
    have hsS : s ∈ S := ⟨ha.trans hs.1,hs.2.trans hbR⟩
    have small (t : ℝ) : ‖f (circleMap 0 s t) - f (circleMap 0 r t)‖ < ‖f (circleMap 0 r t)‖ := by
      have hsm : circleMap 0 s t ∈ K :=
        ⟨by simpa [abs_of_pos hsS.1] using hs.2.le, by simpa [abs_of_pos hsS.1] using (not_lt_of_ge hs.1.le)⟩
      have h1 := hclose _ hsm _ (hsp (circleMap_mem_sphere 0 hr0.le t))
        (by simpa [circle_dist_radii] using hsr : dist (circleMap 0 s t) (circleMap 0 r t) < δ)
      exact (show ‖f (circleMap 0 s t) - f (circleMap 0 r t)‖ < ‖f z‖ by simpa [dist_eq_norm] using h1).trans_le
        (hmin (circleMap_mem_sphere 0 hr0.le t))
    exact circleWinding_unique (hw s hsS)
      ((circleWinding_iff_of_close_radii (hcs r hr) (hcs s hsS) small).mp (hw r hr))
  let r := R/2
  have hr : r ∈ S := ⟨half_pos hR, half_lt_self hR⟩
  have hindex : HasLocalIndex f (w r) := by
    refine ⟨R, hR, fun t ht htR => ?_⟩
    have htS : t ∈ S := ⟨ht,htR⟩
    rw [isPreconnected_Ioo.constant hloc hr htS]
    exact hw t htS
  exact ⟨w r, hindex, fun _ hk => localIndex_unique hk hindex⟩

/-- An isolated zero of a real analytic complex field has a well-defined index. -/
theorem exists_unique_localIndex_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0)
    (hz : IsolatedZero f) : ∃! k : ℤ, HasLocalIndex f k := by
  obtain ⟨_, ρ, hρ, hn⟩ := hz
  obtain ⟨δ, hδ, hc⟩ := Metric.mem_nhds_iff.mp hf.eventually_continuousAt
  apply exists_unique_localIndex_on_punctured_ball (lt_min hρ hδ)
  · intro z hz
    exact (hc (by simpa using hz.2.trans_le (min_le_right ρ δ))).continuousWithinAt
  · exact fun z hz hzr => hn z hz (hzr.trans_le (min_le_left ρ δ))

/-- For the mixed conjecture only the numerical bound remains once the
hypotheses on an analytic germ and its isolated zero are supplied. -/
theorem exists_unique_mixed_localIndex {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) (bs : List ℂ)
    (hz : IsolatedZero (mixed bs (asComplex u))) :
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k :=
  exists_unique_localIndex_of_analyticAt
    (mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs) hz

end MixedLoewner.Analytic
