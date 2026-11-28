import MixedLoewner.SemidiskWinding
import MixedLoewner.CrossingPartition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Signed crossing count on the real diameter of an analytic field

A real-analytic projection with a nonzero endpoint has finitely many zeros
on the compact diameter. The lower, collapsed part of the circular lift
is pulled back by x↦2π−arccos(x/r), putting the crossing count in the original
real Cartesian coordinate.
-/
noncomputable section
open Complex Set Metric Filter Real
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem first_real_projection_zeros {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hn : (f (r:ℂ)).re ≠ 0) :
    ∃ S : Finset ℝ, ∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (f t).re = 0 := by
  classical
  let F (t : ℝ) := (f t).re
  have hA : AnalyticOnNhd ℝ F (Icc (-r) r) := by
    intro t ht
    have hcm : (t:ℂ) ∈ closedBall 0 r := by simp [abs_le.mpr ht]
    exact (Complex.reCLM.analyticAt _).comp (((hf _ hcm).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt _))
  have hR : r ∈ Icc (-r) r := ⟨by linarith,le_rfl⟩
  have h0 : (hA r hR).order ≠ ⊤ := by
    rw [(hA r hR).order_eq_zero_iff.mpr hn]
    simp
  have hfin : (Icc (-r) r ∩ {t : ℝ | F t = 0}).Finite := by
    by_contra h
    obtain ⟨a,ha,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_left
    have hg := hA.order_ne_top_of_isPreconnected isPreconnected_Icc hR ha h0
    have hp := (hA a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hh => hg ((hA a ha).order_eq_top_iff.mpr hh))
    have hnear := eventually_nhdsWithin_iff.mp hp
    obtain ⟨z,⟨hne,_,hz⟩,hnot⟩ := ((accPt_iff_frequently.mp hacc).and_eventually hnear).exists
    exact (hnot hne) hz
  have h := hfin.subset (Set.inter_subset_inter_left _ Ioo_subset_Icc_self)
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

def lowerAngle (r x : ℝ) : ℝ := 2*π - Real.arccos (x/r)

theorem lowerAngle_mem (r x : ℝ) : lowerAngle r x ∈ Icc 0 (2*π) := by
  constructor <;> unfold lowerAngle <;> linarith [Real.arccos_le_pi (x/r),Real.arccos_nonneg (x/r),Real.pi_pos]

theorem circle_re (r t : ℝ) : (circleMap (0:ℂ) r t).re = r * Real.cos t := by
  rw [circleMap_zero,Complex.re_ofReal_mul,Complex.exp_mul_I]
  simp [← Complex.ofReal_sin,←Complex.ofReal_cos]

theorem circle_im (r t : ℝ) : (circleMap (0:ℂ) r t).im = r * Real.sin t := by
  rw [circleMap_zero,Complex.im_ofReal_mul,Complex.exp_mul_I]
  simp [← Complex.ofReal_sin,←Complex.ofReal_cos]

theorem upperCollapse_lowerAngle {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    upperCollapse (circleMap (0:ℂ) r (lowerAngle r x)) = x := by
  have h1 : -1 ≤ x/r := (le_div_iff₀ hr).mpr (by simpa using hx.1)
  have h2 : x/r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hx.2)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg (x/r)) (Real.arccos_le_pi (x/r))
  have hneg : (circleMap (0:ℂ) r (lowerAngle r x)).im ≤ 0 := by
    rw [circle_im,lowerAngle,Real.sin_two_pi_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (neg_nonpos.mpr hs)
  rw [upperCollapse_of_nonpos hneg,circle_re,lowerAngle,Real.cos_two_pi_sub,Real.cos_arccos h1 h2]
  congr 1
  field_simp

theorem lowerAngle_left {r : ℝ} (hr : 0 < r) : lowerAngle r (-r) = π := by
  simp [lowerAngle,hr.ne',Real.arccos_neg_one]
  ring

theorem lowerAngle_right {r : ℝ} (hr : 0 < r) : lowerAngle r r = 2*π := by
  simp [lowerAngle,hr.ne',Real.arccos_one]

theorem restriction_to_diameter {f : ℂ → ℂ} {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn v (Icc 0 (2*π)))
    (hv : ∀ t ∈ Icc 0 (2*π), let a := f (upperCollapse (circleMap (0:ℂ) r t))
      a ≠ 0 ∧ a = (‖a‖ : ℂ)*Complex.exp ((v t:ℂ)*I)) :
    MixedLoewner.Crossings.Lift (fun x : ℝ => f x) (fun x => v (lowerAngle r x)) (-r) r := by
  have hcont : Continuous (lowerAngle r) :=
    continuous_const.sub (Real.continuous_arccos.comp (continuous_id.div_const _))
  refine ⟨hc.comp hcont.continuousOn (fun x _ => lowerAngle_mem _ _),?_⟩
  intro x hx
  have h := hv (lowerAngle r x) (lowerAngle_mem _ _)
  simpa only [upperCollapse_lowerAngle hr hx] using h

end MixedLoewner.Analytic
