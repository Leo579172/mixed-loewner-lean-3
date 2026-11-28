import MixedLoewner.FiniteDiskProblem
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Regular-value test on a finite polynomial boundary
Every sufficiently small disk admits arbitrarily small nonzero regular
target values. For all sufficiently small shifts the exact disk numerator
count is independent of the shift. -/
noncomputable section
open Complex Filter Set Metric MeasureTheory
open scoped Topology
namespace MixedLoewner.CartesianPolynomial
open Analytic

def IsRegularValue (f : ℂ→ℂ) (v : ℂ) : Prop :=
  ∀ z : ℂ, f z=v → (fderiv ℝ f z).det≠0

/-- Equal-dimensional Sard gives nonzero regular values in every ball at zero. -/
theorem exists_small_regular_value {f : ℂ→ℂ} (hf : Differentiable ℝ f) {ε : ℝ} (he : 0<ε) :
    ∃ v : ℂ, ‖v‖<ε ∧ v≠0 ∧ IsRegularValue f v := by
  let S := {z : ℂ | (fderiv ℝ f z).det=0}
  have null : volume (f '' S)=0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f':=fun z=>fderiv ℝ f z) (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt) (fun _ hx=>hx)
  have null' : volume (f '' S ∪ {0})=0 := measure_union_null null (measure_singleton _)
  have non : ¬(ball (0:ℂ) ε ⊆ f '' S ∪ {0}) := by
    intro sub
    exact (not_lt_of_ge ((measure_mono sub).trans_eq null')) (measure_ball_pos volume 0 he)
  obtain ⟨v,hv,notin⟩ := Set.not_subset.mp non
  refine ⟨v,by simpa using hv,fun h=>notin (Or.inr (Set.mem_singleton_iff.mpr h)),fun z eq bad=>?_⟩
  exact notin (Or.inl ⟨z,bad,eq⟩)

def shiftedTerms (v : ℂ) (ts : List Term) : List Term := (-v,0,0)::ts

theorem shiftedTerms_value (v : ℂ) (ts : List Term) :
    value (shiftedTerms v ts)=fun z=>value ts z-v := by
  funext z
  simp [shiftedTerms,value,term,sub_eq_add_neg,add_comm]

theorem admissible_field (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (z : ℂ) :
    AnalyticAt ℝ (value (mixedTerms bs (lift terms))) z := by
  rw [mixedTerms_correct,value_lift]
  exact mixed_analyticAt ((ofRealCLM.analyticAt _).comp (polynomialInput_analyticAt terms z)) bs

/-- At a fixed positive small radius, *every* target near zero gives exactly
the same ordinary univariate root count. The radius tolerance may depend on
the physical input radius. -/
theorem small_shift_disk_count (ts : List Term) (co : Continuous (value ts))
    (hi : IsolatedZero (value ts)) {k : ℤ} (hk : HasLocalIndex (value ts) k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0<ε ∧ ∀ v : ℂ, ‖v‖<ε →
      (enclosed (numerator (ceiling ts) r (shiftedTerms v ts)) 1:ℤ)=(ceiling ts:ℤ)+k := by
  obtain ⟨R,hR,wind⟩ := hk
  obtain ⟨_,A,hA,free⟩ := hi
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hA)] with r (hr : r∈Ioo 0 (min R A))
  have pos := hr.1
  have small := lt_min_iff.mp hr.2
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn
    ⟨_, circleMap_mem_sphere 0 pos.le 0⟩ co.norm.continuousOn
  have hl : ‖z‖=r := by simpa using hz
  refine ⟨‖value ts z‖,norm_pos_iff.mpr (free z (hl ▸ pos) (hl ▸ small.2)),?_⟩
  intro v hv
  have lt (u : ℂ) (hu : u∈sphere (0:ℂ) r) : ‖v‖<‖value ts u‖ := hv.trans_le (hmin hu)
  have path : Continuous (circleMap (0:ℂ) r) := by unfold circleMap; fun_prop
  have hshift : circleWinding (value (shiftedTerms v ts)) r k := by
    rw [shiftedTerms_value]
    apply (circleWinding_iff_of_close (co.comp path) ((co.sub continuous_const).comp path) ?_).mp (wind r pos small.1)
    intro t
    simpa only [sub_sub_cancel_left,norm_neg] using lt _ (circleMap_mem_sphere 0 pos.le t)
  apply count_at_radius (shiftedTerms v ts) (show ceiling (shiftedTerms v ts)≤ceiling ts by simp [shiftedTerms,ceiling]) _ hshift
  intro w hw
  rw [shiftedTerms_value]
  apply sub_ne_zero.mpr
  intro eq
  have mem : (r:ℂ)*w∈sphere (0:ℂ) r := by simp [norm_mul,hw,abs_of_pos pos]
  exact lt_irrefl _ (eq ▸ lt _ mem)

/-- The only tested fibers here are global regular values of the actual mixed
output. The finite disk count is for the tilted target value. -/
def RegularValueDiskBound : Prop :=
  ∀ (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ), bs≠[] → (∀ b∈bs,‖b‖<1) →
    let ts := mixedTerms bs (lift terms)
    IsolatedZero (value ts) → ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0<ε → ∃ v : ℂ,
      ‖v‖<ε ∧ v≠0 ∧ IsRegularValue (value ts) v ∧
        ceiling ts≤bs.length+enclosed (numerator (ceiling ts) r (shiftedTerms v ts)) 1

theorem mixedIndexBound_iff_regularValueDiskBound : MixedIndexBound ↔ RegularValueDiskBound := by
  constructor
  · intro bound terms bs hn hb
    dsimp only
    let ts := mixedTerms bs (lift terms)
    intro hi
    have eq : value ts=mixed bs (asComplex (polynomialInput terms)) := by simp only [ts,mixedTerms_correct,value_lift]
    obtain ⟨k,hk,hbound⟩ := bound _ bs (polynomialInput_analyticAt terms 0) hn hb (eq ▸ hi)
    have reg (z : ℂ) : AnalyticAt ℝ (value ts) z := admissible_field terms bs z
    have cont := continuous_iff_continuousAt.mpr (fun z=>(reg z).continuousAt)
    apply Eventually.frequently
    filter_upwards [small_shift_disk_count ts cont hi (eq.symm ▸ hk)] with r h
    obtain ⟨δ,hδ,all⟩ := h
    intro ε he
    obtain ⟨v,hv,h0,regular⟩ := exists_small_regular_value (fun z=>(reg z).differentiableAt) (lt_min he hδ)
    have split := lt_min_iff.mp hv
    exact ⟨v,split.1,h0,regular,by
      change ceiling ts ≤ bs.length+enclosed (numerator (ceiling ts) r (shiftedTerms v ts)) 1
      have := all v split.2
      omega⟩
  · intro bounds
    apply Analytic.analytic_mixed_iff_polynomial.mpr
    intro terms bs hn hb hi
    let ts := mixedTerms bs (lift terms)
    have eq : value ts=mixed bs (asComplex (polynomialInput terms)) := by simp only [ts,mixedTerms_correct,value_lift]
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex (polynomialInput_analyticAt terms 0) bs hi
    refine ⟨k,hk,?_⟩
    have co := continuous_iff_continuousAt.mpr fun z=>(admissible_field terms bs z).continuousAt
    have often := bounds terms bs hn hb (eq.symm ▸ hi)
    obtain ⟨r,reg,ε,he,all⟩ := (often.and_eventually (small_shift_disk_count ts co (eq.symm ▸ hi) (eq.symm ▸ hk))).exists
    obtain ⟨v,hv,_,_,h⟩ := reg ε he
    have := all v hv
    change ceiling ts≤bs.length+enclosed (numerator (ceiling ts) r (shiftedTerms v ts)) 1 at h
    omega

end MixedLoewner.CartesianPolynomial
