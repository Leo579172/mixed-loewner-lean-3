import MixedLoewner.RegularValueDiskTest
import MixedLoewner.CompactRegularFiber
import MixedLoewner.WirtingerFiberCount

/-! # The mixed index problem as a signed count of regular polynomial preimages

At every sufficiently small radius every sufficiently small regular target
has signed count exactly equal to the index at the origin. Hence it suffices
to find arbitrarily small regular targets on arbitrarily small disks with
the requisite lower bound. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.CartesianPolynomial
open Analytic

/-- The signed number of preimages of a regular value in a chosen disk,
using the real Jacobian determinant. -/
def signedRegularCount (f : ℂ→ℂ) (S : Finset ℂ) : ℤ :=
  ∑ a∈S, if 0<(fderiv ℝ f a).det then (1:ℤ) else -1

/-- Every sufficiently small regular shift has exactly the original index
as its signed real-Jacobian count of preimages in the physical disk. -/
theorem eventually_signed_regular_fiber
    {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0<ε ∧ ∀ v : ℂ, ‖v‖<ε → IsRegularValue f v →
      ∃ S : Finset ℂ, (∀ a : ℂ, a∈S ↔ a∈closedBall (0:ℂ) r ∧ f a=v) ∧
        signedRegularCount f S=k := by
  classical
  obtain ⟨R,hR,wind⟩ := hk
  obtain ⟨_,A,hA,free⟩ := hi
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hA)] with r (hr : r∈Ioo 0 (min R A))
  have pos := hr.1
  have small := lt_min_iff.mp hr.2
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn
    ⟨_,circleMap_mem_sphere 0 pos.le 0⟩ hf.continuous.norm.continuousOn
  have rz : ‖z‖=r := by simpa using hz
  refine ⟨‖f z‖,norm_pos_iff.mpr (free z (rz ▸ pos) (rz ▸ small.2)),?_⟩
  intro v hv regular
  let g (a : ℂ) := f a-v
  have dg (a : ℂ) : fderiv ℝ g a=fderiv ℝ f a := fderiv_sub_const v
  have co : Continuous g := hf.continuous.sub continuous_const
  have ps : Continuous (circleMap (0:ℂ) r) := by unfold circleMap; fun_prop
  have less (w : ℂ) (hw : w∈sphere (0:ℂ) r) : ‖v‖<‖f w‖ := hv.trans_le (hmin hw)
  have shifted : circleWinding g r k := by
    apply (circleWinding_iff_of_close (hf.continuous.comp ps) (co.comp ps) ?_).mp (wind r pos small.1)
    intro θ
    simpa only [g,sub_sub_cancel_left,norm_neg] using less _ (circleMap_mem_sphere 0 pos.le θ)
  have finite := finite_regular_fiber_closedBall hf 0 r v (fun a _ eq => regular a eq)
  let S := finite.toFinset
  have mem (a : ℂ) : a∈S ↔ a∈closedBall (0:ℂ) r ∧ f a=v := finite.mem_toFinset
  have zeros (a : ℂ) : a∈S ↔ a∈closedBall (0:ℂ) r ∧ g a=0 := by simpa only [g,sub_eq_zero] using mem a
  have inside (a : ℂ) (ha : a∈S) : ‖a‖<r := by
    obtain ⟨ball,fiber⟩ := (mem a).mp ha
    have le : ‖a‖≤r := by simpa using ball
    refine le.lt_of_ne (fun eq => ?_)
    exact (less a (by simpa using eq)).ne (congrArg norm fiber).symm
  have sig := circleWinding_eq_signed_fiber (f:=g) (r:=r) pos S co zeros inside (fun a _ => ((hf.differentiable (by decide)) a).sub_const _)
    (fun a ha => (dg a).symm ▸ regular a ((mem a).mp ha).2)
  refine ⟨S,mem,?_⟩
  have identical : signedRegularCount g S=signedRegularCount f S := by simp only [signedRegularCount,dg]
  exact identical ▸ circleWinding_unique sig shifted

def RegularFiberBoundWith (count : (ℂ→ℂ) → Finset ℂ → ℤ) : Prop :=
  ∀ (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ), bs≠[] → (∀ b∈bs, ‖b‖<1) →
    let f := value (mixedTerms bs (lift terms))
    IsolatedZero f → ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0<ε → ∃ v : ℂ,
      ‖v‖<ε ∧ v≠0 ∧ IsRegularValue f v ∧
      ∃ S : Finset ℂ, (∀ a, a∈S ↔ a∈closedBall (0:ℂ) r ∧ f a=v) ∧
        -(bs.length:ℤ) ≤ count f S

/-- Regular polynomial fibers counted by the real Jacobian sign. -/
def SignedRegularFiberBound : Prop := RegularFiberBoundWith signedRegularCount

theorem mixedIndexBound_iff_signedRegularFiberBound :
    MixedIndexBound ↔ SignedRegularFiberBound := by
  constructor
  · intro bound terms bs hn hb
    dsimp only
    let f := value (mixedTerms bs (lift terms))
    intro hi
    have eq : f=mixed bs (asComplex (polynomialInput terms)) := by simp only [f,mixedTerms_correct,value_lift]
    obtain ⟨k,hk,lb⟩ := bound _ bs (polynomialInput_analyticAt terms 0) hn hb (eq ▸ hi)
    have cf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr (fun z => (admissible_field terms bs z).contDiffAt)
    apply Eventually.frequently
    filter_upwards [eventually_signed_regular_fiber cf hi (eq.symm ▸ hk)] with r h
    obtain ⟨δ,hδ,all⟩ := h
    intro ε he
    obtain ⟨v,hv,hnz,reg⟩ := exists_small_regular_value (cf.differentiable (by decide)) (lt_min he hδ)
    obtain ⟨S,mem,sum⟩ := all v (lt_min_iff.mp hv).2 reg
    exact ⟨v,(lt_min_iff.mp hv).1,hnz,reg,S,mem,sum.symm ▸ lb⟩
  · intro bound
    apply analytic_mixed_iff_polynomial.mpr
    intro terms bs hn hb hi
    let f := value (mixedTerms bs (lift terms))
    have eq : f=mixed bs (asComplex (polynomialInput terms)) := by simp only [f,mixedTerms_correct,value_lift]
    have cf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr (fun z => (admissible_field terms bs z).contDiffAt)
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex (polynomialInput_analyticAt terms 0) bs hi
    have iso : IsolatedZero f := eq.symm ▸ hi
    obtain ⟨r,witness,δ,hδ,all⟩ := ((bound terms bs hn hb iso).and_eventually
      (eventually_signed_regular_fiber cf iso (eq.symm ▸ hk))).exists
    obtain ⟨v,hv,_,reg,S,mem,lb⟩ := witness δ hδ
    obtain ⟨T,memT,sum⟩ := all v hv reg
    have same : S=T := Finset.ext (fun a => (mem a).trans (memT a).symm)
    exact ⟨k,hk,by rw [same,sum] at lb; exact lb⟩

/-- The two strictly oriented kinds of preimage can be read directly from
the moduli of the Wirtinger derivatives of the explicit polynomial field. -/
def wirtingerRegularCount (f : ℂ→ℂ) (S : Finset ℂ) : ℤ :=
  ((S.filter (fun a => ‖dbar f a‖<‖dz f a‖)).card:ℤ) -
  ((S.filter (fun a => ‖dz f a‖<‖dbar f a‖)).card:ℤ)

private theorem regular_count_transfer {A B : (ℂ→ℂ) → Finset ℂ → ℤ}
    (h : ∀ f S, (∀ a∈S, (fderiv ℝ f a).det≠0) → A f S=B f S) :
    RegularFiberBoundWith A → RegularFiberBoundWith B := by
  intro bound terms bs hn ha
  dsimp only
  intro hi
  apply (bound terms bs hn ha hi).mono
  intro r good ε he
  obtain ⟨v,small,nonzero,regular,S,mem,lb⟩ := good ε he
  exact ⟨v,small,nonzero,regular,S,mem,(h _ S (fun a ha => regular a ((mem a).mp ha).2)) ▸ lb⟩

/-- The analytic conjecture is equivalent to this real polynomial counting
problem: on the small regular fibers the number of preimages where the
antiholomorphic derivative dominates exceeds the opposite count by at most
the differential order. -/
theorem mixedIndexBound_iff_wirtingerRegularFiberBound :
    MixedIndexBound ↔ RegularFiberBoundWith wirtingerRegularCount := by
  rw [mixedIndexBound_iff_signedRegularFiberBound]
  constructor
  · exact regular_count_transfer (fun f S reg => signedJacobian_sum_eq_wirtinger_cards f S reg)
  · exact regular_count_transfer (fun f S reg => (signedJacobian_sum_eq_wirtinger_cards f S reg).symm)

end MixedLoewner.CartesianPolynomial
