import MixedLoewner.AnalyticDisk
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Holomorphic contour moments of all zeros in a disk

The weighted argument principle turns an integral of z^k f'(z)/f(z)
into the sum of the kth powers of all interior zeros, counted with
multiplicity. This works for analytic fibers of unrestricted degree.
-/

noncomputable section
open Complex Metric Set Filter Polynomial
open scoped Topology BigOperators Real
namespace MixedLoewner.Analytic

def analyticDiskRootMultiset (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Multiset ℂ :=
  (analyticDiskZeros f c r).val.bind (fun a => Multiset.replicate (analyticMultiplicity f a) a)

private theorem multiset_power_sum (T : Multiset ℂ) (m : ℂ → ℕ) (k : ℕ) :
    ((T.bind (fun a => Multiset.replicate (m a) a)).map (fun a => a^k)).sum =
      (T.map (fun a => (m a:ℂ)*a^k)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [ih,nsmul_eq_mul]

theorem analyticDiskRootMultiset_moment (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) :
    ((analyticDiskRootMultiset f c r).map (fun a => a^k)).sum =
      ∑ a ∈ analyticDiskZeros f c r, (analyticMultiplicity f a : ℂ)*a^k :=
  multiset_power_sum _ _ _

theorem analyticDiskRootMultiset_card (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (analyticDiskRootMultiset f c r).card = analyticDiskCount f c r := by
  have aux (T : Multiset ℂ) : (T.bind (fun a => Multiset.replicate (analyticMultiplicity f a) a)).card =
      (T.map (analyticMultiplicity f)).sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih => simp [ih]
  exact aux _

def contourMoment (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(c,r), z^k * logDeriv f z

private theorem contourPoleSum (c : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (T : Finset ℂ) (m : ℂ → ℕ) (hT : ∀ a ∈ T, a ∈ ball c r) :
    (∮ z in C(c,r), ∑ a ∈ T, (m a:ℂ)*(z^k/(z-a))) =
      2*(Real.pi:ℂ)*I * ∑ a ∈ T, (m a:ℂ)*a^k := by
  classical
  have cr (a : ℂ) (ha : a ∈ ball c r) :
      ContinuousOn (fun z : ℂ => (m a:ℂ)*(z^k/(z-a))) (sphere c r) := by
    apply continuousOn_const.mul
    apply (continuous_id.pow k).continuousOn.div (continuous_id.sub continuous_const).continuousOn
    intro z hz
    apply sub_ne_zero.mpr
    intro he
    change z = a at he
    subst z
    exact (mem_ball.mp ha).ne (mem_sphere.mp hz)
  induction T using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a T ha ih =>
    have hac := hT a (by simp)
    have ht := fun b hb => hT b (Finset.mem_insert_of_mem hb)
    have ev := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      (f := fun z : ℂ => z^k) (s := ∅) countable_empty hac (continuous_id.pow k).continuousOn
      (fun _ _ => (differentiableAt_id.pow k))
    have hcont := continuousOn_finset_sum T (fun b hb => cr b (ht b hb))
    simp only [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ((cr a hac).circleIntegrable hr.le) (hcont.circleIntegrable hr.le),
      ih ht, circleIntegral.integral_const_mul, ev]
    ring

theorem contourMoment_eq_powerSum (f : ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hn : ∀ z : ℂ, ‖z-c‖=r → f z≠0) (k : ℕ) :
    contourMoment f c r k = ((analyticDiskRootMultiset f c r).map (fun a => a^k)).sum := by
  classical
  have hb : c+(r:ℂ) ∈ closedBall c r := by simp [mem_closedBall,dist_eq_norm,abs_of_pos hr]
  have hgerm : (hf _ hb).order ≠ ⊤ := by
    rw [(hf _ hb).order_eq_zero_iff.mpr (hn _ (by simp [abs_of_pos hr]))]; simp
  have ord (a : ℂ) (ha : a ∈ closedBall c r) : (hf a ha).order ≠ ⊤ :=
    hf.order_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hb ha hgerm
  obtain ⟨T,g,hT,hg,hgn,he⟩ := factor_analytic_zeros_with_unit (isCompact_closedBall c r) hf ord
  have hin (a : ℂ) (ha : a ∈ T) : a ∈ ball c r := by
    obtain ⟨hw,hz⟩ := (hT a).mp ha
    exact mem_ball.mpr ((mem_closedBall.mp hw).lt_of_ne fun hh => hn _ (by simpa [dist_eq_norm] using hh) hz)
  have heT : T = analyticDiskZeros f c r := by
    ext a
    rw [(analytic_disk_winding c hr hf hn).1 a]
    constructor
    · exact fun ha => ⟨by simpa [mem_ball,dist_eq_norm] using hin a ha, ((hT a).mp ha).2⟩
    · exact fun ⟨ha,hz⟩ => (hT a).mpr ⟨by simpa [mem_closedBall,dist_eq_norm] using ha.le,hz⟩
  let m := analyticMultiplicity f
  let P (z : ℂ) := ∏ a ∈ T, (z-a)^(m a)
  have hfg : f = fun z => P z * g z := funext he
  have hunit : AnalyticOnNhd ℂ (fun z : ℂ => z^k * logDeriv g z) (closedBall c r) := fun z hz =>
    (analyticAt_id.pow k).mul ((hg z hz).deriv.div (hg z hz) (hgn z hz))
  have integralUnit := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    (s := ∅) countable_empty hunit.continuousOn (fun z hz => (hunit z (ball_subset_closedBall hz.1)).differentiableAt)
  have good (z : ℂ) (hz : z ∈ sphere c r) (a : ℂ) (ha : a ∈ T) : z-a ≠ 0 := by
    intro h
    have hh := hin a ha
    rw [sub_eq_zero.mp h] at hz
    exact (mem_ball.mp hh).ne (mem_sphere.mp hz)
  have hEq (z : ℂ) (hz : z ∈ sphere c r) : z^k*logDeriv f z =
      (∑ a ∈ T, (m a:ℂ)*(z^k/(z-a))) + z^k*logDeriv g z := by
    have hd (a : ℂ) : DifferentiableAt ℂ (fun w : ℂ => (w-a)^(m a)) z := by fun_prop
    have hsite := sphere_subset_closedBall hz
    have hP := logDeriv_prod T (fun a w => (w-a)^(m a)) z
      (fun a ha => pow_ne_zero _ (good z hz a ha)) (fun a _ => hd a)
    have hp : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (good z hz a ha))
    rw [hfg, logDeriv_mul z hp (hgn _ hsite) (DifferentiableAt.finset_prod (fun a _ => hd a)) (hg z hsite).differentiableAt,
      mul_add]
    congr 1
    change z^k*logDeriv (fun w => ∏ a ∈ T, (w-a)^(m a)) z = _
    rw [hP,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [logDeriv_fun_pow (f := fun w : ℂ => w-a) (by fun_prop),logDeriv_apply,
      (show deriv (fun w : ℂ => w-a) z = 1 by simp)]
    ring
  have cont : ContinuousOn (fun z : ℂ => ∑ a ∈ T, (m a:ℂ)*(z^k/(z-a))) (sphere c r) := by
    apply continuousOn_finset_sum
    intro a ha
    exact continuousOn_const.mul ((continuous_id.pow k).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn (fun z hz => good z hz a ha))
  unfold contourMoment
  rw [circleIntegral.integral_congr hr.le hEq,
    circleIntegral.integral_add (cont.circleIntegrable hr.le)
      ((hunit.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le),
    integralUnit,add_zero, contourPoleSum c hr k T m hin,analyticDiskRootMultiset_moment, ← heT]
  have hne : (2*(Real.pi:ℂ)*I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]

end MixedLoewner.Analytic
