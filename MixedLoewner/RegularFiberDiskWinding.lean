import MixedLoewner.Homotopy
import MixedLoewner.LaurentWinding

/-! # Disk contraction and addition of windings over a finite family -/
noncomputable section
open Complex Set Metric
open scoped BigOperators
namespace MixedLoewner.Analytic

/-- A continuous nonvanishing field on a closed disk has zero boundary winding. -/
theorem circleWinding_zero_of_disk {g : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hc : ContinuousOn g (closedBall 0 r)) (hn : ∀ z∈closedBall 0 r, g z≠0) :
    circleWinding g r 0 := by
  let H (s : ℝ) (z : ℂ) := g ((s:ℂ)*z)
  have mem (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : ℂ) (hz : z∈sphere (0:ℂ) r) :
      (s:ℂ)*z∈closedBall (0:ℂ) r := by
    have nr : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,nr]
    simpa using mul_le_mul_of_nonneg_right hs.2 hr.le
  have cH : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) :=
    hc.comp ((continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn
      (fun v hv => mem v.1 hv.1 v.2 hv.2)
  have no (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : ℂ) (hz : z∈sphere (0:ℂ) r) : H s z≠0 :=
    hn _ (mem s hs z hz)
  have g0 := hn 0 (mem_closedBall_self hr.le)
  have w0 : circleWinding (H 0) r 0 := by simpa [H] using circleWinding_const hr _ g0
  simpa [H] using (circleWinding_iff_of_homotopy hr cH no 0).mp w0

/-- All factors are evaluated on the same positively oriented circle. -/
theorem circleWinding_finset_prod {ι : Type*} (S : Finset ι) {r : ℝ} (hr : 0<r)
    (g : ι→ℂ→ℂ) (k : ι→ℤ) (hw : ∀ i∈S, circleWinding (g i) r (k i)) :
    circleWinding (fun z=>∏ i∈S, g i z) r (∑ i∈S, k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using circleWinding_const hr 1 one_ne_zero
  | @insert a s ha ih =>
    have wa := hw a (Finset.mem_insert_self _ _)
    have ws := ih (fun i hi=>hw i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha,Finset.sum_insert ha] using circleWinding_mul wa ws

end MixedLoewner.Analytic
