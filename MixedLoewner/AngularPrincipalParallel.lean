import MixedLoewner.PhysicalRegularWinding
import MixedLoewner.AngularPhaseShift

/-! Holomorphic angular principal symbol on upper parallels, with its exact
displaced winding. -/
noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open Analytic Crossings

def principalParallel (bs : List ℂ) (z : ℂ) :=
  (bs.map (fun b => -ax b*Complex.sin z+ay b*Complex.cos z)).prod

theorem principalParallel_analytic (bs : List ℂ) (z : ℂ) : AnalyticAt ℂ (principalParallel bs) z := by
  induction bs with
  | nil => exact analyticAt_const
  | cons b bs ih => exact ((analyticAt_const.mul (Complex.contDiff_sin.contDiffAt.analyticAt)).add
      (analyticAt_const.mul (Complex.contDiff_cos.contDiffAt.analyticAt))).mul ih

theorem principalParallel_periodic (bs : List ℂ) : Function.Periodic (principalParallel bs) ((2*π:ℝ):ℂ) := by
  intro z; simp [principalParallel,Complex.sin_add_two_pi,Complex.cos_add_two_pi]

theorem principalParallel_real (bs : List ℂ) (t : ℝ) :
    principalParallel bs (t:ℂ)=angularPrincipal bs (angle t) := by
  simp [principalParallel,angularPrincipal,xcoord,ycoord,angle,←Complex.ofReal_sin,←Complex.ofReal_cos]

theorem winding_integer_unique {γ : ℝ→ℂ} {j k : ℤ} (hj : angularWinding γ j) (hk : angularWinding γ k) : j=k := by
  obtain ⟨a,ca,pa,eo⟩ := hj
  obtain ⟨b,cb,pb,et⟩ := hk
  have eqn := (show Lift γ a 0 (2*π) from ⟨ca,pa⟩).increment_unique two_pi_pos.le ⟨cb,pb⟩
  have hjk : (j:ℝ)=(k:ℝ) := by linarith [show (2*π)>0 from two_pi_pos, mul_left_cancel₀ two_pi_pos.ne' (eo.symm.trans (eqn.trans et))]
  exact_mod_cast hjk

theorem principalParallel_displaced (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, angularWinding (fun t=>principalParallel bs ⟨t,h⟩) (-(bs.length:ℤ)) := by
  let H := principalParallel bs
  have an (t : ℝ) : AnalyticAt ℂ H (t:ℂ) := principalParallel_analytic _ _
  have nz (t : ℝ) : H (t:ℂ)≠0 := by simpa only [H,principalParallel_real] using angularPrincipal_ne bs hb t
  have cl (h : ℝ) : H ⟨2*π,h⟩=H ⟨0,h⟩ := by
    convert principalParallel_periodic bs (⟨0,h⟩:ℂ) using 2 <;> apply Complex.ext <;> simp
  let B : PeriodPair (fun t:ℝ=>(H (t:ℂ)).re) (fun t:ℝ=>(H (t:ℂ)).im) :=
    ⟨H,fun t _=>an t,fun _=>rfl,fun _=>rfl,Eventually.of_forall cl⟩
  obtain ⟨k,hk⟩ := exists_displaced_winding (fun t _=>an t) (by simpa using nz 0) (nz _) (Eventually.of_forall cl)
  have real (t : ℝ) : ((H (t:ℂ)).re:ℂ)+I*(H (t:ℂ)).im=H (t:ℂ) := by rw [mul_comm I,Complex.re_add_im]
  have W := B.real_winding (k:=k) hk (fun t _=>by rw [real]; exact nz t)
  have W' : angularWinding (fun t=>H (t:ℂ)) k := (angularWinding_congrOn (fun t _=>real t) k).mp W
  have Wbase := angularPrincipal_winding bs hb 1 zero_lt_one
  change angularWinding (fun t=>angularPrincipal bs (circleMap 0 1 t)) _ at Wbase
  have E := winding_integer_unique W' ((angularWinding_congrOn
    (fun t _=>by simp only [H,principalParallel_real,angle_eq_circle] : EqOn (fun t=>angularPrincipal bs (circleMap 0 1 t)) (fun t=>H (t:ℂ)) _) _).mp Wbase)
  exact E ▸ hk

end MixedLoewner.SlopeOperator
