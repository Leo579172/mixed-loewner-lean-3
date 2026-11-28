import MixedLoewner.AngularGauge
import MixedLoewner.PhysicalSlopeRows
import MixedLoewner.HomogeneousCoordinates

/-! # Oriented rotations and normalized mixed angular fields

Rotating the angular chart changes every mixed coefficient by the same unit
factor. The mixed differential and angular symbol gain precisely the same
complex multiplier, so their normalized quotient agrees on all overlaps. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators ComplexConjugate
namespace MixedLoewner.SlopeOperator
open Analytic

def rotateFactors (u : ℂ) (bs : List ℂ) := bs.map (fun b => b*u^2)

theorem rotateFactors_admissible (u : ℂ) (hu : ‖u‖=1) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) :
    ∀ a ∈ rotateFactors u bs, ‖a‖<1 := by
  intro a ha
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
  simpa [norm_mul,norm_pow,hu] using hb b hb'

private def mult (u : ℂ) := (u • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

private theorem unit_cancel (u : ℂ) (hu : ‖u‖=1) : u*conj u=1 := by
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]

private theorem rotate_factor (b u : ℂ) (hu : ‖u‖=1) {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (u*z)) :
    factor (b*u^2) (fun x => F (u*x)) z=u*factor b F (u*z) := by
  have h := (hF.hasFDerivAt.comp z (mult u).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => F (u*x)) z=_ at h
  simp only [Analytic.factor,dz,dbar,h,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ F (u*z) (u*1)-I*fderiv ℝ F (u*z) (u*I))/2+
    b*u^2*((fderiv ℝ F (u*z) (u*1)+I*fderiv ℝ F (u*z) (u*I))/2)=_
  rw [mul_one,fderiv_wirtinger F (u*z) u,fderiv_wirtinger F (u*z) (u*I),map_mul,conj_I]
  change _=u*(dz F (u*z)+b*dbar F (u*z))
  have hsq : u^2*conj u=u := by rw [pow_two,mul_assoc,unit_cancel u hu,mul_one]
  linear_combination (norm := (ring_nf; simp only [I_sq]; ring))
    b*dbar F (u*z)*hsq

private theorem factor_const_mul {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (a b : ℂ) :
    factor b (fun w => a*F w) z=a*factor b F z := by
  simp only [Analytic.factor,dz,dbar,fderiv_const_mul hF,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem mixed_rotation (u : ℂ) (hu : ‖u‖=1) (bs : List ℂ) {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℝ F (u*z)) :
    mixed (rotateFactors u bs) (fun x => F (u*x)) z=u^bs.length*mixed bs F (u*z) := by
  induction bs generalizing z with
  | nil => simp [rotateFactors,mixed]
  | cons b bs ih =>
    have hc : ContinuousAt (fun x : ℂ => u*x) z := continuousAt_const.mul continuousAt_id
    have hh : mixed (rotateFactors u bs) (fun x => F (u*x)) =ᶠ[𝓝 z] fun w => u^bs.length*mixed bs F (u*w) :=
      (hc.tendsto.eventually hF.eventually_analyticAt).mono (fun w hw => ih hw)
    have hd := (mixed_analyticAt hF bs).differentiableAt
    change factor (b*u^2) (mixed (rotateFactors u bs) (fun x => F (u*x))) z = _
    have hg : factor (b*u^2) (mixed (rotateFactors u bs) (fun x => F (u*x))) z =
        factor (b*u^2) (fun w => u^bs.length*mixed bs F (u*w)) z := by
      simp only [Analytic.factor,dz,dbar,hh.fderiv_eq]
    rw [hg,factor_const_mul (F:=fun w => mixed bs F (u*w)) (hd.comp z (mult u).differentiableAt),rotate_factor b u hu hd]
    simp [mixed,pow_succ,mul_assoc]

theorem angularPrincipal_rotation (u : ℂ) (hu : ‖u‖=1) (bs : List ℂ) (z : ℂ) :
    angularPrincipal (rotateFactors u bs) z=u^bs.length*angularPrincipal bs (u*z) := by
  have hh (a v : ℂ) : -ax a*ycoord v+ay a*xcoord v= -I/2*(conj v-a*v) := by
    apply Complex.ext <;> norm_num [xcoord,ycoord,ax,ay,mul_re,mul_im] <;> ring
  induction bs with
  | nil => simp [angularPrincipal,rotateFactors]
  | cons b bs ih =>
    change (-ax (b*u^2)*ycoord z+ay (b*u^2)*xcoord z)*angularPrincipal (rotateFactors u bs) z=
      u^(bs.length+1)*((-ax b*ycoord (u*z)+ay b*xcoord (u*z))*angularPrincipal bs (u*z))
    rw [ih,hh,hh,map_mul,pow_succ]
    linear_combination (u^bs.length)*I/2*conj z*(angularPrincipal bs (u*z))*(unit_cancel u hu)

/-- A single intrinsic normalized scalar field is observed in every chart,
including charts centered at the two points with x=0 in the original axes. -/
theorem normalized_rotation (u : ℂ) (hu : ‖u‖=1) (bs : List ℂ) {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℝ F (u*z)) :
    mixed (rotateFactors u bs) (fun x => F (u*x)) z / angularPrincipal (rotateFactors u bs) z =
      mixed bs F (u*z)/angularPrincipal bs (u*z) := by
  have hn : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [mixed_rotation u hu bs hF,angularPrincipal_rotation u hu,mul_div_mul_left _ _ (pow_ne_zero _ hn)]

/-- In particular, every unit-circle point has a regular slope-zero chart;
the same normalized physical scalar can be evaluated in it. -/
theorem normalized_at_unit {w : ℂ} (hw : ‖w‖=1) (bs : List ℂ) {F : ℂ → ℂ} (hF : AnalyticAt ℝ F w) :
    mixed bs F w / angularPrincipal bs w =
      mixed (rotateFactors w bs) (fun x => F (w*x)) 1 / angularPrincipal (rotateFactors w bs) 1 := by
  simpa using (normalized_rotation w hw bs (z:=1) (by simpa using hF)).symm

end MixedLoewner.SlopeOperator
