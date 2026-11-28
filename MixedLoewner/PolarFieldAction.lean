import MixedLoewner.PolarField
import MixedLoewner.HomogeneousAngularAction

/-! # Physical polar action of the mixed differential operator

The polar recursion is obtained by separating the radial and angular
directions in the real differential. Homogeneity is needed only under
positive real dilations, and analyticity is local at the circle point. -/
noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.SlopeOperator
open Analytic

private def dilate (s : ℝ) := s • (ContinuousLinearMap.id ℝ ℂ)

private theorem factor_dilate {F : ℂ→ℂ} {z : ℂ} (s : ℝ) (a : ℂ)
    (hf : DifferentiableAt ℝ F ((s:ℂ)*z)) :
    factor a (fun w => F ((s:ℂ)*w)) z=(s:ℂ)*factor a F ((s:ℂ)*z) := by
  have h := (hf.hasFDerivAt.comp z (dilate s).hasFDerivAt).fderiv
  change fderiv ℝ (fun w => F ((s:ℂ)*w)) z=_ at h
  have hd (v : ℂ) : (fderiv ℝ F ((s:ℂ)*z)) ((dilate s) v)=(s:ℂ)*(fderiv ℝ F ((s:ℂ)*z)) v :=
    (fderiv ℝ F ((s:ℂ)*z)).map_smul s v
  simp only [Analytic.factor,dz,dbar,h,ContinuousLinearMap.comp_apply,hd]
  ring

private theorem factor_scalar {F : ℂ→ℂ} {z : ℂ} {s a : ℂ} (hf : DifferentiableAt ℝ F z) :
    factor a (fun w => s*F w) z=s*factor a F z := by
  simp only [Analytic.factor,dz,dbar,fderiv_const_mul hf,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem mixed_scalar (bs : List ℂ) (s : ℂ) {F : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    mixed bs (fun w => s*F w) z=s*mixed bs F z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have he : mixed bs (fun w => s*F w) =ᶠ[𝓝 z] (fun w => s*mixed bs F w) :=
      hf.eventually_analyticAt.mono (fun _ hw => ih hw)
    have eqn := (mixed_germ_congr [b] he).self_of_nhds
    exact eqn.trans (factor_scalar (mixed_analyticAt hf bs).differentiableAt)

private theorem mixed_dilate (bs : List ℂ) (s : ℝ) {F : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℝ F ((s:ℂ)*z)) :
    mixed bs (fun w => F ((s:ℂ)*w)) z=(s:ℂ)^bs.length*mixed bs F ((s:ℂ)*z) := by
  induction bs generalizing z with
  | nil => simp [mixed]
  | cons b bs ih =>
    have hc : Continuous (fun w : ℂ => (s:ℂ)*w) := continuous_const.mul continuous_id
    have he : mixed bs (fun w => F ((s:ℂ)*w)) =ᶠ[𝓝 z] fun w => (s:ℂ)^bs.length*mixed bs F ((s:ℂ)*w) :=
      (hc.continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun _ hw => ih hw)
    have eqn := (mixed_germ_congr [b] he).self_of_nhds
    have hm := (mixed_analyticAt hf bs).differentiableAt
    calc
      _ = factor b (fun w => (s:ℂ)^bs.length*mixed bs F ((s:ℂ)*w)) z := eqn
      _ = (s:ℂ)^bs.length*factor b (fun w=>mixed bs F ((s:ℂ)*w)) z := factor_scalar (hm.comp z (dilate s).differentiableAt)
      _ = _ := by rw [factor_dilate s b hm]; simp [mixed,pow_succ,mul_assoc]

def PositiveHomogeneous (N : ℕ) (F : ℂ→ℂ) : Prop :=
  ∀ s : ℝ, 0<s → ∀ z : ℂ, F ((s:ℂ)*z)=(s:ℂ)^N*F z

/-- At an analytic positively homogeneous physical input the mixed output
has the expected radial degree everywhere. -/
theorem mixed_homogeneous (bs : List ℂ) (m : ℕ) {F : ℂ→ℂ}
    (hf : ∀ z, AnalyticAt ℝ F z) (hm : PositiveHomogeneous (m+bs.length) F) :
    PositiveHomogeneous m (mixed bs F) := by
  intro s hp z
  have hfun : (fun w : ℂ=>F ((s:ℂ)*w))=fun w=>(s:ℂ)^(m+bs.length)*F w := funext (hm s hp)
  have hd := mixed_dilate bs s (z:=z) (hf _)
  rw [hfun,mixed_scalar bs _ (hf _),pow_add] at hd
  exact mul_left_cancel₀ (pow_ne_zero bs.length (Complex.ofReal_ne_zero.mpr hp.ne')) (by rw [←hd]; ring)

private theorem mixed_radial (bs : List ℂ) (m : ℕ) {F : ℂ→ℂ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (hm : PositiveHomogeneous (m+bs.length) F) :
    fderiv ℝ (mixed bs F) z z=(m:ℂ)*mixed bs F z := by
  have hc : Continuous (fun s : ℝ => (s:ℂ)*z) := continuous_ofReal.mul continuous_const
  have ht : Tendsto (fun s : ℝ => (s:ℂ)*z) (𝓝 1) (𝓝 z) := by simpa using (hc.continuousAt (x:=1)).tendsto
  have eqn : (fun s : ℝ => mixed bs F ((s:ℂ)*z)) =ᶠ[𝓝 1]
      fun s : ℝ => (s:ℂ)^m*mixed bs F z := by
    filter_upwards [ht.eventually hf.eventually_analyticAt,eventually_gt_nhds (by norm_num : (0:ℝ)<1)] with s hs hp
    have hfun : (fun w : ℂ => F ((s:ℂ)*w))=fun w => (s:ℂ)^(m+bs.length)*F w := funext (hm s hp)
    have hd := mixed_dilate bs s (z:=z) hs
    rw [hfun,mixed_scalar bs _ hf,pow_add] at hd
    exact mul_left_cancel₀ (pow_ne_zero bs.length (Complex.ofReal_ne_zero.mpr hp.ne'))
      (by rw [←hd]; ring)
  have hline : HasDerivAt (fun s : ℝ => (s:ℂ)*z) z 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).ofReal_comp.mul_const z)
  have hF := (mixed_analyticAt hf bs).differentiableAt.hasFDerivAt
  have hleft := hF.comp_hasDerivAt_of_eq (x:=1) hline (by simp)
  have hright := (((hasDerivAt_id (1:ℝ)).pow m).ofReal_comp.mul_const (mixed bs F z))
  simp only [id_eq,Complex.ofReal_pow,one_pow,one_mul,mul_one,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_mul] at hright
  exact hleft.unique (hright.congr_of_eventuallyEq eqn)

theorem angle_hasDeriv (θ : ℝ) : HasDerivAt angle (I*angle θ) θ := by
  have h := (Real.hasDerivAt_cos θ).ofReal_comp.add ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const I)
  convert h using 1
  · funext t; apply Complex.ext <;> simp [angle,←Complex.ofReal_cos,←Complex.ofReal_sin]
  · apply Complex.ext <;> simp [angle,←Complex.ofReal_cos,←Complex.ofReal_sin]

private theorem factor_radial_angular (b : ℂ) (θ : ℝ) (K : ℂ→ℂ) :
    factor b K (angle θ) = radialVelocity b θ*(fderiv ℝ K (angle θ) (angle θ)) +
      angularVelocity b θ*(fderiv ℝ K (angle θ) (I*angle θ)) := by
  let w := angle θ
  have hu : w*conj w=1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,w,angle_norm]
  have ha : angularVelocity b θ=I*(b*w-conj w)/2 := by
    apply Complex.ext <;> simp [angularVelocity,ax,ay,angle,w,xcoord,ycoord,mul_re,mul_im,←Complex.ofReal_cos,←Complex.ofReal_sin] <;> ring
  rw [fderiv_wirtinger K _ (angle θ),fderiv_wirtinger K _ (I*angle θ),map_mul,conj_I,ha]
  change dz K w + b*dbar K w = (conj w+b*w)/2 * _ + I*(b*w-conj w)/2*_
  linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) -(dz K w + b*dbar K w)*hu

/-- The coordinate-free physical mixed output is the polar row evaluated on
the angular input for each degree and each angle of analyticity. -/
theorem mixed_angle_polar (bs : List ℂ) (m : ℕ) {F : ℂ→ℂ} (θ : ℝ)
    (hf : AnalyticAt ℝ F (angle θ)) (hm : PositiveHomogeneous (m+bs.length) F) :
    mixed bs F (angle θ) = polarApply bs m (fun t => F (angle t)) θ := by
  induction bs generalizing m θ with
  | nil => rfl
  | cons b bs ih =>
    have hdeg : PositiveHomogeneous (m+1+bs.length) F := by
      simpa only [List.length_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using hm
    have hK := (mixed_analyticAt hf bs).differentiableAt.hasFDerivAt
    have htrace := hK.comp_hasDerivAt θ (angle_hasDeriv θ)
    have he : (fun t => mixed bs F (angle t)) =ᶠ[𝓝 θ] polarApply bs (m+1) (fun t => F (angle t)) :=
      ((angle_hasDeriv θ).continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun t ht => ih (m+1) t ht hdeg)
    have hd := htrace.deriv
    change deriv (fun t => mixed bs F (angle t)) θ=_ at hd
    change factor b (mixed bs F) (angle θ)=_
    rw [factor_radial_angular,mixed_radial bs (m+1) hf hdeg,←hd,he.deriv_eq,ih (m+1) θ hf hdeg]
    simp only [polarApply,Nat.cast_add,Nat.cast_one]
    ring

theorem inputDiagonal_homogeneous {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) :
    PositiveHomogeneous M (inputDiagonal P) := by
  intro s _ z
  have h := P.map_smul_univ (fun _ => s) (fun _ => z)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  simpa [inputDiagonal,← Complex.ofReal_mul,←Complex.ofReal_pow,Complex.real_smul] using congrArg Complex.ofReal h

end MixedLoewner.SlopeOperator
