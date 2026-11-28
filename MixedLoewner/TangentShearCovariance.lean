import MixedLoewner.PreparedTangentShear
import MixedLoewner.Normalization
import MixedLoewner.AngularRotation

/-! Pullback of the mixed differential by a change of transverse coordinate.
The shear fixes the tangent axis and has determinant one. Its action on
each Wirtinger factor preserves the open unit disk. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology ComplexConjugate
namespace MixedLoewner.Characteristic
open Analytic

private def shearA (τ : ℝ) : ℂ := 1-(τ:ℂ)*I/2
private def shearB (τ : ℝ) : ℂ := (τ:ℂ)*I/2

/-- Coefficient of the pulled-back factor for the shear (x,y) ↦ (x+τ y,y). -/
def shearedFactor (τ : ℝ) (β : ℂ) : ℂ :=
  (β*shearA τ-conj (shearB τ))/(conj (shearA τ)-β*shearB τ)

private theorem conj_two_shear : conj (2:ℂ)=2 := map_ofNat _ _

private theorem det_shear (τ : ℝ) :
    shearA τ * conj (shearA τ) - shearB τ * conj (shearB τ) = 1 := by
  simp [shearA,shearB,map_div,map_sub,map_mul,conj_two_shear]
  ring

private theorem factor_denominator (τ : ℝ) {β : ℂ} (hb : ‖β‖<1) :
    ‖β*shearA τ-conj (shearB τ)‖ < ‖conj (shearA τ)-β*shearB τ‖ := by
  have sq : normSq (conj (shearA τ)-β*shearB τ) - normSq (β*shearA τ-conj (shearB τ)) = 1-normSq β := by
    simp [shearA,shearB,Complex.normSq_apply,mul_re,mul_im,sub_re,sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,conj_two_shear]
    ring
  simp only [Complex.normSq_eq_norm_sq] at sq
  nlinarith [norm_nonneg β, norm_nonneg (β*shearA τ-conj (shearB τ)),
    norm_nonneg (conj (shearA τ)-β*shearB τ)]

theorem shearedFactor_admissible (τ : ℝ) {β : ℂ} (hb : ‖β‖<1) : ‖shearedFactor τ β‖<1 := by
  have h := factor_denominator τ hb
  rw [shearedFactor,norm_div,div_lt_one ((norm_nonneg _).trans_lt h)]
  exact h

private theorem shear_mul (τ : ℝ) {β : ℂ} (hb : ‖β‖<1) :
    let γ := shearedFactor τ β
    (shearA τ+γ*shearB τ)≠0 ∧
    conj (shearB τ)+γ*conj (shearA τ)=(shearA τ+γ*shearB τ)*β := by
  let A := shearA τ
  let B := shearB τ
  have hd : conj A-β*B≠0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (factor_denominator τ hb))
  have hdet : A*conj A-B*conj B=1 := det_shear τ
  have prod : (A+shearedFactor τ β*B)*(conj A-β*B)=1 := by
    change (A+(β*A-conj B)/(conj A-β*B)*B)*(conj A-β*B)=1
    field_simp [hd]
    linear_combination hdet
  dsimp only
  refine ⟨fun h => by rw [show A+shearedFactor τ β*B=0 from h,zero_mul] at prod; exact zero_ne_one prod,?_⟩
  change conj B+((β*A-conj B)/(conj A-β*B))*conj A=(A+((β*A-conj B)/(conj A-β*B))*B)*β
  field_simp [hd]
  ring


private theorem factor_pullback_shear (τ : ℝ) {β : ℂ} (hb : ‖β‖<1) {F : ℂ→ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (tangentShear τ z)) :
    factor (shearedFactor τ β) (F ∘ tangentShear τ) z =
      (shearA τ+shearedFactor τ β*shearB τ)*factor β F (tangentShear τ z) := by
  let L := tangentShear τ
  let γ := shearedFactor τ β
  have h := (hF.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hx : L 1=1 := tangentShear_one τ
  have hy : L I=(τ:ℂ)+I := by simp [L,add_comm]
  have expand : factor γ (F ∘ L) z = (shearA τ+γ*shearB τ)*dz F (L z)+
        (conj (shearB τ)+γ*conj (shearA τ))*dbar F (L z) := by
    change (fderiv ℝ (F ∘ L) z 1-I*fderiv ℝ (F ∘ L) z I)/2 +
      γ*((fderiv ℝ (F ∘ L) z 1+I*fderiv ℝ (F ∘ L) z I)/2)=_
    rw [h]
    simp only [ContinuousLinearMap.comp_apply,hx,hy]
    rw [fderiv_wirtinger F (L z) 1,fderiv_wirtinger F (L z) ((τ:ℂ)+I)]
    simp [shearA,shearB,map_add,conj_two_shear]
    ring_nf
    simp only [I_sq]
    ring
  change factor γ (F ∘ L) z = _
  rw [expand,(shear_mul τ hb).2]
  unfold factor
  ring

/-- The product of the scalar multipliers of the pulled-back factors. -/
def shearMultiplier (τ : ℝ) (bs : List ℂ) : ℂ :=
  (bs.map (fun β => shearA τ+shearedFactor τ β*shearB τ)).prod

theorem shearMultiplier_ne_zero (τ : ℝ) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) :
    shearMultiplier τ bs≠0 := by
  induction bs with
  | nil => simp [shearMultiplier]
  | cons b bs ih =>
    exact mul_ne_zero (shear_mul τ (hb _ List.mem_cons_self)).1
      (ih (fun a ha=>hb a (List.mem_cons_of_mem _ ha)))

/-- The whole mixed output pulls back by the same change of coordinates,
up to a nonzero constant, with no degree restriction. -/
theorem mixed_tangentShear (τ : ℝ) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    {F : ℂ→ℂ} {z : ℂ} (hF : AnalyticAt ℝ F (tangentShear τ z)) :
    mixed (bs.map (shearedFactor τ)) (F ∘ tangentShear τ) z =
      shearMultiplier τ bs*mixed bs F (tangentShear τ z) := by
  let L := tangentShear τ
  induction bs generalizing z with
  | nil => simp [mixed,shearMultiplier]
  | cons b bs ih =>
    let γ := shearedFactor τ b
    have ht (a) (ha : a∈bs) := hb a (List.mem_cons_of_mem b ha)
    have ha := (mixed_analyticAt hF bs).differentiableAt
    have eq : mixed (bs.map (shearedFactor τ)) (F ∘ L) =ᶠ[𝓝 z]
        fun w=> shearMultiplier τ bs * mixed bs F (L w) :=
      (L.continuous.continuousAt.tendsto.eventually hF.eventually_analyticAt).mono
        (fun w hw => ih ht hw)
    have deriv_eq : factor γ (mixed (bs.map (shearedFactor τ)) (F ∘ L)) z =
        factor γ (fun w=>shearMultiplier τ bs*mixed bs F (L w)) z := by
      simp only [Analytic.factor,dz,dbar,eq.fderiv_eq]
    have diff : DifferentiableAt ℝ (mixed bs F ∘ L) z := ha.comp z L.differentiableAt
    have scale : factor γ (fun w=>shearMultiplier τ bs*mixed bs F (L w)) z =
        shearMultiplier τ bs*factor γ (mixed bs F ∘ L) z := by
      change factor γ (fun w => shearMultiplier τ bs*(mixed bs F ∘ L) w) z=_
      simp only [Analytic.factor,dz,dbar,fderiv_const_mul diff,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    change factor γ (mixed (bs.map (shearedFactor τ)) (F ∘ L)) z =
      ((shearA τ+γ*shearB τ) *shearMultiplier τ bs)*factor b (mixed bs F) (L z)
    rw [deriv_eq,scale,factor_pullback_shear τ (hb b List.mem_cons_self) ha]
    ring

private theorem shear_injective_zero (τ : ℝ) (w : ℂ) (h : tangentShear τ w=0) : w=0 := by
  have im0 := congrArg Complex.im h
  have re0 := congrArg Complex.re h
  simp only [tangentShear_apply,add_re,ofReal_re,add_im,ofReal_im,add_zero,zero_im,zero_re] at im0 re0
  apply Complex.ext
  · simpa [im0] using re0
  · exact im0

theorem exists_tangentShear_mixed_isolated (τ : ℝ) {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃ cs : List ℂ, cs.length=bs.length ∧ (∀ c∈cs, ‖c‖<1) ∧
      IsolatedZero (mixed cs (asComplex (u ∘ tangentShear τ))) := by
  let L := tangentShear τ
  let F := asComplex u
  have hA : AnalyticAt ℝ F 0 := (ofRealCLM.analyticAt _).comp hu
  have hc : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.continuousAt.tendsto (x:=(0:ℂ))
  have eq : mixed (bs.map (shearedFactor τ)) (asComplex (u ∘ L)) =ᶠ[𝓝 0]
      fun w => shearMultiplier τ bs * mixed bs F (L w) :=
    (hc.eventually hA.eventually_analyticAt).mono fun w hw => mixed_tangentShear τ bs hb hw
  refine ⟨bs.map (shearedFactor τ),by simp,?_,(isolatedZero_congr_germ eq).mpr ?_⟩
  · intro c hc
    obtain ⟨β,hβ,rfl⟩ := List.mem_map.mp hc
    exact shearedFactor_admissible τ (hb β hβ)
  · obtain ⟨h₀,R,hR,hn⟩ := hi
    have ev := hc.eventually (ball_mem_nhds (0:ℂ) hR)
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp ev
    refine ⟨by simp [L,F,h₀],δ,hδ,?_⟩
    intro w hw hw'
    have inside := hball (y:=w) (by simpa [dist_zero_right] using hw')
    exact mul_ne_zero (shearMultiplier_ne_zero τ bs hb) (hn _ (norm_pos_iff.mpr
      (fun nz => (norm_pos_iff.mp hw) (shear_injective_zero τ w nz))) (by simpa [mem_ball,dist_zero_right] using inside))

end MixedLoewner.Characteristic
