import MixedLoewner.MainPolynomialDefinitions
import MixedLoewner.AngularRotation
import MixedLoewner.TaylorPolynomial

/-! # Actual homogeneous input on every oriented slope chart

Every real multilinear Taylor diagonal admits a real slope polynomial after
an arbitrary rotation. The intrinsic mixed angular field equals the two
normalized real slope-row applications transported with their correct,
different powers of the coordinate speed. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open Analytic AngularSubresultant

private def mulCLM (u : ℂ) : ℂ →L[ℝ] ℂ := (u • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

theorem inputDiagonal_analytic {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (z : ℂ) : AnalyticAt ℝ (inputDiagonal P) z := by
  have hd : AnalyticAt ℝ (fun z : ℂ => P (fun _ => z)) z :=
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => analyticAt_id)
  exact (ofRealCLM.analyticAt _).comp hd

def inputSlope {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (u : ℂ) : ℝ[X] :=
  ((diagonalTerms (P.compContinuousLinearMap (fun _ => mulCLM u))).map
    (fun term => C term.1 * X^term.2.2)).sum

theorem inputSlope_line {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (u : ℂ) (t : ℝ) :
    (inputSlope P u).eval t = P (fun _ => u*(⟨1,t⟩:ℂ)) := by
  let Q := P.compContinuousLinearMap (fun _ => mulCLM u)
  have h := polynomialInput_diagonalTerms Q (⟨1,t⟩:ℂ)
  change (inputSlope P u).eval t=Q (fun _ => (⟨1,t⟩:ℂ))
  rw [←h]
  let l := diagonalTerms Q
  change ((l.map (fun term : ℝ × ℕ × ℕ => C term.1 * X^term.2.2)).sum).eval t=polynomialInput l ⟨1,t⟩
  induction l with
  | nil => simp [polynomialInput]
  | cons x l ih => simpa [polynomialInput] using congrArg (x.1*t^x.2.2+·) ih

theorem inputSlope_chart {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (u : ℂ) {z : ℂ} (hz : z.re≠0) :
    inputDiagonal P (u*z)=homogeneous M ((inputSlope P u).map ofRealHom) z := by
  let t := z.im / z.re
  let v : ℂ := ⟨1,t⟩
  have he : z=z.re • v := by
    apply Complex.ext <;> simp [v,t,Complex.smul_re,Complex.smul_im,smul_eq_mul,hz] <;> field_simp
  have hmul : u*z=z.re • (u*v) := by rw [←mul_smul_comm,←he]
  have hh := P.map_smul_univ (fun _ => z.re) (fun _ => u*v)
  have hs : ycoord z/xcoord z=(t:ℂ) := by change ((z.im:ℂ)/(z.re:ℂ))=((z.im/z.re : ℝ):ℂ); push_cast; rfl
  have ec : ((inputSlope P u).map ofRealHom).eval (t:ℂ)=((inputSlope P u).eval t:ℝ) :=
    (eval_map ofRealHom _).trans (Polynomial.eval₂_hom _ _)
  rw [inputDiagonal,hmul,homogeneous,hs,ec]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [hh,Complex.ofReal_mul,Complex.ofReal_pow,inputSlope_line]; rfl

theorem mixed_germ_congr (bs : List ℂ) {f g : ℂ → ℂ} {z : ℂ} (he : f =ᶠ[𝓝 z] g) :
    mixed bs f =ᶠ[𝓝 z] mixed bs g := by
  induction bs with
  | nil => exact he
  | cons b bs ih =>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with w hh
    simp only [mixed,Analytic.factor,dz,dbar,hh]

theorem angle_norm (θ : ℝ) : ‖angle θ‖=1 := by
  rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=_
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- A single formula holds on every oriented angular chart. Its right side
uses the real stable positive-chain rows for the rotated physical slopes. -/
theorem homogeneous_angular_action (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (u : ℂ) (hu : ‖u‖=1) (θ : ℝ) (hc : Real.cos θ≠0) :
    let l := b::bs
    let α := physicalShifts (rotateFactors u l)
    let G := (inputSlope P u).eval
    let K := speed θ*kappa (m+1) α (Real.tan θ)
    0<K ∧
    mixed l (inputDiagonal P) (u*angle θ) / angularPrincipal l (u*angle θ) =
      ((gauge (m+l.length) l.length (applyRow l.length (principalRow (m+1) α) G) θ : ℝ):ℂ)
      + I*(K:ℝ)*(gauge (m+l.length) bs.length (applyRow bs.length (complementaryRow (m+1) α) G) θ:ℝ) := by
  let l := b::bs
  let lr := rotateFactors u l
  let α := physicalShifts lr
  let F := inputSlope P u
  let θz := angle θ
  have hr := rotateFactors_admissible u hu l hb
  have hlen : lr.length=l.length := by simp [lr,rotateFactors]
  have htail : (rotateFactors u bs).length=bs.length := by simp [rotateFactors]
  have hG := physical_slope_action (b*u^2) (rotateFactors u bs) hr (m+1) (by omega) F (Real.tan θ)
  change 0 < kappa (m+1) α _ ∧ _ at hG
  have hin : (fun z => inputDiagonal P (u*z)) =ᶠ[𝓝 θz] homogeneous (m+lr.length) (F.map ofRealHom) := by
    filter_upwards [continuous_re.continuousAt.tendsto.eventually_ne hc] with z hz
    rw [hlen]; exact inputSlope_chart P u hz
  have htop := normalized_output_in_angle lr hr m (F.map ofRealHom) θ hc
  have hrot := normalized_rotation u hu l (z:=θz) (inputDiagonal_analytic P _)
  refine ⟨mul_pos (speed_pos hc) hG.1,?_⟩
  have eqn := hG.2
  change (LA lr.length (m+1) (slopeSymbol lr) (F.map ofRealHom)).eval (Real.tan θ:ℂ)/(slopeSymbol lr).eval (Real.tan θ:ℂ) =
    ((applyRow lr.length (principalRow (m+1) α) F.eval (Real.tan θ):ℝ):ℂ)+I*(kappa (m+1) α (Real.tan θ):ℝ)*(applyRow (rotateFactors u bs).length (complementaryRow (m+1) α) F.eval (Real.tan θ):ℝ) at eqn
  rw [←hrot,(mixed_germ_congr lr hin).self_of_nhds,htop,eqn]
  dsimp only [gauge]
  rw [htail]
  simp only [hlen,Complex.ofReal_mul,Complex.ofReal_pow]
  change _ = _+_
  simp only [l,List.length_cons,pow_succ]
  ring

end MixedLoewner.SlopeOperator
