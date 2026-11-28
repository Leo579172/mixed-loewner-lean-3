import MixedLoewner.PolarRows
import MixedLoewner.PolarFieldAction
import MixedLoewner.AngularMinorGauge
import MixedLoewner.HomogeneousAngularAction

/-! Divided-power tests in every rotated projective chart are actual
homogeneous polynomials in the underlying plane. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology ComplexConjugate BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

private def rotateBack (u : ℂ) : ℂ →L[ℝ] ℂ := ((conj u) • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

def angularTestInput (M j : ℕ) (u : ℂ) : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ :=
  (j.factorial:ℝ)⁻¹ • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin M) ℝ).compContinuousLinearMap
    (fun i => (if i.val < j then imCLM else reCLM).comp (rotateBack u))

theorem angularTest_slope (M j : ℕ) (hj : j ≤ M) {u : ℂ} (hu : ‖u‖=1) :
    (inputSlope (angularTestInput M j u) u).eval = fun t => t^j/(j.factorial:ℝ) := by
  have hcon : conj u * u=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; simp
  funext t
  rw [inputSlope_line]
  simp only [angularTestInput,ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  have r : rotateBack u (u*⟨1,t⟩) = ⟨1,t⟩ := by change conj u*(u*_) = _; rw [←mul_assoc,hcon,one_mul]
  rw [r]
  have hp (i : Fin M) : (if i.val<j then imCLM else reCLM) (⟨1,t⟩:ℂ) = if i.val<j then t else 1 := by split <;> rfl
  simp_rw [hp]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i<j then t else 1) M,Finset.prod_ite (fun _ => t) (fun _ => (1:ℝ)),Finset.prod_const_one,mul_one]
  have hset : (Finset.range M).filter (· < j) = Finset.range j := by ext i; simp; omega
  rw [hset,Finset.prod_const,Finset.card_range,div_eq_inv_mul]

theorem angle_add (a b : ℝ) : angle (a+b)=angle a*angle b := by
  apply Complex.ext <;> simp [angle,Complex.mul_re,Complex.mul_im,Real.sin_add,Real.cos_add] <;> ring

/-- The angular restriction of the test polynomial in the centered chart. -/
theorem angularTest_profile {M j : ℕ} (hj : j≤M) (c t : ℝ) (hcos : Real.cos (t-c)≠0) :
    inputDiagonal (angularTestInput M j (angle c)) (angle t) =
      ((Real.cos (t-c)^M*((Real.tan (t-c))^j/j.factorial) : ℝ):ℂ) := by
  let u := angle c
  let P := angularTestInput M j u
  let y := t-c
  have hu := angle_norm c
  have he : angle t = u*angle y := by rw [←angle_add,show c+y=t by dsimp [y];ring]
  have hs : ycoord (angle y)/xcoord (angle y)=(Real.tan y:ℝ) := by
    change (Real.sin y:ℂ)/(Real.cos y:ℂ)=_
    rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  have ec : ((inputSlope P u).map ofRealHom).eval (Real.tan y:ℂ)=((inputSlope P u).eval (Real.tan y):ℝ) :=
    (eval_map ofRealHom _).trans (Polynomial.eval₂_hom _ _)
  change inputDiagonal P (angle t) = ((Real.cos y^M*((Real.tan y)^j/j.factorial):ℝ):ℂ)
  rw [he,inputSlope_chart P u (z:=angle y) hcos,homogeneous,hs,ec,congrFun (angularTest_slope M j hj hu) (Real.tan y)]
  simp [xcoord,angle]

theorem diagonalAgreement (bs : List ℂ) (m : ℕ) :
  ∀ (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+bs.length) => ℂ) ℝ) (t : ℝ),
    mixed bs (inputDiagonal P) (angle t) = polarApply bs m (fun θ => inputDiagonal P (angle θ)) t :=
  fun P t => mixed_angle_polar bs m t (inputDiagonal_analytic P (angle t)) (inputDiagonal_homogeneous P)

/-- The same global normalized angular rows on all genuine centered tests,
expressed in the affine monic rows. -/
theorem angularTest_action (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (m : ℕ)
    (c : ℝ) (j : ℕ) (hj : j≤m+(b::bs).length) :
    let M := m+(b::bs).length
    let α := physicalShifts (rotateFactors (angle c) (b::bs))
    let F := fun t : ℝ => t^j/(j.factorial:ℝ)
    let τ := fun t : ℝ => Real.tan (t-c)
    let γ := fun t : ℝ => Real.cos (t-c)^M
    let a := fun t : ℝ => speed (t-c)^(b::bs).length * γ t
    let p := principalRow (m+1) α
    let q := scale (kappa (m+1) α) (delay (complementaryRow (m+1) α))
    let R := normalizedPolarRows (b::bs) m
    (applyRow (b::bs).length R.1 (fun t => γ t * F (τ t)) =ᶠ[𝓝 c] fun t => a t * applyRow (b::bs).length p F (τ t)) ∧
    (applyRow (b::bs).length R.2 (fun t => γ t * F (τ t)) =ᶠ[𝓝 c] fun t => a t * applyRow (b::bs).length q F (τ t)) := by
  let M := m+(b::bs).length
  let U := angularTestInput M j (angle c)
  let F := fun t : ℝ => t^j/(j.factorial:ℝ)
  let f := fun t : ℝ => Real.cos (t-c)^M * F (Real.tan (t-c))
  let l := b::bs
  let α := physicalShifts (rotateFactors (angle c) l)
  let p := principalRow (m+1) α
  let q := complementaryRow (m+1) α
  let R := normalizedPolarRows l m
  have hf (t : ℝ) (hc : Real.cos (t-c)≠0) : AnalyticAt ℝ f t := by
    have hsub : AnalyticAt ℝ (fun t : ℝ => t-c) t := analyticAt_id.fun_sub analyticAt_const
    have cos := Real.contDiff_cos.contDiffAt.analyticAt.comp hsub
    have sin := Real.contDiff_sin.contDiffAt.analyticAt.comp hsub
    have tan : AnalyticAt ℝ (fun t => Real.tan (t-c)) t := by
      simpa only [Real.tan_eq_sin_div_cos] using sin.fun_div cos hc
    exact (cos.pow M).fun_mul ((tan.pow j).div analyticAt_const (by positivity))
  have htest (t : ℝ) (hc : Real.cos (t-c)≠0) := angularTest_profile hj c t hc
  have happly {t : ℝ} (hc : Real.cos (t-c)≠0) : polarApply l m (fun t => (f t:ℂ)) t = mixed l (inputDiagonal U) (angle t) := by
    rw [diagonalAgreement l m U t]
    have he : (fun v => (f v:ℂ)) =ᶠ[𝓝 t] fun v => inputDiagonal U (angle v) := by
      filter_upwards [(Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt.eventually_ne hc] with v hv
      exact (htest v hv).symm
    have con (ls : List ℂ) (a : ℕ) {f g : ℝ→ℂ} (he : f=ᶠ[𝓝 t] g) : polarApply ls a f=ᶠ[𝓝 t] polarApply ls a g := by
      induction ls generalizing a with
      | nil => exact he
      | cons v ls ih =>
        filter_upwards [ih (a+1),(ih (a+1)).deriv] with θ h0 h1
        simp only [polarApply,h0,h1]
    exact (con l m he).self_of_nhds
  have whole (t : ℝ) (hc : Real.cos (t-c)≠0) :
      applyRow l.length R.1 f t = speed (t-c)^l.length*Real.cos (t-c)^M*applyRow l.length p F (Real.tan (t-c)) ∧
      applyRow l.length R.2 f t = speed (t-c)^l.length*Real.cos (t-c)^M*
        applyRow l.length (scale (kappa (m+1) α) (delay q)) F (Real.tan (t-c)) := by
    obtain ⟨re,im⟩ := normalizedPolar_action l m (hf t hc)
    rw [happly hc] at re im
    have H := (homogeneous_angular_action b bs hb m U (angle c) (angle_norm c) (t-c) hc).2
    have hangle : angle c*angle (t-c)=angle t := by rw [←angle_add];congr 1; ring
    rw [hangle,angularTest_slope M j hj (angle_norm c)] at H
    rw [H] at re im
    constructor
    · simpa only [Complex.add_re,Complex.mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,
        sub_self,add_zero,zero_sub,neg_zero,gauge] using re
    · rw [applyRow_scale]
      change applyRow l.length R.2 f t = _ * (_ * applyRow (bs.length+1) (delay q) F (Real.tan (t-c)))
      rw [applyRow_delay]
      have he : applyRow l.length R.2 f t = (speed (t-c)*kappa (m+1) α (Real.tan (t-c))) *
          (speed (t-c)^bs.length*Real.cos (t-c)^M*applyRow bs.length q F (Real.tan (t-c))) := by
        simpa only [Complex.add_im,Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
          one_mul,sub_zero,zero_sub,neg_zero,add_zero,zero_add,gauge] using im
      rw [he]; dsimp only [l,List.length_cons,Pi.mul_apply]; rw [pow_succ]; ring
  have hood : ∀ᶠ t in 𝓝 c, Real.cos (t-c)≠0 :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt.eventually_ne (by simp)
  exact ⟨hood.mono fun t ht => (whole t ht).1,hood.mono fun t ht => (whole t ht).2⟩

end MixedLoewner.SlopeOperator
