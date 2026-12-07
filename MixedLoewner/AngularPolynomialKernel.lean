import MixedLoewner.SlopeTerminalKernel
import MixedLoewner.AngularInputMultiplicity

/-! # The homogeneous polynomial kernel on the global angular line

A finite sum of genuine homogeneous monomial inputs represents every
bounded-degree slope polynomial.  This gives the angular kernel embedding,
so the terminal common factor is global rather than confined to one slope
chart.
-/
noncomputable section
open Polynomial Complex Filter Finset Set
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

/-- A bounded slope polynomial represented by an actual real homogeneous
multilinear diagonal, using the paper's divided-power test inputs. -/
def homogeneousPolynomialForm (M : ℕ) : Polynomial.degreeLT ℝ (M+1) →ₗ[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ where
  toFun F := ∑ j ∈ range (M+1), (F.val.coeff j * (j.factorial:ℝ)) • angularTestInput M j 1
  map_add' := by
    intro F G
    simp [coeff_add, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c F
    simp [coeff_smul, mul_assoc, smul_smul, Finset.smul_sum]

private theorem degreeLT_natDegree_le (M : ℕ) (F : Polynomial.degreeLT ℝ (M+1)) :
    F.val.natDegree ≤ M := by
  apply natDegree_le_of_degree_le
  exact Order.lt_succ_iff.mp (Polynomial.mem_degreeLT.mp F.property)

/-- The representation has precisely the prescribed slope polynomial. -/
theorem homogeneousPolynomialForm_slope (M : ℕ) (F : Polynomial.degreeLT ℝ (M+1)) :
    inputSlope (homogeneousPolynomialForm M F) 1 = F.val := by
  apply Polynomial.funext
  intro t
  rw [inputSlope_line]
  change (∑ j ∈ range (M+1), (F.val.coeff j * (j.factorial:ℝ)) • angularTestInput M j 1)
    (fun _ => 1*(⟨1,t⟩:ℂ)) = F.val.eval t
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  rw [Polynomial.eval_eq_sum_range' (n:=M+1) (by have := degreeLT_natDegree_le M F; omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrFun (angularTest_slope M j (by have := mem_range.mp hj; omega)
    (u:=1) (by simp)) t
  rw [inputSlope_line] at h
  rw [h]
  have hfac : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem angularInput_analytic {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (t : ℝ) :
    AnalyticAt ℝ (angularInput P) t :=
  P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic t)

/-- Angular restriction of the bounded polynomial representation is injective. -/
theorem homogeneousPolynomialForm_angular_injective (M : ℕ) :
    Function.Injective (fun F : Polynomial.degreeLT ℝ (M+1) =>
      angularInput (homogeneousPolynomialForm M F)) := by
  intro F G h
  apply Subtype.ext
  apply Polynomial.funext
  intro t
  have hc : Real.cos (Real.arctan t - 0) ≠ 0 := by
    simpa using (Real.cos_arctan_pos t).ne'
  have hf := angularInput_centered (homogeneousPolynomialForm M F) 0 (Real.arctan t) hc
  have hg := angularInput_centered (homogeneousPolynomialForm M G) 0 (Real.arctan t) hc
  have ha0 : angle 0 = 1 := by apply Complex.ext <;> simp [angle]
  rw [ha0, homogeneousPolynomialForm_slope, sub_zero, Real.tan_arctan] at hf hg
  change angularInput (homogeneousPolynomialForm M F) = angularInput (homogeneousPolynomialForm M G) at h
  rw [h] at hf
  exact mul_left_cancel₀ (pow_ne_zero M (Real.cos_arctan_pos t).ne') (hf.symm.trans hg)

/-- A homogeneous polynomial in the physical mixed kernel lies in the
common kernel of the globally defined angular coefficient rows. -/
theorem polynomial_kernel_mem_angular_common (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ)
    (F : Polynomial.degreeLT ℝ (m+(b::bs).length+1))
    (hF : homogeneousCoefficientMap (b::bs) m F = 0) :
    angularInput (homogeneousPolynomialForm (m+(b::bs).length) F) ∈
      commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) := by
  let P := homogeneousPolynomialForm (m+(b::bs).length) F
  let g := angularInput P
  let R := normalizedPolarRows (b::bs) m
  have hg : ∀ t, AnalyticAt ℝ g t := angularInput_analytic P
  have hs : inputSlope P 1 = F.val := homogeneousPolynomialForm_slope _ F
  have slopeKernel := polynomial_kernel_mem_common b bs hb m F hF
  have hp0 : applyRow (b::bs).length (principalRow (m+1) (physicalShifts (b::bs))) F.val.eval = 0 :=
    slopeKernel.1.2
  have hq0 : applyRow bs.length (complementaryRow (m+1) (physicalShifts (b::bs))) F.val.eval = 0 :=
    slopeKernel.2.2
  have germ : applyRow (b::bs).length R.1 g =ᶠ[𝓝 0] 0 ∧
      applyRow (b::bs).length R.2 g =ᶠ[𝓝 0] 0 := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, Real.cos t ≠ 0 :=
      Real.continuous_cos.continuousAt.eventually_ne (by simp)
    have rows (t : ℝ) (ht : Real.cos t ≠ 0) :
        applyRow (b::bs).length R.1 g t = 0 ∧ applyRow (b::bs).length R.2 g t = 0 := by
      have act := (homogeneous_angular_action b bs hb m P 1 (by simp) t ht).2
      rw [hs] at act
      have rot : rotateFactors (1:ℂ) (b::bs) = b::bs := by simp [rotateFactors]
      rw [rot] at act
      rw [hp0,hq0] at act
      simp only [gauge, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_add] at act
      have pol := diagonalAgreement (b::bs) m P t
      have norm := normalizedPolar_action (b::bs) m (hg t)
      change _ = polarApply (b::bs) m (fun t => (g t:ℂ)) t at pol
      simp only [one_mul] at act
      rw [←pol] at norm
      rw [act] at norm
      exact ⟨norm.1, norm.2⟩
    exact ⟨near.mono (fun t ht => (rows t ht).1),near.mono (fun t ht => (rows t ht).2)⟩
  have zeroRow (i : Fin 2) : applyRow (b::bs).length (if i=0 then R.1 else R.2) g = 0 := by
    have hr : ∀ t, RegularAt (if i=0 then R.1 else R.2) t := by
      intro t
      split_ifs
      · exact (normalizedPolar_regular (b::bs) hb m t).1
      · exact (normalizedPolar_regular (b::bs) hb m t).2
    have he : applyRow (b::bs).length (if i=0 then R.1 else R.2) g =ᶠ[𝓝 0] 0 := by
      split_ifs <;> first | exact germ.1 | exact germ.2
    have reg : AnalyticOnNhd ℝ (applyRow (b::bs).length (if i=0 then R.1 else R.2) g) univ :=
      fun t _ => applyRow_regular _ (hr t) (hg t)
    exact funext (fun t => reg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ 0) he (mem_univ t))
  have hR1 : applyRow (b::bs).length R.1 g = 0 := by simpa using zeroRow 0
  have hR2 : applyRow (b::bs).length R.2 g = 0 := by simpa using zeroRow 1
  refine ⟨⟨hg,hR1⟩,⟨hg,?_⟩⟩
  have pad : delay (angularCompanion (b::bs) m) =
      scale (fun t => (angularKappa (b::bs) m t)⁻¹) R.2 := by
    funext j t
    cases j with
    | zero =>
      change 0 = _ * (normalizedPolarRows (b::bs) m).2 0 t
      rw [(normalizedPolar_head (b::bs) hb m).2]
      simp
    | succ j => exact div_eq_inv_mul _ _
  change applyRow bs.length (angularCompanion (b::bs) m) g = 0
  rw [←applyRow_delay bs.length, pad, applyRow_scale]
  change (fun t => (angularKappa (b::bs) m t)⁻¹) * applyRow (b::bs).length R.2 g = 0
  rw [hR2,mul_zero]

end MixedLoewner.SlopeOperator
