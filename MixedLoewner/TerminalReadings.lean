import MixedLoewner.PhysicalModeMonomial

/-! # Actual input and companion traces on every recentered arc -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Every vertical trace of a carried physical field on a translated
analytic arc has the coefficient given by the corresponding derivative
of its angular profile, with precisely its radial weight loss. -/
theorem carried_descendant_trace {e P n : ℕ} {a : ℝ} {b path : ℝ → ℝ}
    {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} (hp : AnalyticAt ℝ path 0) (p0 : path 0 = a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries b e P n a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e P z))
    (j : ℕ) : ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧ C 0 = iteratedDeriv j (fun x => G (0,x)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), t^(P*j)*verticalDerivs j F (polyChart b e P (t,path t)) = t^n*C t := by
  let move := fun z : ℝ × ℝ => (z.1,path z.1+z.2)
  let b' := fun t => b t+t^P*path t
  let G' := G ∘ move
  have hm : AnalyticAt ℝ move (0,0) := analyticAt_fst.prod ((hp.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)
  have h0 : move (0,0) = (0,a) := by simp [move,p0]
  have hG' : AnalyticAt ℝ G' (0,0) := hG.comp_of_eq hm h0
  have chart (z : ℝ × ℝ) : polyChart b' e P z = polyChart b e P (move z) := by
    simp only [polyChart,b',move,mul_add,add_assoc]
  have tend : Tendsto move (𝓝 (0,0)) (𝓝 (0,a)) := h0 ▸ hm.continuousAt.tendsto
  have shifted : Carries b' e P n 0 F G' := by
    filter_upwards [tend.eventually car] with z h ht
    simpa only [chart,G',Function.comp_apply] using h ht
  have reg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.1 → AnalyticAt ℝ F (polyChart b' e P z) := by
    filter_upwards [tend.eventually regular] with z h ht
    exact chart z ▸ h ht
  let C := fun t : ℝ => angularDerivative G' j (t,0)
  have hC : AnalyticAt ℝ C 0 := (angularDerivative_analytic hG' j).comp_of_eq
    (analyticAt_id.prod (analyticAt_const (v:=(0:ℝ)))) rfl
  refine ⟨C,hC,?_,?_⟩
  · change angularDerivative G' j (0,0) = _
    rw [angularDerivative_slice hG' j]
    change iteratedDeriv j (fun u => G (0,path 0+u)) 0 = _
    rw [p0,iteratedDeriv_comp_const_add j (fun x => G (0,x)) a]
    simp
  · have norm := normalized_vertical_measurement (j:=j) hG' shifted reg
    filter_upwards [norm] with t h
    simpa only [chart,move,add_zero,C] using h

/-- On a terminal parent input chart, the measured jth input Cauchy row on
*every* such descendant has coefficient g^(j)(a), including zero coefficients.
The exponent h+(d-j)P is a nonnegative integer without any loss of precision. -/
theorem terminal_input_readings {e P d h : ℕ} {a : ℝ} {b path : ℝ → ℝ}
    {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} (hp : AnalyticAt ℝ path 0) (p0 : path 0 = a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries b e P (h+d*P) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e P z))
    (j : ℕ) (hj : j ≤ d) : ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧ C 0 = iteratedDeriv j (fun x => G (0,x)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart b e P (t,path t)) = t^(h+(d-j)*P)*C t := by
  obtain ⟨C,hC,c0,fac⟩ := carried_descendant_trace hp p0 hG car regular j
  refine ⟨C,hC,c0,?_⟩
  filter_upwards [fac,self_mem_nhdsWithin] with t ht hpos
  apply mul_left_cancel₀ (pow_ne_zero (P*j) (ne_of_gt hpos))
  rw [ht,← mul_assoc,← pow_add]
  have eql : P*j+(h+(d-j)*P)=h+d*P := by
    rw [Nat.sub_mul,Nat.mul_comm P j]
    have := Nat.mul_le_mul_right P hj
    omega
  rw [eql]

end
end MixedLoewner.RamifiedTrace
