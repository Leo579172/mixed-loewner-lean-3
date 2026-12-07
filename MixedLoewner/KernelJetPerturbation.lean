import MixedLoewner.TerminalKernelJets
import MixedLoewner.RankModeChart
import MixedLoewner.RamifiedF1Cap

/-! # Local perturbations at input multiplicity at most the operator order

A full analytic kernel supplies monomial jet interpolants by jet
surjectivity. The inhomogeneous perturbation can be chosen to be x^k/k!:
its image is an analytic positive unit at zero, which suffices after
normalizing the output by that unit. No generic ODE-existence theorem is
needed for this part of the weighted Rolle proof.
-/
noncomputable section
open Filter Set Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open private divide_slice_jets from MixedLoewner.RankModeChart

/-- The ordinary jet of a monomial at the origin. -/
theorem monomial_initial_jet (i j : ℕ) :
    iteratedDeriv i (fun x : ℝ => x^j) 0 = if i=j then (j.factorial:ℝ) else 0 := by
  have val : (fun x : ℝ => x^j)=(X^j:ℝ[X]).eval := by ext x; simp
  rw [val,MixedLoewner.Crossings.iterated_polynomial_eval]
  change ((derivative^[i]) (X^j:ℝ[X])).eval 0=_
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  by_cases eq : i=j
  · subst j
    simp [Nat.descFactorial_self,nsmul_eq_mul]
  · simp [coeff_X_pow,eq,Ne.symm eq,nsmul_eq_mul]

/-- Vanishing lower ordinary jets gives an actual analytic power factor. -/
theorem analytic_power_factor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ)
    (zero : ∀ j<k, iteratedDeriv j f 0=0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      R 0=iteratedDeriv k f 0/(k.factorial:ℝ) ∧
      f =ᶠ[𝓝 0] fun x => x^k*R x :=
  divide_slice_jets hf k zero

/-- Analytic kernel elements with all prescribed monomial jets. Their
remainders vanish to order k, uniformly in the finite basis index. -/
theorem kernel_monomial_interpolants {k : ℕ} {A : Row}
    (monic : A 0 0=1) (regular : RegularAt A 0) (bounded : Bounded A k)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A)) :
    ∃ ψ R : Fin k → ℝ → ℝ,
      (∀ j x, AnalyticAt ℝ (ψ j) x) ∧ (∀ j, applyRow k A (ψ j)=0) ∧
      (∀ j, AnalyticAt ℝ (R j) 0) ∧
      ∀ j, ψ j =ᶠ[𝓝 0] fun x => x^j.val+x^k*R j x := by
  have surj := kernelJet_surjective_of_finrank monic regular bounded dimension
  choose φ jets using fun j : Fin k => surj (fun i => if i=j then (j.val.factorial:ℝ) else 0)
  have eqjet (j : Fin k) (i : ℕ) (hi : i<k) :
      iteratedDeriv i (φ j).val 0=if i=j.val then (j.val.factorial:ℝ) else 0 := by
    have h := congrFun (jets j) ⟨i,hi⟩
    simpa only [kernelJet,LinearMap.coe_mk,AddHom.coe_mk,Fin.ext_iff] using h
  have zeros (j : Fin k) (i : ℕ) (hi : i<k) :
      iteratedDeriv i ((φ j).val-(fun x : ℝ => x^j.val)) 0=0 := by
    change iteratedDeriv i ((φ j).val-id^j.val) 0=0
    rw [iteratedDeriv_sub ((φ j).property.1 0).contDiffAt ((analyticAt_id.pow j.val).contDiffAt),
      eqjet j i hi]
    change (if i=j.val then (j.val.factorial:ℝ) else 0)-iteratedDeriv i (fun x : ℝ=>x^j.val) 0=0
    rw [monomial_initial_jet,sub_self]
  choose R hR valR factor using fun j : Fin k => analytic_power_factor
    (((φ j).property.1 0).sub (analyticAt_id.pow j.val)) k (zeros j)
  refine ⟨fun j => (φ j).val,R,fun j => (φ j).property.1,fun j => (φ j).property.2,hR,?_⟩
  intro j
  filter_upwards [factor j] with x h
  change (φ j).val x-x^j.val=x^k*R j x at h
  linarith

/-- A concrete perturbation with zero initial k-jet and unit output value. -/
def polynomialParticular (k : ℕ) (x : ℝ) : ℝ := (k.factorial:ℝ)⁻¹*x^k

theorem polynomialParticular_analytic (k : ℕ) (x : ℝ) : AnalyticAt ℝ (polynomialParticular k) x :=
  analyticAt_const.mul (analyticAt_id.pow k)

theorem polynomialParticular_jet (k j : ℕ) :
    iteratedDeriv j (polynomialParticular k) 0 = if j=k then 1 else 0 := by
  rw [show polynomialParticular k=(fun x : ℝ => (k.factorial:ℝ)⁻¹*x^k) from rfl,
    iteratedDeriv_const_mul ((analyticAt_id.pow k).contDiffAt),monomial_initial_jet]
  split_ifs <;> simp [Nat.factorial_ne_zero]

/-- Its operator image is analytic and positive near zero, with value one. -/
theorem polynomialParticular_image_unit {k : ℕ} {A : Row}
    (monic : A 0 0=1) (regular : RegularAt A 0) :
    AnalyticAt ℝ (applyRow k A (polynomialParticular k)) 0 ∧
      applyRow k A (polynomialParticular k) 0=1 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), 0<applyRow k A (polynomialParticular k) x := by
  have ha : AnalyticAt ℝ (applyRow k A (polynomialParticular k)) 0 := by
    unfold applyRow
    apply Finset.analyticAt_sum
    intro j hj
    exact (regular j).mul (by
      rw [iteratedDeriv_eq_iterate]
      exact (polynomialParticular_analytic k 0).iterated_deriv _)
  have value : applyRow k A (polynomialParticular k) 0=1 := by
    rw [applyRow_of_zero_lower_jets k A _ 0 monic
      (fun j hj => by rw [polynomialParticular_jet,if_neg (by omega)]),polynomialParticular_jet,if_pos rfl]
  exact ⟨ha,value,ha.continuousAt.eventually (lt_mem_nhds (by rw [value]; norm_num))⟩

/-- Perturbing by η x^k/k! preserves every input derivative below k. -/
theorem polynomialParticular_preserves_lower_jets {k : ℕ} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) (η : ℝ) (j : ℕ) (hj : j<k) :
    iteratedDeriv j (fun x => g x+η*polynomialParticular k x) 0=iteratedDeriv j g 0 := by
  change iteratedDeriv j (g+(fun _=>η)*polynomialParticular k) 0=_
  rw [iteratedDeriv_add hg.contDiffAt (analyticAt_const.mul (polynomialParticular_analytic k 0)).contDiffAt]
  change iteratedDeriv j g 0+iteratedDeriv j (fun x=>η*polynomialParticular k x) 0=_
  rw [iteratedDeriv_const_mul (polynomialParticular_analytic k 0).contDiffAt,
    polynomialParticular_jet,if_neg (by omega),mul_zero,add_zero]

/-- The polynomial inhomogeneous perturbation is a constant shift after
dividing the output by a positive analytic unit. -/
theorem polynomialParticular_output_normalization {k : ℕ} {A : Row}
    (monic : A 0 0=1) (regular : RegularAt A 0)
    {g : ℝ→ℝ} (hg : ∀ x, AnalyticAt ℝ g x) :
    let w := applyRow k A (polynomialParticular k)
    let q := fun x => applyRow k A g x/w x
    AnalyticAt ℝ q 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), 0<w x ∧
      ∀ η : ℝ, applyRow k A (fun y=>g y+η*polynomialParticular k y) x=w x*(q x+η) := by
  dsimp only
  obtain ⟨hw,w0,positive⟩ := polynomialParticular_image_unit monic regular
  have hh : AnalyticAt ℝ (applyRow k A g) 0 := by
    unfold applyRow
    apply Finset.analyticAt_sum
    intro j hj
    exact (regular j).mul (by rw [iteratedDeriv_eq_iterate]; exact (hg 0).iterated_deriv _)
  refine ⟨hh.div hw (by rw [w0]; norm_num),?_⟩
  filter_upwards [positive] with x hx
  refine ⟨hx,fun η=>?_⟩
  change applyRow k A (g+η • polynomialParticular k) x=_
  rw [applyRow_input_add k A hg (fun y=>(polynomialParticular_analytic k y).const_smul),
    applyRow_input_smul k A (fun y=>polynomialParticular_analytic k y) η]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ne_of_gt hx]

/-- Dividing by the positive particular-output unit preserves the exact
finite order of an output zero. This is the input to parity smoothing. -/
theorem polynomialParticular_output_factor {k l : ℕ} {A : Row}
    (monic : A 0 0=1) (regular : RegularAt A 0)
    {g : ℝ→ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    (low : ∀ j<l, iteratedDeriv j (applyRow k A g) 0=0)
    (top : iteratedDeriv l (applyRow k A g) 0≠0) :
    ∃ U : ℝ→ℝ, AnalyticAt ℝ U 0 ∧ U 0≠0 ∧
      (fun x=>applyRow k A g x/applyRow k A (polynomialParticular k) x) =ᶠ[𝓝 0]
        fun x=>x^l*U x := by
  have hh : AnalyticAt ℝ (applyRow k A g) 0 := by
    unfold applyRow
    apply Finset.analyticAt_sum
    intro j hj
    exact (regular j).mul (by rw [iteratedDeriv_eq_iterate]; exact (hg 0).iterated_deriv _)
  obtain ⟨U,hU,u0,factor⟩ := analytic_power_factor hh l low
  obtain ⟨hw,w0,_⟩ := polynomialParticular_image_unit monic regular
  refine ⟨fun x=>U x/applyRow k A (polynomialParticular k) x,
    hU.div hw (by rw [w0]; norm_num),?_,?_⟩
  · change U 0/applyRow k A (polynomialParticular k) 0≠0
    rw [w0,div_one,u0]
    exact div_ne_zero top (by exact_mod_cast Nat.factorial_ne_zero l)
  · filter_upwards [factor] with x hx
    rw [hx,mul_div_assoc]

/-- Multiplication by a differentiable nonzero unit preserves a simple
zero, including its actual first derivative. -/
theorem unit_preserves_simple_zero {F w q : ℝ→ℝ} {x η : ℝ}
    (hw : DifferentiableAt ℝ w x) (hq : DifferentiableAt ℝ q x)
    (wn : w x≠0) (zero : q x+η=0) (simple : deriv q x≠0)
    (same : F =ᶠ[𝓝 x] fun y=>w y*(q y+η)) : F x=0 ∧ deriv F x≠0 := by
  refine ⟨by rw [same.eq_of_nhds,zero,mul_zero],?_⟩
  rw [same.deriv_eq,((hw.hasDerivAt).mul (hq.hasDerivAt.add_const η)).deriv,zero,mul_zero,zero_add]
  exact mul_ne_zero wn simple

end MixedLoewner.AngularSubresultant
