import MixedLoewner.AngularPolynomialKernel

/-! # Proposition 13.2 for the global angular operators

The actual homogeneous polynomial kernel injects into the actual global
angular common kernel.  Rank-nullity and monic initial-jet uniqueness force
the terminal remainder to vanish.  This module uses no abstract root-count
or ODE existence assumption.
-/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.SlopeOperator
open AngularSubresultant

/-- Global angular evaluation of the finite-dimensional mixed kernel. -/
def angularPolynomialKernelEmbedding (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    LinearMap.ker (homogeneousCoefficientMap (b::bs) m) →ₗ[ℝ]
      commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) where
  toFun F := ⟨angularInput (homogeneousPolynomialForm (m+(b::bs).length) F.val),
    polynomial_kernel_mem_angular_common b bs hb m F.val F.property⟩
  map_add' := by
    intro F G
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_add, map_add, angularInput, ContinuousMultilinearMap.add_apply, Pi.add_apply]
  map_smul' := by
    intro c F
    apply Subtype.ext
    funext t
    simp only [SetLike.val_smul, map_smul, angularInput, ContinuousMultilinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem angularPolynomialKernelEmbedding_injective (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    Function.Injective (angularPolynomialKernelEmbedding b bs hb m) := by
  intro F G he
  apply Subtype.ext
  exact homogeneousPolynomialForm_angular_injective _ (congrArg Subtype.val he)

/-- The dimension lower bound of Lemma 13.1 for the global angular rows. -/
theorem physical_angular_common_kernel_dimension (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    (b::bs).length-(m+1) ≤ Module.finrank ℝ
      (commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)) := by
  have data := physical_angular_prefix_rows b bs hb m 0
  let q := angularCompanion (b::bs) m
  have hinj := kernelJet_injective (congrFun data.headQ 0) data.regularQ data.boundQ
  letI : FiniteDimensional ℝ (analyticKernel bs.length q) :=
    FiniteDimensional.of_injective (kernelJet bs.length q 0) hinj
  let p := (normalizedPolarRows (b::bs) m).1
  let incl : commonKernel bs.length p q →ₗ[ℝ] analyticKernel bs.length q :=
    Submodule.inclusion inf_le_right
  letI : FiniteDimensional ℝ (commonKernel bs.length p q) :=
    FiniteDimensional.of_injective incl (Submodule.inclusion_injective _)
  have hd := LinearMap.finrank_le_finrank_of_injective
    (angularPolynomialKernelEmbedding_injective b bs hb m)
  exact (homogeneous_kernel_finrank_lower (b::bs) m).trans hd

/-- Proposition 13.2(i),(ii) for the actual global angular operators.  The
terminal factor has order 2d-1-n and divides its predecessor exactly. -/
theorem physical_angular_terminal_common_factor (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length) :
    ∃ P Q : Row,
      P 0 = 1 ∧ Q 0 = 1 ∧ (∀ t, RegularAt P t) ∧ (∀ t, RegularAt Q t) ∧
      Bounded P (bs.length-m+1) ∧ Bounded Q (bs.length-m) ∧
      commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) =
        analyticKernel (bs.length-m) Q ∧
      P = prolong Q + delay (scale (quotient P Q) Q) := by
  have chain := physical_truncated_global_angular_chain b bs hb m (by simp only [List.length_cons]; omega)
  have order : (b::bs).length-(m+1)=(bs.length-m-1)+1 := by simp only [List.length_cons]; omega
  rw [order] at chain
  have dim := physical_angular_common_kernel_dimension b bs hb m
  have low : bs.length-m-1+1 ≤ Module.finrank ℝ
      (commonKernel (bs.length-m-1+1+m)
        (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)) := by
    rw [show bs.length-m-1+1+m=bs.length by omega]
    simpa only [order] using dim
  obtain ⟨P,Q,hP,hQ,rP,rQ,bP,bQ,hK,he⟩ := prefix_terminal_common_factor chain low
  have e1 : bs.length-m-1+1 = bs.length-m := by omega
  have e2 : bs.length-m-1+2 = bs.length-m+1 := by omega
  have e3 : bs.length-m-1+1+m = bs.length := by omega
  refine ⟨P,Q,hP,hQ,rP,rQ,?_,?_,?_,he⟩
  · rwa [e2] at bP
  · rwa [e1] at bQ
  · simpa only [e1,e3,Nat.sub_add_cancel hm.le] using hK

/-- Every solution of the actual terminal equation is the angular restriction
of a homogeneous polynomial annihilated by the mixed operator. -/
theorem angular_terminal_kernel_polynomial (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length)
    (Q : Row) (hQ0 : Q 0 = 1) (hQ : ∀ t, RegularAt Q t)
    (bQ : Bounded Q (bs.length-m))
    (hK : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) =
      analyticKernel (bs.length-m) Q)
    (f : ℝ → ℝ) (hf : f ∈ analyticKernel (bs.length-m) Q) :
    ∃ F : Polynomial.degreeLT ℝ (m+(b::bs).length+1),
      homogeneousCoefficientMap (b::bs) m F = 0 ∧
      angularInput (homogeneousPolynomialForm (m+(b::bs).length) F) = f := by
  let K := commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)
  have injQ := kernelJet_injective (congrFun hQ0 0) (hQ 0) bQ
  letI : FiniteDimensional ℝ (analyticKernel (bs.length-m) Q) :=
    FiniteDimensional.of_injective (kernelJet (bs.length-m) Q 0) injQ
  have eqK : K = analyticKernel (bs.length-m) Q := hK
  letI : FiniteDimensional ℝ K := eqK.symm ▸ inferInstance
  let E := angularPolynomialKernelEmbedding b bs hb m
  have injE : Function.Injective E := angularPolynomialKernelEmbedding_injective b bs hb m
  letI : FiniteDimensional ℝ (LinearMap.ker (homogeneousCoefficientMap (b::bs) m)) :=
    FiniteDimensional.of_injective E injE
  have upper : Module.finrank ℝ K ≤ bs.length-m := by
    rw [eqK]
    exact analyticKernel_finrank_le (congrFun hQ0 0) (hQ 0) bQ
  have lower : bs.length-m ≤ Module.finrank ℝ (LinearMap.ker (homogeneousCoefficientMap (b::bs) m)) := by
    simpa only [List.length_cons, Nat.add_sub_add_right] using homogeneous_kernel_finrank_lower (b::bs) m
  have all : LinearMap.range E = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (LinearMap.range E).finrank_le (by
      rw [LinearMap.finrank_range_of_inj injE]
      exact upper.trans lower))
  have surj := LinearMap.range_eq_top.mp all
  have hfK : f ∈ K := by rw [eqK]; exact hf
  obtain ⟨F,he⟩ := surj ⟨f,hfK⟩
  exact ⟨F.val,F.property,congrArg Subtype.val he⟩

end MixedLoewner.SlopeOperator
