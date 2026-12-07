import MixedLoewner.PhysicalIntegralKernelMap
import MixedLoewner.AngularTerminalKernel

/-! # The integral representation exhausts the terminal kernel

The injected density space and the actual monic terminal kernel have the
same dimension. This completes Proposition 13.4 without assuming a kernel
representation or an existence theorem for differential equations.
-/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.SlopeOperator
open AngularSubresultant

theorem homogeneous_kernel_finrank_eq (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length) :
    Module.finrank ℝ (LinearMap.ker (homogeneousCoefficientMap (b::bs) m)) =
      (b::bs).length-(m+1) := by
  obtain ⟨P,Q,_,hQ0,_,hQ,_,bQ,hK,_⟩ := physical_angular_terminal_common_factor b bs hb m hm
  have hinj := kernelJet_injective (congrFun hQ0 0) (hQ 0) bQ
  letI : FiniteDimensional ℝ (analyticKernel (bs.length-m) Q) :=
    FiniteDimensional.of_injective (kernelJet (bs.length-m) Q 0) hinj
  let K := commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)
  have eK : K=analyticKernel (bs.length-m) Q := hK
  letI : FiniteDimensional ℝ K := eK.symm ▸ inferInstance
  have leK := LinearMap.finrank_le_finrank_of_injective
    (angularPolynomialKernelEmbedding_injective b bs hb m)
  have upper : Module.finrank ℝ K ≤ bs.length-m := by
    rw [eK]
    exact analyticKernel_finrank_le (congrFun hQ0 0) (hQ 0) bQ
  apply le_antisymm
  · simpa only [List.length_cons,Nat.add_sub_add_right] using leK.trans upper
  · exact homogeneous_kernel_finrank_lower (b::bs) m

end MixedLoewner.SlopeOperator

namespace MixedLoewner.KernelMoment
open SlopeOperator AngularSubresultant

theorem physicalIntegralKernelMap_surjective (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length) :
    Function.Surjective (physicalIntegralKernelMap (b::bs) hb m (by simp; omega)) := by
  letI : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (m+(b::bs).length+1)) :=
    FiniteDimensional.of_injective (Polynomial.degreeLTEquiv ℝ _).toLinearMap
      (Polynomial.degreeLTEquiv ℝ _).injective
  letI : FiniteDimensional ℝ (Polynomial.degreeLT ℝ ((b::bs).length-(m+1))) :=
    FiniteDimensional.of_injective (Polynomial.degreeLTEquiv ℝ _).toLinearMap
      (Polynomial.degreeLTEquiv ℝ _).injective
  let E := physicalIntegralKernelMap (b::bs) hb m (by simp; omega)
  have hinj : Function.Injective E := physicalIntegralKernelMap_injective (b::bs) hb m _
  apply LinearMap.range_eq_top.mp
  change LinearMap.range E = ⊤
  apply Submodule.eq_top_of_finrank_eq (K:=ℝ) (V:=LinearMap.ker (homogeneousCoefficientMap (b::bs) m))
  rw [LinearMap.finrank_range_of_inj hinj,(Polynomial.degreeLTEquiv ℝ _).finrank_eq]
  simpa using (homogeneous_kernel_finrank_eq b bs hb m hm).symm

/-- Every algebraic mixed kernel polynomial has the integral representation
with a real density of degree at most s-1. -/
theorem homogeneous_kernel_integral_representation (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (F : Polynomial.degreeLT ℝ (m+(b::bs).length+1))
    (hF : homogeneousCoefficientMap (b::bs) m F=0) :
    ∃ q : Polynomial.degreeLT ℝ ((b::bs).length-(m+1)),
      transform (stableWeight (slopeSymbol (b::bs))) q.val (m+(b::bs).length)=F.val := by
  obtain ⟨q,hq⟩ := physicalIntegralKernelMap_surjective b bs hb m hm ⟨F,hF⟩
  exact ⟨q,congrArg (fun x=>x.val.val) hq⟩

/-- The actual globally analytic terminal kernel has precisely these
homogeneous integral representatives. -/
theorem angular_terminal_integral_representation (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (Q : Row) (hQ0 : Q 0=1) (hQ : ∀t,RegularAt Q t) (bQ : Bounded Q (bs.length-m))
    (hK : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)=
      analyticKernel (bs.length-m) Q)
    (f : ℝ→ℝ) (hf : f∈analyticKernel (bs.length-m) Q) :
    ∃ q : Polynomial.degreeLT ℝ ((b::bs).length-(m+1)),
      angularInput (homogeneousPolynomialForm (m+(b::bs).length)
        (physicalIntegralPolynomial (b::bs) m q))=f := by
  obtain ⟨F,hF,he⟩ := angular_terminal_kernel_polynomial b bs hb m hm Q hQ0 hQ bQ hK f hf
  obtain ⟨q,hq⟩ := homogeneous_kernel_integral_representation b bs hb m hm F hF
  refine ⟨q,?_⟩
  have eq : physicalIntegralPolynomial (b::bs) m q=F := Subtype.ext hq
  rw [eq]
  exact he

end MixedLoewner.KernelMoment
