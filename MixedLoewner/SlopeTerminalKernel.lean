import MixedLoewner.HomogeneousKernelDimension
import MixedLoewner.TerminalCommonFactor

/-! # The actual polynomial kernel supplies the terminal common factor

The rank-nullity space from Lemma 13.1 embeds in the common analytic kernel
of the physical slope rows.  Consequently the truncated chain terminates
in a genuine common right factor, as asserted in Proposition 13.2.
-/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace MixedLoewner.SlopeOperator
open AngularSubresultant

private theorem polynomial_analytic (F : ℝ[X]) (t : ℝ) : AnalyticAt ℝ F.eval t := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simpa only [eval_add] using hF.fun_add hG
  | monomial k a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=t)).fun_mul (analyticAt_id.pow k)

/-- Every polynomial killed by the mixed operator is killed by both real rows. -/
theorem polynomial_kernel_mem_common (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ)
    (F : Polynomial.degreeLT ℝ (m+(b::bs).length+1))
    (hF : homogeneousCoefficientMap (b::bs) m F = 0) :
    F.val.eval ∈ commonKernel bs.length
      (principalRow (m+1) (physicalShifts (b::bs)))
      (complementaryRow (m+1) (physicalShifts (b::bs))) := by
  have hz := (homogeneousCoefficientMap_eq_zero_iff (b::bs) m F).mp hF
  have hpair (t : ℝ) := physical_slope_action b bs hb (m+1) (by omega) F.val t
  have rows (t : ℝ) :
      applyRow (bs.length+1) (principalRow (m+1) (physicalShifts (b::bs))) F.val.eval t = 0 ∧
      applyRow bs.length (complementaryRow (m+1) (physicalShifts (b::bs))) F.val.eval t = 0 := by
    have h := (hpair t).2
    simp only [hz, eval_zero, zero_div] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      one_mul, sub_self, add_zero, zero_add] at hre
    simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, one_mul, zero_add, add_zero] at him
    exact ⟨hre.symm, (mul_eq_zero.mp him.symm).resolve_left (hpair t).1.ne'⟩
  exact ⟨⟨polynomial_analytic F.val, funext (fun t => (rows t).1)⟩,
    ⟨polynomial_analytic F.val, funext (fun t => (rows t).2)⟩⟩

/-- Evaluation embeds the finite homogeneous polynomial kernel into the actual
common analytic kernel of the physical slope operators. -/
def polynomialKernelEmbedding (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    LinearMap.ker (homogeneousCoefficientMap (b::bs) m) →ₗ[ℝ]
      commonKernel bs.length
        (principalRow (m+1) (physicalShifts (b::bs)))
        (complementaryRow (m+1) (physicalShifts (b::bs))) where
  toFun F := ⟨F.val.val.eval, polynomial_kernel_mem_common b bs hb m F.val F.property⟩
  map_add' := by intro F G; apply Subtype.ext; funext t; simp
  map_smul' := by intro c F; apply Subtype.ext; funext t; simp

theorem polynomialKernelEmbedding_injective (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    Function.Injective (polynomialKernelEmbedding b bs hb m) := by
  intro F G he
  apply Subtype.ext
  apply Subtype.ext
  apply Polynomial.funext
  intro t
  exact congrFun (congrArg Subtype.val he) t

/-- Lemma 13.1 for the actual physical slope rows, in every degree. -/
theorem physical_slope_common_kernel_dimension (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) :
    (b::bs).length-(m+1) ≤ Module.finrank ℝ
      (commonKernel bs.length
        (principalRow (m+1) (physicalShifts (b::bs)))
        (complementaryRow (m+1) (physicalShifts (b::bs)))) := by
  let α := physicalShifts (b::bs)
  have hα (i : Fin (bs.length+1)) : 0 < (α i).im :=
    shift_pos (hb _ (List.get_mem _ _))
  have data := stable_prefix_chain_rows (m+1) (by omega) α hα 0
  let q := complementaryRow (m+1) α
  have hinj := kernelJet_injective (congrFun data.headQ 0) data.regularQ data.boundQ
  letI : FiniteDimensional ℝ (analyticKernel bs.length q) :=
    FiniteDimensional.of_injective (kernelJet bs.length q 0) hinj
  let p := principalRow (m+1) α
  let incl : commonKernel bs.length p q →ₗ[ℝ] analyticKernel bs.length q :=
    Submodule.inclusion inf_le_right
  letI : FiniteDimensional ℝ (commonKernel bs.length p q) :=
    FiniteDimensional.of_injective incl (Submodule.inclusion_injective _)
  have hd := LinearMap.finrank_le_finrank_of_injective
    (polynomialKernelEmbedding_injective b bs hb m)
  exact (homogeneous_kernel_finrank_lower (b::bs) m).trans hd

/-- Proposition 13.2(i),(ii) for the genuine physical slope operators.
The output is a monic analytic terminal common factor of order 2d-1-n. -/
theorem physical_slope_terminal_common_factor (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length) :
    ∃ P Q : Row,
      P 0 = 1 ∧ Q 0 = 1 ∧ (∀ t, RegularAt P t) ∧ (∀ t, RegularAt Q t) ∧
      Bounded P (bs.length-m+1) ∧ Bounded Q (bs.length-m) ∧
      commonKernel bs.length
        (principalRow (m+1) (physicalShifts (b::bs)))
        (complementaryRow (m+1) (physicalShifts (b::bs))) =
          analyticKernel (bs.length-m) Q ∧
      P = prolong Q + delay (scale (quotient P Q) Q) := by
  let α := physicalShifts (b::bs)
  have hα (i : Fin (bs.length+1)) : 0 < (α i).im :=
    shift_pos (hb _ (List.get_mem _ _))
  have chain := stable_truncated_positive_chain (m:=bs.length) (m+1) (by omega) (by omega) α hα
  have order : (bs.length+1)-(m+1)=(bs.length-m-1)+1 := by omega
  rw [order, Nat.add_sub_cancel] at chain
  have dim := physical_slope_common_kernel_dimension b bs hb m
  have low : bs.length-m-1+1 ≤ Module.finrank ℝ
      (commonKernel (bs.length-m-1+1+m)
        (principalRow (m+1) α) (complementaryRow (m+1) α)) := by
    rw [show bs.length-m-1+1+m=bs.length by omega]
    change bs.length-m-1+1 ≤ _
    simpa only [show (b::bs).length-(m+1)=bs.length-m-1+1 by simp only [List.length_cons]; omega] using dim
  obtain ⟨P,Q,hP,hQ,rP,rQ,bP,bQ,hK,he⟩ := prefix_terminal_common_factor chain low
  have e1 : bs.length-m-1+1 = bs.length-m := by omega
  have e2 : bs.length-m-1+2 = bs.length-m+1 := by omega
  have e3 : bs.length-m-1+1+m = bs.length := by omega
  refine ⟨P,Q,hP,hQ,rP,rQ,?_,?_,?_,he⟩
  · rwa [e2] at bP
  · rwa [e1] at bQ
  · simpa only [α, e1, e3, Nat.sub_add_cancel hm.le] using hK

end MixedLoewner.SlopeOperator
