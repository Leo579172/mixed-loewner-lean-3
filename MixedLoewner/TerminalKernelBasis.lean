import MixedLoewner.TerminalMonodromy
import MixedLoewner.WronskianRowUniqueness

/-! # Concrete terminal-kernel data for relative Rolle

The basis is the inverse initial-jet map of the actual terminal equation.
Its Wronskian operator is exactly the terminal row, and the homogeneous
input has the same projective monodromy as every kernel solution.
-/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

theorem physical_terminal_kernel_dimension (b : ℂ) (bs : List ℂ)
    (hb : ∀a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi)) :
    Module.finrank ℝ (analyticKernel (bs.length-m) D.terminal)=bs.length-m := by
  apply le_antisymm
  · exact analyticKernel_finrank_le (congrFun D.terminalHead 0) (D.terminalRegular 0) D.terminalBound
  · have common : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)=
        analyticKernel (bs.length-m) D.terminal := by
      simpa only [Nat.sub_add_cancel hm.le] using D.commonKernel_eq
    rw [←common]
    simpa only [List.length_cons,Nat.add_sub_add_right] using physical_angular_common_kernel_dimension b bs hb m

def physicalTerminalKernelBasis (b : ℂ) (bs : List ℂ)
    (hb : ∀a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi)) :
    Basis (Fin (bs.length-m)) ℝ (analyticKernel (bs.length-m) D.terminal) :=
  (Pi.basisFun ℝ (Fin (bs.length-m))).map
    (LinearEquiv.ofBijective (kernelJet (bs.length-m) D.terminal 0)
      ⟨kernelJet_injective (congrFun D.terminalHead 0) (D.terminalRegular 0) D.terminalBound,
       kernelJet_surjective_of_finrank (congrFun D.terminalHead 0) (D.terminalRegular 0)
         D.terminalBound (physical_terminal_kernel_dimension b bs hb m hm D).ge⟩).symm

theorem physical_terminal_input_monodromy (b : ℂ) (bs : List ℂ)
    (m : ℕ) (hm : m<bs.length)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ) (t : ℝ) :
    angularInput P (t+Real.pi)=(-1:ℝ)^(bs.length-m-1)*angularInput P t := by
  rw [angularInput_projective_monodromy]
  have ex : m+(b::bs).length=(bs.length-m-1)+2*(m+1) := by simp only [List.length_cons]; omega
  have sign : (-1:ℝ)^(m+(b::bs).length)=(-1:ℝ)^(bs.length-m-1) := by
    rw [ex,pow_add,pow_mul]
    norm_num
  rw [sign]

/-- The Wronskian construction from any actual terminal basis reproduces
exactly the physical terminal coefficient row. -/
theorem physical_terminal_eq_wronskian (b : ℂ) (bs : List ℂ)
    (m : ℕ)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi))
    (B : Basis (Fin (bs.length-m)) ℝ (analyticKernel (bs.length-m) D.terminal)) :
    D.terminal=wronskianRow (fun j=>(B j).val) := by
  funext j t
  apply row_eq_wronskianRow_at (fun j=>(B j).val) D.terminal t
    (kernel_basis_wronskian_ne_zero (congrFun D.terminalHead t)
      (D.terminalRegular t) D.terminalBound B)
    (congrFun D.terminalHead t) D.terminalBound
    (fun j=>congrFun (B j).property.2 t)

end MixedLoewner.SlopeOperator
