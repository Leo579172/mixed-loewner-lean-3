import MixedLoewner.PhysicalRotatedKernelRoots
import MixedLoewner.AngularChebyshevTransfer

/-! # Proposition 13.5 for the actual terminal operator

The integral Pólya–Schoenberg bound applies in every rotated slope chart.
A common chart for an arbitrary finite projective sample converts that bound
to the precise zero-jet multiplicity condition used in relative Rolle.
-/
noncomputable section
open Polynomial Complex
open scoped BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

/-- The actual terminal kernel is a projective Chebyshev space, including
multiplicity and either parity of the homogeneous degree. -/
theorem angular_terminal_kernel_chebyshev (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (Q : Row) (hQ0 : Q 0=1) (hQ : ∀t,RegularAt Q t)
    (bQ : Bounded Q (bs.length-m))
    (hK : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)=
      analyticKernel (bs.length-m) Q) :
    ChebyshevJetBound (analyticKernel (bs.length-m) Q) (bs.length-m) Real.pi := by
  intro f hf a S μ hS hz
  obtain ⟨F,hF,he⟩ := angular_terminal_kernel_polynomial b bs hb m hm Q hQ0 hQ bQ hK f.val f.property
  let P := homogeneousPolynomialForm (m+(b::bs).length) F
  have hn : angularInput P≠0 := by
    intro hzero
    apply hf
    apply Subtype.ext
    exact he.symm.trans hzero
  have hP : angularInput P ∈ commonKernel bs.length
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) :=
    polynomial_kernel_mem_angular_common b bs hb m F hF
  have bound := angular_zeroJet_sum_le_of_slope_root_bound P hn (bs.length-m-1)
    (angular_common_slope_root_bound b bs hb m hm P hP hn) a S μ hS
    (by simpa only [show angularInput P=f.val from he] using hz)
  exact bound

end MixedLoewner.SlopeOperator
