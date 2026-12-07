import MixedLoewner.PhysicalIntegralKernelRange
import MixedLoewner.KernelSchoenbergInduction

/-! # The multiplicity bound for actual homogeneous kernel polynomials

The positive integral representation and the Pólya–Schoenberg theorem give
Proposition 13.5's affine bound. No root-count hypothesis is assumed.
-/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.KernelMoment
open SlopeOperator

/-- Every nonzero physical kernel polynomial has at most s-1 finite real
roots, with multiplicity, where s=2d-1-n. -/
theorem homogeneous_kernel_card_roots_le (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (F : Polynomial.degreeLT ℝ (m+(b::bs).length+1))
    (hF : homogeneousCoefficientMap (b::bs) m F=0) (hne : F.val≠0) :
    F.val.roots.card ≤ bs.length-m-1 := by
  obtain ⟨q,hq⟩ := homogeneous_kernel_integral_representation b bs hb m hm F hF
  have hm' : m+1<(b::bs).length := by simp; omega
  have hdegree := density_degree_bound (b::bs) m hm' q
  have hqne : q.val≠0 := by
    intro hz
    have he : transform (stableWeight (slopeSymbol (b::bs))) q.val (m+(b::bs).length)=0 := by
      rw [hz]
      simp [transform,moment]
    exact hne (hq.symm.trans he)
  have hreal (t : ℝ) : (slopeSymbol (b::bs)).eval (t:ℂ)≠0 :=
    slopeSymbol_ne_upper (b::bs) hb (t:ℂ) (by simp)
  rw [←hq]
  apply transform_card_roots_le_degreeBound
    (stableWeight (slopeSymbol (b::bs)))
    (stableWeight_continuous _ hreal) (stableWeight_pos _ hreal)
    q.val hqne (m+(b::bs).length) (bs.length-m-1)
  · simp; omega
  · exact physical_density_moments (b::bs) hb m hm' q
  · rwa [hq]
  · simp only [List.length_cons] at hdegree
    omega
  · simp only [List.length_cons]
    omega

end MixedLoewner.KernelMoment
