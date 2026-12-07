import MixedLoewner.OneOrderFractionalGrowth
import MixedLoewner.RotatedKernelSlope
import MixedLoewner.PhysicalKernelRootBound
import MixedLoewner.AngularInputMultiplicity

/-! # The kernel root bound in every projective chart

Coordinate rotation preserves admissibility and the actual mixed equation.
The integral root bound therefore applies to every rotated slope polynomial,
including those whose affine degree drops at the missing projective ray.
-/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic KernelMoment

theorem angular_common_slope_root_bound (b : ℂ) (bs : List ℂ)
    (hb : ∀a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (hP : angularInput P ∈ commonKernel bs.length
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m))
    (hn : angularInput P≠0) (c : ℝ) :
    (inputSlope P (angle c)).roots.card ≤ bs.length-m-1 := by
  let u := angle c
  let br := b*u^2
  let bs' := rotateFactors u bs
  have e : br::bs'=rotateFactors u (b::bs) := rfl
  have elen : bs'.length=bs.length := by simp [bs',rotateFactors]
  have hr : ∀a∈br::bs', ‖a‖<1 := by
    rw [e]
    exact rotateFactors_admissible u (angle_norm c) (b::bs) hb
  let F : Polynomial.degreeLT ℝ (m+(br::bs').length+1) :=
    ⟨inputSlope P u,Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (by
        have hd := MixedLoewner.Analytic.natDegree_inputSlope_le P u
        simp only [List.length_cons,elen] at *
        exact_mod_cast Nat.lt_succ_of_le hd))⟩
  have hF : homogeneousCoefficientMap (br::bs') m F=0 := by
    rw [homogeneousCoefficientMap_eq_zero_iff]
    change LA (br::bs').length (m+1) (slopeSymbol (br::bs'))
      ((inputSlope P u).map ofRealHom)=0
    have hh := inputSlope_kernel_of_mixed_circle_zero (b::bs) hb m P
      (mixed_circle_zero_of_angular_common b bs hb m P hP) c
    rw [←e] at hh
    simpa only [List.length_cons,elen] using hh
  have hnF : F.val≠0 := inputSlope_ne_zero_of_angular P hn c
  have bound := homogeneous_kernel_card_roots_le br bs' hr m (by rwa [elen]) F hF hnF
  simpa only [elen] using bound

end MixedLoewner.SlopeOperator
