import MixedLoewner.ReducedAnalyticSpace
import MixedLoewner.VanishingChebyshevSubspace
import MixedLoewner.ProjectiveSine

/-!
# Constructive reduction of a projective Chebyshev kernel

The vanishing hyperplane is divided by the explicit sine factor. The new
analytic function space, its basis, common monodromy, and multiplicity
Chebyshev bound are all constructed from the original space.
-/

noncomputable section
open Set

namespace MixedLoewner.Analytic

structure ChebyshevReduction (E : Submodule ℝ (ℝ → ℝ)) (n : ℕ) (T a : ℝ) where
  space : Submodule ℝ (ℝ → ℝ)
  basis : Basis (Fin (n+1)) ℝ space
  sourceBasis : Basis (Fin (n+1)) ℝ (vanishingSubspace E a)
  complement : E
  fullBasis : Basis (Fin (n+2)) ℝ E
  complement_value : complement.val a = 1
  full_eq : (fun j => (fullBasis j).val) =
    Fin.snoc (fun j => (sourceBasis j).val) complement.val
  regular : ∀ f : space, ∀ t, AnalyticAt ℝ f.val t
  bound : ChebyshevJetBound space (n+1) T
  monodromy : ∀ f : space, ∀ t, f.val (t+T) = (-1:ℝ)^n * f.val t
  factor : ∀ j t, (sourceBasis j).val t = projectiveSine T a t * (basis j).val t

/-- The reduction data are built from actual subspaces, quotient maps, and
jets. No reduced kernel or disconjugacy property is assumed. -/
theorem exists_chebyshev_reduction (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hbound : ChebyshevJetBound E (n+2) T)
    (hmono : ∀ f : E, ∀ t, f.val (t+T) = (-1:ℝ)^(n+1) * f.val t)
    (B : Basis (Fin (n+2)) ℝ E) (a : ℝ) :
    Nonempty (ChebyshevReduction E n T a) := by
  let E₀ := vanishingSubspace E a
  let hE₀ := vanishingSubspace_analytic E hE a
  let ρ := projectiveSine T a
  have hρ : ∀ t, AnalyticAt ℝ ρ t := projectiveSine_analytic T a
  have hz : ∀ f : E₀, ∀ t, ρ t = 0 → f.val t = 0 := by
    intro f
    apply signed_periodic_zero_on_sine f.val hT.ne'
      (show ((-1:ℝ)^(n+1))^2 = 1 by rw [← pow_mul, mul_comm (n+1) 2, pow_mul]; norm_num)
      (hmono ⟨f.val, f.property.1⟩)
    exact f.property.2
  let F := reducedAnalyticSpace E₀ hE₀ ρ
  let e : F ≃ₗ[ℝ] E₀ := reducedSpaceLift E₀ hE₀ ρ hz
  have hF : ∀ f : F, ∀ t, AnalyticAt ℝ f.val t :=
    reducedAnalyticSpace_analytic E₀ hE₀ ρ hρ hz
      (projectiveSine_simple hT.ne' a)
  have hJ := analyticSpaceJet_bijective E hE (by omega : 0 < n+2) hT hbound B a
  obtain ⟨B₀, φ, Bfull, hφ, hfull⟩ := vanishing_basis_complement E hE (n+1) a B hJ
  let D : Basis (Fin (n+1)) ℝ F := B₀.map e.symm
  let inc : E₀ →ₗ[ℝ] E := Submodule.inclusion (vanishingSubspace_le E a)
  let L : F →ₗ[ℝ] E := inc.comp e.toLinearMap
  have hL : Function.Injective L :=
    (Submodule.inclusion_injective (vanishingSubspace_le E a)).comp e.injective
  have hfactor (f : F) (t : ℝ) : (L f).val t = ρ t * f.val t :=
    reducedSpaceLift_factor E₀ hE₀ ρ hz f t
  have hFb : ChebyshevJetBound F (n+1) T :=
    chebyshev_bound_divide E F hF (by omega) hbound ρ hρ
      (projectiveSine_zero_each_period hT a) L hL hfactor
  have hFm : ∀ f : F, ∀ t, f.val (t+T) = (-1:ℝ)^n * f.val t := by
    intro f t
    obtain ⟨g, hg⟩ := f.property
    rw [← hg]
    change simpleZeroQuotient g.val ρ (t+T) = (-1:ℝ)^n * simpleZeroQuotient g.val ρ t
    rw [simpleZeroQuotient_monodromy g.val ρ T ((-1:ℝ)^(n+1))
      (hmono ⟨g.val, g.property.1⟩) (projectiveSine_antiperiodic hT.ne' a)]
    rw [pow_succ]
    ring
  refine ⟨⟨F, D, B₀, φ, Bfull, hφ, hfull, hF, hFb, hFm, ?_⟩⟩
  intro j t
  have hl : e (D j) = B₀ j := by
    change e (e.symm (B₀ j)) = B₀ j
    exact e.apply_symm_apply (B₀ j)
  have hf := reducedSpaceLift_factor E₀ hE₀ ρ hz (D j) t
  change (e (D j)).val t = ρ t * (D j).val t at hf
  rw [hl] at hf
  exact hf

end MixedLoewner.Analytic
