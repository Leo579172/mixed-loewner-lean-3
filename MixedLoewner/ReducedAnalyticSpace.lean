import MixedLoewner.ChebyshevDivision

/-! The actual analytic quotient space used in the kernel reduction. -/

noncomputable section
open Set

namespace MixedLoewner.Analytic

theorem simpleZeroQuotient_add (f g ρ : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    simpleZeroQuotient (f+g) ρ t = simpleZeroQuotient f ρ t + simpleZeroQuotient g ρ t := by
  simp only [simpleZeroQuotient]
  split_ifs
  · change deriv (fun x => f x + g x) t / deriv ρ t = _
    rw [deriv_add hf hg, add_div]
  · exact add_div _ _ _

theorem simpleZeroQuotient_smul (f ρ : ℝ → ℝ) (c t : ℝ)
    (hf : DifferentiableAt ℝ f t) :
    simpleZeroQuotient (c • f) ρ t = c * simpleZeroQuotient f ρ t := by
  simp only [simpleZeroQuotient]
  split_ifs
  · have he := (hf.hasDerivAt.const_mul c).deriv
    change deriv (fun x => c * f x) t / deriv ρ t = c * (deriv f t / deriv ρ t)
    rw [he]
    ring
  · change c * f t / ρ t = c * (f t / ρ t)
    ring

def simpleQuotientLinear (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ) :
    E →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := simpleZeroQuotient f.val ρ
  map_add' := by
    intro f g
    funext t
    exact simpleZeroQuotient_add f.val g.val ρ t
      (hE f t).differentiableAt (hE g t).differentiableAt
  map_smul' := by
    intro c f
    funext t
    exact simpleZeroQuotient_smul f.val ρ c t (hE f t).differentiableAt

theorem simpleQuotientLinear_injective (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ)
    (hz : ∀ f : E, ∀ t, ρ t = 0 → f.val t = 0) :
    Function.Injective (simpleQuotientLinear E hE ρ) := by
  intro f g he
  change simpleZeroQuotient f.val ρ = simpleZeroQuotient g.val ρ at he
  apply Subtype.ext
  funext t
  calc
    f.val t = ρ t * simpleZeroQuotient f.val ρ t :=
      (simpleZeroQuotient_mul f.val ρ (hz f) t).symm
    _ = ρ t * simpleZeroQuotient g.val ρ t := by rw [congrFun he t]
    _ = g.val t := simpleZeroQuotient_mul g.val ρ (hz g) t

/-- This is a range of an explicitly defined linear map, not a postulated
space of solutions of the reduced differential equation. -/
def reducedAnalyticSpace (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ) :
    Submodule ℝ (ℝ → ℝ) := LinearMap.range (simpleQuotientLinear E hE ρ)

theorem reducedAnalyticSpace_analytic (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ)
    (hρ : ∀ t, AnalyticAt ℝ ρ t)
    (hz : ∀ f : E, ∀ t, ρ t = 0 → f.val t = 0)
    (hsimple : ∀ t, ρ t = 0 → deriv ρ t ≠ 0) :
    ∀ f : reducedAnalyticSpace E hE ρ, ∀ t, AnalyticAt ℝ f.val t := by
  intro f t
  obtain ⟨g, hg⟩ := f.property
  rw [← hg]
  exact simpleZeroQuotient_analyticAt g.val ρ (hE g t) (hρ t) (hz g t) (hsimple t)

def reducedSpaceLift (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ)
    (hz : ∀ f : E, ∀ t, ρ t = 0 → f.val t = 0) :
    reducedAnalyticSpace E hE ρ ≃ₗ[ℝ] E :=
  (LinearEquiv.ofInjective (simpleQuotientLinear E hE ρ)
    (simpleQuotientLinear_injective E hE ρ hz)).symm

theorem reducedSpaceLift_factor (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (ρ : ℝ → ℝ)
    (hz : ∀ f : E, ∀ t, ρ t = 0 → f.val t = 0)
    (g : reducedAnalyticSpace E hE ρ) (t : ℝ) :
    (reducedSpaceLift E hE ρ hz g).val t = ρ t * g.val t := by
  let f := reducedSpaceLift E hE ρ hz g
  have he : simpleZeroQuotient f.val ρ = g.val :=
    LinearEquiv.ofInjective_symm_apply (simpleQuotientLinear E hE ρ) g
  rw [← he]
  exact (simpleZeroQuotient_mul f.val ρ (hz f) t).symm

end MixedLoewner.Analytic
