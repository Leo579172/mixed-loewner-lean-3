import MixedLoewner.MainDefinitions

/-! # Iterated ∂z̄ (proof-side)

Moved out of the public definition layer: no main statement uses it. The
name and namespace are unchanged.
-/

noncomputable section
namespace MixedLoewner.Analytic

/-- The d-fold iterate of ∂z̄, with the identity at order zero. -/
def positivePowers : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n+1, f => dbar (positivePowers n f)

end MixedLoewner.Analytic
