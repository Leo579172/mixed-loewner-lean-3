import MixedLoewner.PositivePowers
import MixedLoewner.AnalyticOrderTwo

/-! The order-two index bound in the conjugate Wirtinger convention. -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

/-- One positive-convention factor, with the conjugate Wirtinger derivative
as the coefficient-one summand. -/
def positiveFactor (β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := dbar f z + β * dz f z

/-- Compose positive-convention factors in the same order as `mixed`. -/
def positiveMixed : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | b :: bs, f => positiveFactor b (positiveMixed bs f)

theorem dz_conj (f : ℂ → ℂ) :
    dz (fun z => conj (f z)) = fun z => conj (dbar f z) := by
  have h : dbar f = fun z => conj (dz (fun w => conj (f w)) z) := by
    simpa using dbar_conj (fun w => conj (f w))
  funext z
  simpa using (congrArg (fun g : ℂ → ℂ => conj (g z)) h).symm

theorem positiveFactor_conj (β : ℂ) (f : ℂ → ℂ) :
    positiveFactor β (fun z => conj (f z)) = fun z => conj (factor (conj β) f z) := by
  funext z
  simp [positiveFactor, factor, dbar_conj, dz_conj]

theorem positiveMixed_conj (bs : List ℂ) (f : ℂ → ℂ) :
    positiveMixed bs (fun z => conj (f z)) =
      fun z => conj (mixed (bs.map (conj : ℂ → ℂ)) f z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [positiveMixed, ih, positiveFactor_conj]; rfl

theorem positiveMixed_of_real (bs : List ℂ) (U : ℂ → ℝ) :
    positiveMixed bs (asComplex U) =
      fun z => conj (mixed (bs.map (conj : ℂ → ℂ)) (asComplex U) z) := by
  simpa [asComplex] using positiveMixed_conj bs (asComplex U)

/-- The positive-convention mixed field of any admissible pair has local
index at most two at an isolated zero. -/
theorem positive_mixed_index_bound_order_two (U : ℂ → ℝ) (b c : ℂ)
    (hU : AnalyticAt ℝ U 0) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hi : IsolatedZero (positiveMixed [b,c] (asComplex U))) :
    ∃ k : ℤ, HasLocalIndex (positiveMixed [b,c] (asComplex U)) k ∧ k ≤ 2 := by
  rw [positiveMixed_of_real] at hi ⊢
  obtain ⟨k, hk, bound⟩ := Characteristic.mixed_index_bound_order_two U (conj b) (conj c)
    hU (by simpa using hb) (by simpa using hc) (isolated_conj hi)
  exact ⟨-k, localIndex_conj hk, by omega⟩

/-- For any real-analytic germ, the pure second conjugate Wirtinger
derivative has index at most two at an isolated zero. -/
theorem pure_index_bound_order_two (U : ℂ → ℝ) (hU : AnalyticAt ℝ U 0)
    (hi : IsolatedZero (positivePowers 2 (asComplex U))) :
    ∃ k : ℤ, HasLocalIndex (positivePowers 2 (asComplex U)) k ∧ k ≤ 2 := by
  rw [pure_eq_conj] at hi ⊢
  obtain ⟨k, hk, bound⟩ := Characteristic.mixed_index_bound_order_two U 0 0 hU
    (by simp) (by simp) (isolated_conj hi)
  exact ⟨-k, localIndex_conj hk, by omega⟩

end MixedLoewner.Analytic
