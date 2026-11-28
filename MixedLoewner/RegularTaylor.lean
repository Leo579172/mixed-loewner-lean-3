import MixedLoewner.HomogeneousFactorization

/-! # The local index for a regular first Taylor term

Directional nonvanishing of the first homogeneous Taylor term suffices.
Both the change of coordinates and the error estimate are derived from the
real analytic power series, so no factorization or asymptotic comparison is
required as an assumption.
-/
noncomputable section
namespace MixedLoewner.Analytic

theorem index_of_regular_first_taylor {g : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt g p 0) {e : ℕ}
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → p e (fun _ => z) ≠ 0) :
    let k := 2 * (insideRoots (coordinatePolynomial e (diagonalCoefficients (p e))) : ℤ) - e
    HasLocalIndex g k ∧ -(e : ℤ) ≤ k ∧ k ≤ (e : ℤ) := by
  apply index_of_realCoordinate_leading _ hp.analyticAt.eventually_continuousAt
    (realCoordinateForm_remainder hp hlower)
  intro z hz
  rw [← diagonal_eq_realCoordinateForm]
  exact hr z hz

theorem mixed_bound_of_regular_first_taylor {u : ℂ → ℝ} {bs : List ℂ}
    {p : FormalMultilinearSeries ℝ ℂ ℂ} (hp : HasFPowerSeriesAt (mixed bs (asComplex u)) p 0)
    {e : ℕ} (he : e ≤ bs.length)
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → p e (fun _ => z) ≠ 0) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k := by
  obtain ⟨hi,hl,_⟩ := index_of_regular_first_taylor hp hlower hr
  exact ⟨_,hi,(neg_le_neg (Nat.cast_le.mpr he)).trans hl⟩

end MixedLoewner.Analytic
