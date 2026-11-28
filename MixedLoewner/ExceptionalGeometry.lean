import MixedLoewner.AngularIndexInterval
import MixedLoewner.OrderBounds

/-! Which germs still require the signed ray argument?
The lower endpoint of the analytic angular interval already proves the weak
mixed bound as soon as the leading interior root count is at least e-d. -/
noncomputable section
namespace MixedLoewner.Analytic

theorem mixed_bound_of_interior_count {u : ℂ → ℝ} (bs : List ℂ)
    {p : FormalMultilinearSeries ℝ ℂ ℂ} (hp : HasFPowerSeriesAt (mixed bs (asComplex u)) p 0)
    {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero (mixed bs (asComplex u)))
    (hcount : e ≤ bs.length + enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) 1) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k := by
  obtain ⟨k,hk,_⟩ := exists_unique_localIndex_of_analyticAt hp.analyticAt hi
  have hlow := (analytic_index_interval hp lower first hi hk).1
  exact ⟨k,hk,by omega⟩

/-- The integer excess over the interior-root contribution is uniquely
determined, nonnegative, and bounded by the multiplicity on the unit circle.
The later theorem analytic_packet_formula_at identifies the individual corrections. -/
theorem angular_correction {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) :
    let Q := angularInitial e (fun j => diagonalCoefficients (p j))
    ∃! a : ℕ, k = (enclosed Q 1 : ℤ) - e + a ∧
      a ≤ enclosedClosed Q 1 - enclosed Q 1 := by
  dsimp only
  let Q := angularInitial e (fun j => diagonalCoefficients (p j))
  change ∃! a : ℕ, k = (enclosed Q 1 : ℤ) - e + a ∧ a ≤ enclosedClosed Q 1 - enclosed Q 1
  obtain ⟨h1,h2⟩ := analytic_index_interval hp lower first hi hk
  change (enclosed Q 1 : ℤ) - e ≤ k at h1
  change k ≤ (enclosedClosed Q 1 : ℤ) - e at h2
  refine ⟨(k - ((enclosed Q 1 : ℤ) - e)).toNat, ⟨by omega, by omega⟩, ?_⟩
  rintro a ⟨ha,_⟩
  omega

theorem correction_target {d e roots a : ℕ} {k : ℤ}
    (h : k = (roots : ℤ) - e + a) :
    -(d : ℤ) ≤ k ↔ e ≤ d + roots + a := by omega

/-- The remaining construction for the weak bound is restricted to
degree e>d with strictly fewer than e-d interior angular roots. -/
def ExceptionalGeometry : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex u)) → ∀ (p : FormalMultilinearSeries ℝ ℂ ℂ),
    HasFPowerSeriesAt (mixed bs (asComplex u)) p 0 → ∀ e : ℕ,
    (∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) → (∃ z : ℂ, p e (fun _ => z) ≠ 0) →
    bs.length + enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) 1 < e →
    ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k → Nonempty (ChartAssembly.HighCharts bs.length k)

theorem mixed_of_exceptionalGeometry (geom : ExceptionalGeometry) : MixedIndexBound := by
  intro u bs hu hne hadm hi
  obtain ⟨p,hp⟩ := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs
  obtain ⟨e,_,hf,hl⟩ := exists_first_nonzero_diagonal hp hi
  by_cases done : e ≤ bs.length + enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) 1
  · exact mixed_bound_of_interior_count bs hp hl hf hi done
  · obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu bs hi
    obtain ⟨c⟩ := geom u bs hu hne hadm hi p hp e hl hf (lt_of_not_ge done) k hk
    exact ⟨k,hk,c.toData.ordinary⟩

end MixedLoewner.Analytic
