import MixedLoewner.AnalyticFiniteReduction
import MixedLoewner.IntrinsicMixedBound

/-! A single root-count target on finite polynomial inputs suffices for
the analytic mixed index inequality. Both implications are recorded. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.Analytic

def PolynomialPacketBound : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (bs : List ℂ), bs ≠ [] → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex (polynomialInput terms))) → ∀ p,
    HasFPowerSeriesAt (mixed bs (asComplex (polynomialInput terms))) p 0 → ∀ e : ℕ,
    (∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) → (∃ z : ℂ, p e (fun _ => z) ≠ 0) →
    bs.length + enclosed (initialAngular p e) 1 < e →
    ∀ W : AngularPacketWindow (initialAngular p e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      e ≤ bs.length + enclosed (initialAngular p e) 1 + inwardMass p e ρ W.rad

theorem mixedIndexBound_iff_polynomialPacketBound : MixedIndexBound ↔ PolynomialPacketBound := by
  constructor
  · intro h terms bs hn ha
    exact mixed_iff_exceptionalPacketBound.mp h _ bs (polynomialInput_analyticAt terms 0) hn ha
  · intro h
    apply analytic_mixed_iff_polynomial.mpr
    intro terms bs hn ha hi
    let u := polynomialInput terms
    have hu := polynomialInput_analyticAt terms 0
    obtain ⟨p,hp⟩ := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs
    obtain ⟨e,_,hf,hl⟩ := exists_first_nonzero_diagonal hp hi
    by_cases done : e ≤ bs.length + enclosed (initialAngular p e) 1
    · exact mixed_bound_of_interior_count bs hp hl hf hi done
    obtain ⟨W,_⟩ := exists_packetWindow (initialAngular p e) (by norm_num : (0:ℝ)<1)
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu bs hi
    refine ⟨k,hk,?_⟩
    simpa using (index_ge_iff_inward_mass hp hl hf hi hk W 0 bs.length).mpr
      (by simpa using h terms bs hn ha hi p hp e hl hf (lt_of_not_ge done) W)

end MixedLoewner.Analytic
