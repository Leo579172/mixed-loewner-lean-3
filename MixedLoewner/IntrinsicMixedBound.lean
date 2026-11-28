import MixedLoewner.PacketConservation
import MixedLoewner.ExceptionalGeometry

/-! An exact remaining target for the mixed bound, expressed using only the
zeros of the original output on its complexified circles. Each packet
radius can be chosen independently of the small physical circle radius. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def inwardMass (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ δ : ℝ) : ℕ :=
  ∑ u ∈ boundaryRoots (initialAngular p e), inwardAnalyticCount (analyticAngular p e ρ) u δ

/-- An arbitrary lower bound on the index is equivalent to an actual root count.
It suffices to establish the count along arbitrarily small positive radii. -/
theorem index_ge_iff_inward_mass {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ}
    (hk : HasLocalIndex f k) (W : AngularPacketWindow (initialAngular p e)) (b d : ℕ) :
    (b : ℤ) - d ≤ k ↔ ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      e + b ≤ d + enclosed (initialAngular p e) 1 + inwardMass p e ρ W.rad := by
  have form := analytic_packet_formula_at hp lower first hi hk W
  constructor
  · intro step
    apply Eventually.frequently
    filter_upwards [form] with ρ h
    have id := h.1
    change k = (_ : ℤ) - e + (inwardMass p e ρ W.rad : ℤ) at id
    omega
  · intro often
    obtain ⟨ρ,h,good⟩ := (often.and_eventually form).exists
    have id := good.1
    change k = (_ : ℤ) - e + (inwardMass p e ρ W.rad : ℤ) at id
    omega

/-- The signed-ray proof only has to supply this deficit for those leading
polynomials with too few strictly interior roots. All counts here refer to
the analytic mixed field or its first homogeneous term. -/
def ExceptionalPacketBound : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex u)) → ∀ (p : FormalMultilinearSeries ℝ ℂ ℂ),
    HasFPowerSeriesAt (mixed bs (asComplex u)) p 0 → ∀ e : ℕ,
    (∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) → (∃ z : ℂ, p e (fun _ => z) ≠ 0) →
    bs.length + enclosed (initialAngular p e) 1 < e →
    ∀ W : AngularPacketWindow (initialAngular p e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      e ≤ bs.length + enclosed (initialAngular p e) 1 + inwardMass p e ρ W.rad

theorem mixed_iff_exceptionalPacketBound : MixedIndexBound ↔ ExceptionalPacketBound := by
  constructor
  · intro h u bs hu hn ha hi p hp e hl hf _ W
    obtain ⟨k,hk,hbound⟩ := h u bs hu hn ha hi
    simpa using (index_ge_iff_inward_mass hp hl hf hi hk W 0 bs.length).mp (by simpa using hbound)
  · intro h u bs hu hn ha hi
    obtain ⟨p,hp⟩ := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs
    obtain ⟨e,_,hf,hl⟩ := exists_first_nonzero_diagonal hp hi
    by_cases done : e ≤ bs.length + enclosed (initialAngular p e) 1
    · exact mixed_bound_of_interior_count bs hp hl hf hi done
    obtain ⟨W,_⟩ := exists_packetWindow (initialAngular p e) (by norm_num : (0:ℝ)<1)
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu bs hi
    refine ⟨k,hk,?_⟩
    simpa using (index_ge_iff_inward_mass hp hl hf hi hk W 0 bs.length).mpr
      (by simpa using h u bs hu hn ha hi p hp e hl hf (lt_of_not_ge done) W)

end MixedLoewner.Analytic
