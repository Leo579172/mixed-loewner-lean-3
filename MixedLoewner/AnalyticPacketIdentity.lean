import MixedLoewner.AngularContours
import MixedLoewner.AnalyticAnnulus

/-! # Exact correction formula with intrinsic analytic multiplicities

No Taylor truncation or polynomial approximation appears in the conclusion.
The finite sets are exactly the zeros of the actual holomorphic angular
extension G in the inward portion of the disks centered at each boundary
zero of its limiting angular form.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem analytic_packet_identity_at {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) (W : AngularPacketWindow (initialAngular p e)) :
    let Q := initialAngular p e
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ packets : ℂ → Finset ℂ,
        (∀ u ∈ boundaryRoots Q, ∀ z : ℂ, z ∈ packets u ↔
          dist z u < W.rad ∧ ‖z‖ < 1 ∧ analyticAngular p e ρ z = 0) ∧
        k = (enclosed Q 1 : ℤ) - e +
          ∑ u ∈ boundaryRoots Q, ∑ z ∈ packets u, (analyticMultiplicity (analyticAngular p e ρ) z : ℤ) := by
  classical
  let Q := initialAngular p e
  have hQ := initialAngular_ne_zero first
  filter_upwards [analyticAngular_contour_windings hp lower hi hk hQ W,
    (analyticAngular_annulus_cover p hp.radius_pos hQ W).filter_mono nhdsWithin_le_nhds] with ρ hf hc
  let G := analyticAngular p e ρ
  obtain ⟨han,hnI,hnO,wi,wo⟩ := hf
  obtain ⟨Z,hZ,hsum⟩ := analytic_annulus_winding W.inner_pos W.inner_lt
    (f := G) (fun w hw => han w hw.1 hw.2) hnI hnO wi wo
  let packets := fun u => Z.filter (fun z => dist z u < W.rad)
  refine ⟨packets,?_,?_⟩
  · intro u hu z
    simp only [packets,Finset.mem_filter,hZ]
    constructor
    · rintro ⟨⟨_,h1,h2⟩,hd⟩
      exact ⟨hd,h1,h2⟩
    · rintro ⟨hd,h1,h2⟩
      exact ⟨⟨W.disk_outside_inner hu hd.le,h1,h2⟩,hd⟩
  · have hpartition : (∑ u ∈ boundaryRoots Q, ∑ z ∈ packets u, (analyticMultiplicity G z : ℤ)) =
        ∑ z ∈ Z, (analyticMultiplicity G z : ℤ) := by
      simp only [packets,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨ha,hb,hg⟩ := (hZ z).mp hz
      obtain ⟨u,hu,hzu⟩ := hc z ha.le hb.le hg
      rw [Finset.sum_eq_single u]
      · simp [hzu]
      · intro v hv hne
        exact if_neg fun h => hne (W.disjoint_at hv hu h hzu)
      · exact fun hu' => (hu' hu).elim
    change k = (enclosed Q 1 : ℤ) - e + ∑ u ∈ boundaryRoots Q, ∑ z ∈ packets u, (analyticMultiplicity G z : ℤ)
    rw [hpartition]
    change (e:ℤ)+k-(enclosed Q 1 : ℤ) = _ at hsum
    omega

theorem analytic_packet_identity {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) {ε : ℝ} (hε : 0 < ε) :
    let Q := initialAngular p e
    ∃ W : AngularPacketWindow Q, W.rad < ε ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ packets : ℂ → Finset ℂ,
        (∀ u ∈ boundaryRoots Q, ∀ z : ℂ, z ∈ packets u ↔
          dist z u < W.rad ∧ ‖z‖ < 1 ∧ analyticAngular p e ρ z = 0) ∧
        k = (enclosed Q 1 : ℤ) - e +
          ∑ u ∈ boundaryRoots Q, ∑ z ∈ packets u, (analyticMultiplicity (analyticAngular p e ρ) z : ℤ) := by
  obtain ⟨W,hW⟩ := exists_packetWindow (initialAngular p e) hε
  exact ⟨W,hW,analytic_packet_identity_at hp lower first hi hk W⟩

end MixedLoewner.Analytic
