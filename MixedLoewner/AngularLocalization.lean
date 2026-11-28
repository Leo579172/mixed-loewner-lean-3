import MixedLoewner.PacketCount

/-! # Localization of the angular index at individual boundary roots

Each correction counts actual roots of the rescaled Taylor numerator in the
intersection of the open unit disk with a small disk around one boundary
root of the first angular polynomial. The formula holds for every sufficiently
small physical radius, then for every sufficiently large Taylor truncation.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def initialAngular (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) : Polynomial ℂ :=
  angularInitial e (fun j => diagonalCoefficients (p j))

def taylorAngular (p : FormalMultilinearSeries ℝ ℂ ℂ) (e N : ℕ) (ρ : ℝ) : Polynomial ℂ :=
  angularPolynomial e N (fun j => diagonalCoefficients (p j)) ρ

theorem initialAngular_ne_zero {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ}
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) : initialAngular p e ≠ 0 := by
  obtain ⟨z,hz⟩ := first
  have hf : ∃ z, realCoordinateForm e (diagonalCoefficients (p e)) z ≠ 0 :=
    ⟨z, by simpa only [←diagonal_eq_realCoordinateForm] using hz⟩
  obtain ⟨r,hr,_,hn⟩ := angularInitial_gap (cs := fun j => diagonalCoefficients (p j)) hf
  intro h
  exact hn r (by simp [abs_of_pos hr]) (by change (initialAngular p e).eval (r:ℂ) = 0; simp [h])

/-- All roots of a Taylor numerator in the comparison annulus belong to
one of the selected disks. This holds simultaneously for all degrees N≥e. -/
theorem taylor_annulus_root_cover (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    {e : ℕ} (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ N, e ≤ N → ∀ z ∈ (taylorAngular p e N ρ).roots,
      W.inner ≤ ‖z‖ → ‖z‖ < 1 → ∃ u ∈ boundaryRoots (initialAngular p e), dist z u < W.rad := by
  have h := angularTaylor_relative_on_compact p hp e W.inner_pos zero_le_one W.outside_compact
    (fun _ hw => hw.1) (fun _ hw => hw.2.1) (fun _ hw => W.outside_nonzero hQ hw)
  filter_upwards [h] with ρ hρ
  intro N hN z hz hlo hhi
  by_contra! hout
  have hzo : z ∈ W.outside := ⟨hlo,hhi.le,hout⟩
  have hnear := hρ N hN z hzo
  have hroot : (taylorAngular p e N ρ).eval z = 0 :=
    Polynomial.isRoot_of_mem_roots hz
  change ‖(taylorAngular p e N ρ).eval z - _‖ < _ at hnear
  simp [hroot] at hnear

/-- At every sufficiently small positive radius,
and for all sufficiently high truncations, the two comparison counts are exact. -/
theorem taylor_comparison_counts {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
      ((enclosed (taylorAngular p e N ρ) 1 : ℤ) = N+k) ∧
      (enclosed (taylorAngular p e N ρ) W.inner : ℤ) =
        (N:ℤ)-e+(enclosed (initialAngular p e) 1 : ℤ) := by
  let cs := fun j => diagonalCoefficients (p j)
  let Q := initialAngular p e
  let s := W.inner
  have hs : 0 < s := W.inner_pos
  have hfree : ∀ w : ℂ, ‖w‖ = s → Q.eval w ≠ 0 := fun _ hw => W.eval_inner_ne hQ hw
  have sph (w : ℂ) (hw : w ∈ sphere (0:ℂ) s) : ‖w‖ = s := by simpa using hw
  have hrel := angularTaylor_relative_on_compact p hp.radius_pos e hs hs.le (isCompact_sphere (0:ℂ) s)
    (fun w hw => (sph w hw).ge) (fun w hw => (sph w hw).le) (fun w hw => hfree w (sph w hw))
  obtain ⟨R,hR,houter⟩ := taylor_outer_circle_close hp lower hi
  obtain ⟨S,hS,hwind⟩ := taylor_outer_circle_winding hp lower hi
  obtain ⟨T,hT,hkT⟩ := hk
  have hu : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hrel.filter_mono nhdsWithin_le_nhds,hu,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hS).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds] with ρ hρ hpos hrR hrS hrT
  filter_upwards [houter ρ hpos hrR,hwind ρ hpos hrS,eventually_ge_atTop e] with N hclose hw hN
  rw [←W.enclosed_eq]
  apply angular_counts_at_radius hN cs hpos hs hfree _ _ ((hw k).mp (hkT ρ hpos hrT))
  · intro w hw
    exact hρ N hN w (by simpa using hw)
  · intro z hz heq
    have hh := hclose z hz
    change ‖finiteCoordinateForm e N cs z - f z‖ < ‖f z‖ at hh
    simp [heq] at hh

/-- The correction identity (I1), resolved by the individual boundary points of the
initial angular polynomial. Each correction counts the inward roots of a Taylor
numerator in a disjoint Euclidean disk with the specified center and radius. -/
theorem analytic_packet_localization {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := initialAngular p e
    ∃ W : AngularPacketWindow Q, W.rad < ε ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
        k = (enclosed Q 1 : ℤ) - e +
          (∑ u ∈ boundaryRoots Q, inwardRoots (taylorAngular p e N ρ) u W.rad : ℕ) := by
  let Q := initialAngular p e
  have hQ := initialAngular_ne_zero first
  obtain ⟨W,hW⟩ := exists_packetWindow Q hε
  refine ⟨W,hW,?_⟩
  have hcov := taylor_annulus_root_cover p hp.radius_pos hQ W
  filter_upwards [(taylor_comparison_counts hp lower hi hk hQ W),hcov.filter_mono nhdsWithin_le_nhds]
    with ρ hcounts hc
  filter_upwards [hcounts,eventually_ge_atTop e] with N hN he
  have hh := enclosed_packet_partition W (taylorAngular p e N ρ) (hc N he)
  obtain ⟨h1,h2⟩ := hN
  change k = (enclosed Q 1 : ℤ) - e + _
  change (enclosed (taylorAngular p e N ρ) W.inner : ℤ) = (N:ℤ)-e+(enclosed Q 1 : ℤ) at h2
  dsimp [Q] at hh h1 h2 ⊢
  omega

end MixedLoewner.Analytic
