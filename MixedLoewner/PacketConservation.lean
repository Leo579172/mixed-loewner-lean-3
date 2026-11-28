import MixedLoewner.AnalyticPacketIdentity
import MixedLoewner.AnalyticDisk

/-! # Conservation of multiplicity in each analytic angular packet

The inward correction is intrinsic and its complementary outward correction
accounts for the entire original zero multiplicity. No zero can lie on the
unit circle for the isolated physical field.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def inwardAnalyticRoots (G : ℂ → ℂ) (u : ℂ) (δ : ℝ) : Finset ℂ :=
  (analyticDiskZeros G u δ).filter (fun z => ‖z‖ < 1)

def inwardAnalyticCount (G : ℂ → ℂ) (u : ℂ) (δ : ℝ) : ℕ :=
  ∑ z ∈ inwardAnalyticRoots G u δ, analyticMultiplicity G z

def outwardAnalyticCount (G : ℂ → ℂ) (u : ℂ) (δ : ℝ) : ℕ :=
  ∑ z ∈ (analyticDiskZeros G u δ).filter (fun z => 1 < ‖z‖), analyticMultiplicity G z

theorem analytic_packet_conservation (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    {e : ℕ} (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e)) :
    let Q := initialAngular p e
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ u ∈ boundaryRoots Q,
      let G := analyticAngular p e ρ
      analyticDiskCount G u W.rad = Q.roots.count u ∧
        ∀ z, z ∈ analyticDiskZeros G u W.rad ↔ dist z u < W.rad ∧ G z = 0 := by
  classical
  let Q := initialAngular p e
  apply (eventually_all_finset _).mpr
  intro u hu
  have hur : u ∈ Q.roots := (W.root_mem hu).1
  have hun := (W.root_mem hu).2
  have high (w : ℂ) (hw : dist w u ≤ W.rad) : ‖w‖ < 3 := by
    have ht := dist_triangle w u (0:ℂ)
    simp only [dist_zero_right,hun] at ht
    linarith [W.rad_inside,W.inner_pos]
  have sph (w : ℂ) (hw : w ∈ sphere u W.rad) : dist w u = W.rad := by simpa using hw
  have hn (w : ℂ) (hw : dist w u = W.rad) : Q.eval w ≠ 0 := by
    intro h
    have hm := (Polynomial.mem_roots hQ).mpr h
    by_cases he : w = u
    · subst w
      simp only [dist_self] at hw
      linarith [W.rad_pos]
    · have hd := W.separated w hm u hur he
      linarith [W.rad_pos]
  have hrel := analyticAngular_relative p hp e W.inner_pos (by norm_num : (0:ℝ)≤3) (isCompact_sphere u W.rad)
    (fun w hw => (W.disk_outside_inner hu (sph w hw).le).le) (fun w hw => (high w (sph w hw).le).le)
    (fun w hw => hn w (sph w hw))
  have hhol := analyticAngular_holomorphic p hp e (S := 3) (half_pos W.inner_pos)
  filter_upwards [hrel,hhol] with ρ hρ hA
  let G := analyticAngular p e ρ
  have han : AnalyticOnNhd ℂ G (closedBall u W.rad) := by
    intro w hw
    have hdist : dist w u ≤ W.rad := hw
    exact hA w ⟨(half_lt_self W.inner_pos).trans (W.disk_outside_inner hu hdist), high w hdist⟩
  have hbound (w : ℂ) (hw : ‖w-u‖=W.rad) : ‖G w-Q.eval w‖ < ‖Q.eval w‖ :=
    hρ w (by simpa [Metric.mem_sphere,dist_eq_norm] using hw)
  have hGfree (w : ℂ) (hw : ‖w-u‖=W.rad) : G w ≠ 0 := by
    intro he
    have h := hbound w hw
    simp [he] at h
  refine ⟨analytic_root_packet Q u W.rad_pos han ?_ hbound, ?_⟩
  · intro w hm hw
    by_contra hn
    have hd := W.separated w hm u hur hn
    rw [dist_eq_norm] at hd
    linarith [W.rad_pos]
  · intro z
    simpa [dist_eq_norm] using (analytic_disk_winding u W.rad_pos han hGfree).1 z

/-- Canonical per-root corrections, using inward and outward analytic zero
multiplicity in the same disk; their sum equals the limiting multiplicity. -/
theorem analytic_packet_formula_at {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (W : AngularPacketWindow (initialAngular p e)) :
    let Q := initialAngular p e
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let G := analyticAngular p e ρ
      k = (enclosed Q 1 : ℤ)-e+(∑ u ∈ boundaryRoots Q, inwardAnalyticCount G u W.rad : ℕ) ∧
      ∀ u ∈ boundaryRoots Q, inwardAnalyticCount G u W.rad + outwardAnalyticCount G u W.rad =
        Q.roots.count u := by
  classical
  let Q := initialAngular p e
  have hid := analytic_packet_identity_at hp lower first hi hk W
  have hQ := initialAngular_ne_zero first
  filter_upwards [hid, (analytic_packet_conservation p hp.radius_pos hQ W).filter_mono nhdsWithin_le_nhds,
    analyticAngular_contour_windings hp lower hi hk hQ W] with ρ hpk hco hw
  let G := analyticAngular p e ρ
  obtain ⟨packets,hpack,hshift⟩ := hpk
  obtain ⟨_,_,hunit,_,_⟩ := hw
  have heq (u : ℂ) (hu : u ∈ boundaryRoots Q) : inwardAnalyticRoots G u W.rad = packets u := by
    ext z
    simp only [G,inwardAnalyticRoots,Finset.mem_filter,(hco u hu).2,hpack u hu]
    tauto
  constructor
  · change k = (enclosed Q 1 : ℤ) - e + _
    rw [hshift]
    congr 1
    push_cast
    apply Finset.sum_congr rfl
    intro u hu
    change (∑ z ∈ packets u, (analyticMultiplicity G z : ℤ)) = (inwardAnalyticCount G u W.rad : ℤ)
    simp only [inwardAnalyticCount,heq u hu,Nat.cast_sum]
  · intro u hu
    rw [←(hco u hu).1]
    unfold inwardAnalyticCount outwardAnalyticCount inwardAnalyticRoots analyticDiskCount
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have hz0 := ((hco u hu).2 z).mp hz
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · exact (hunit z h hz0.2).elim
    · simp [h,not_lt_of_ge h.le]

theorem analytic_packet_formula {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := initialAngular p e
    ∃ W : AngularPacketWindow Q, W.rad < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let G := analyticAngular p e ρ
      k = (enclosed Q 1 : ℤ)-e+(∑ u ∈ boundaryRoots Q, inwardAnalyticCount G u W.rad : ℕ) ∧
      ∀ u ∈ boundaryRoots Q, inwardAnalyticCount G u W.rad + outwardAnalyticCount G u W.rad =
        Q.roots.count u := by
  obtain ⟨W,hW⟩ := exists_packetWindow (initialAngular p e) hε
  exact ⟨W,hW,analytic_packet_formula_at hp lower first hi hk W⟩

end MixedLoewner.Analytic
