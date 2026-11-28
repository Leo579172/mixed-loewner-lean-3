import MixedLoewner.PhysicalStraightening
import MixedLoewner.CrossingHomotopy

/-! # Signed charge on a straight line and the angular inward count

For an isolated analytic plane field, the same local multiplicity appears
in the global angular index identity and in the signed crossing identity on the
straight line x=ρ in the rotated frame u. Endpoints and the whole radial
homotopy lie in the nonvanishing region. No transversality is required.
-/
noncomputable section
open Complex Set Filter Metric MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem real_analytic_projection_zeros {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hg : AnalyticOnNhd ℝ g (Icc a b)) (hn : (g b).re ≠ 0) :
    ∃ S : Finset ℝ, ∀ t : ℝ, t ∈ S ↔ t ∈ Ioo a b ∧ (g t).re = 0 := by
  classical
  let F (t : ℝ) := (g t).re
  have hA : AnalyticOnNhd ℝ F (Icc a b) := fun t ht => (Complex.reCLM.analyticAt _).comp (hg t ht)
  have hR := right_mem_Icc.mpr hab
  have h0 : (hA b hR).order ≠ ⊤ := by
    rw [(hA b hR).order_eq_zero_iff.mpr hn]
    simp
  have hfin : (Icc a b ∩ {t : ℝ | F t = 0}).Finite := by
    by_contra h
    obtain ⟨z,hz,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_left
    have hg := hA.order_ne_top_of_isPreconnected isPreconnected_Icc hR hz h0
    have hp := (hA z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hh => hg ((hA z hz).order_eq_top_iff.mpr hh))
    have hnear := eventually_nhdsWithin_iff.mp hp
    obtain ⟨y,⟨hne,_,hy⟩,hnot⟩ := ((accPt_iff_frequently.mp hacc).and_eventually hnear).exists
    exact (hnot hne) hy
  have h := hfin.subset (Set.inter_subset_inter_left _ Ioo_subset_Icc_self)
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

theorem physicalChart_cartesian (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ : ℝ) :
    physicalChart f e c u ρ =
      fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2):ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c := by
  funext t
  simp [physicalChart,slopeDirection_cartesian,mul_assoc]

/-- Signed straight-slope crossing sum for a prescribed angular packet.
The physical field is evaluated at ρu(1+i t), on a line transverse to the ray. -/
theorem straight_ray_packet_with_coefficient {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c = angularLeading (initialAngular p e) e (slopeDirection u) ∧ c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let g := straightChart f e c u ρ
      AnalyticOnNhd ℝ g (Icc (-r) r) ∧ (g (-r)).re ≠ 0 ∧ (g r).re ≠ 0 ∧ (∀ t ∈ Icc (-r) r, g t ≠ 0) ∧
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  classical
  obtain ⟨c,r,hcoeff,hc,hr,hre,hm⟩ := matched_slope_charge_with_coefficient hp lower first hi W hu hε
  have hends : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| = r → (physicalChart f e c u ρ t).re ≠ 0 := by
    filter_upwards [hm] with ρ hh
    rw [physicalChart_cartesian]
    exact hh.1
  have hb := stretchChart_band hp.analyticAt hi e hc (W.root_mem hu).2 hr hends
  refine ⟨c,r,hcoeff,hc,hr,hre,?_⟩
  filter_upwards [hb,hm] with ρ hB hM
  let H := stretchChart f e c u ρ
  have H0 : H 0 = physicalChart f e c u ρ := stretchChart_zero _ _ _ _ _
  have H1 : H 1 = straightChart f e c u ρ := stretchChart_one _ _ _ _ _
  obtain ⟨hct,hn,hend,hA⟩ := hB
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h1e := hend 1 h1
  change (H 1 (-r)).re ≠ 0 ∧ (H 1 r).re ≠ 0 at h1e
  rw [H1] at h1e
  have hab : -r ≤ r := by linarith
  obtain ⟨S,hs⟩ := real_analytic_projection_zeros hab hA h1e.2
  obtain ⟨S₀,hs₀,hd⟩ := hM.2.2
  have hd0 : H 0 = _ := H0.trans (physicalChart_cartesian f e c u ρ)
  have Hsum := charge_sums_homotopy (H := H) S₀ S hab hct hn (fun s hh => (hend s hh).1)
    (fun s hh => (hend s hh).2) (by rw [hd0]; exact hs₀) (by rw [H1]; exact hs)
  refine ⟨hA,h1e.1,h1e.2,?_,S,hs,?_⟩
  · rw [←H1]
    exact hn 1 h1
  · rw [H1,hd0] at Hsum
    exact Hsum.symm.trans hd

theorem straight_ray_packet_identity {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let g := straightChart f e c u ρ
      (g (-r)).re ≠ 0 ∧ (g r).re ≠ 0 ∧ (∀ t ∈ Icc (-r) r, g t ≠ 0) ∧
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad : ℤ) := by
  obtain ⟨c,r,_,hc,hr,he,h⟩ := straight_ray_packet_with_coefficient hp lower first hi W hu hε
  exact ⟨c,r,hc,hr,he,h.mono fun _ hh => hh.2⟩

end MixedLoewner.Analytic
