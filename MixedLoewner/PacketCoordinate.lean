import MixedLoewner.PacketConservation
import MixedLoewner.SlopeChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Identification of the upper-slope count and the inward angular count

All zeros in each original disk cluster at its center. A noncritical coordinate
maps a sufficiently small slope disk injectively into that disk, and its image
contains a neighborhood of the center. Clustering gives surjectivity on the
actual perturbed zeros. Thus the two counts use exactly the same zeros with the
same multiplicities.
-/
noncomputable section
open Complex Polynomial Set Filter Metric MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

/-- No zero in a packet can stay away from its center as the radius shrinks. -/
theorem analytic_packet_clusters (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    {e : ℕ} (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e))
    {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z : ℂ, dist z u ≤ W.rad → analyticAngular p e ρ z = 0 → dist z u < d := by
  let K := closedBall u W.rad \ ball u d
  have hK : IsCompact K := (isCompact_closedBall u _).diff isOpen_ball
  have hlow (w : ℂ) (hw : w ∈ K) : W.inner ≤ ‖w‖ := (W.disk_outside_inner hu hw.1).le
  have hhi (w : ℂ) (hw : w ∈ K) : ‖w‖ ≤ 3 := by
    have hh := dist_triangle w u (0:ℂ)
    simp only [dist_zero_right,(W.root_mem hu).2] at hh
    have hwu : dist w u ≤ W.rad := hw.1
    linarith [W.inner_pos,W.rad_inside]
  have hfree (w : ℂ) (hw : w ∈ K) : (initialAngular p e).eval w ≠ 0 := by
    intro h
    have he : w ≠ u := by intro hwu; subst w; exact hw.2 (mem_ball_self hd)
    have hm := (Polynomial.mem_roots hQ).mpr h
    have hsep := W.separated w hm u (W.root_mem hu).1 he
    have hwu : dist w u ≤ W.rad := hw.1
    linarith [W.rad_pos]
  filter_upwards [analyticAngular_relative p hp e W.inner_pos (by norm_num : (0:ℝ)≤3) hK hlow hhi hfree]
    with ρ hρ
  intro w hw hz
  by_contra hn
  have hh := hρ w ⟨hw,hn⟩
  simp [hz] at hh

theorem chart_multiplicity {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ} {h : ℂ → ℂ} {c : ℂ}
    {ρ : ℝ} {t : ℂ} (hh : AnalyticAt ℂ h t) (hd : deriv h t ≠ 0) (hn : h t ≠ 0) (hc : c ≠ 0)
    (hG : AnalyticAt ℂ (analyticAngular p e ρ) (h t)) :
    analyticMultiplicity (chartOutput p e h c ρ) t = analyticMultiplicity (analyticAngular p e ρ) (h t) := by
  let G := analyticAngular p e ρ
  let a (z : ℂ) := (h z)⁻¹^e / c
  have ha : AnalyticAt ℂ a t := ((hh.inv hn).pow e).div analyticAt_const hc
  have han : a t ≠ 0 := div_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hc
  have hg : AnalyticAt ℂ (G ∘ h) t := hG.comp hh
  have heq : chartOutput p e h c ρ = a*(G ∘ h) := by
    funext z
    simp [chartOutput,a,G,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  rw [heq,←multiplicity_change_of_coordinate hh hd hG,analyticMultiplicity_eq (ha.mul hg),
    analyticMultiplicity_eq hg,ha.order_mul hg,ha.order_eq_zero_iff.mpr han,zero_add]

/-- Local surjectivity and injectivity facts needed for a noncritical chart. -/
theorem coordinate_neighborhood {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hd : deriv h 0 ≠ 0) :
    (∃ U ∈ 𝓝 (0:ℂ), InjOn h U) ∧ ∀ r : ℝ, 0 < r → h '' ball 0 r ∈ 𝓝 (h 0) := by
  have hder := (hh.contDiffAt (n := 1)).hasStrictDerivAt le_rfl
  have he := hder.hasStrictFDerivAt_equiv hd
  let H := he.toPartialHomeomorph h
  refine ⟨⟨H.source,H.open_source.mem_nhds he.mem_toPartialHomeomorph_source,H.injOn⟩,?_⟩
  intro r hr
  rw [←hder.map_nhds_eq hd]
  exact Filter.image_mem_map (ball_mem_nhds _ hr)

/-- Exact counts in a fixed pair of nested coordinate disks. The only geometric
conditions describe the ordinary chart, independent of all perturbed roots. -/
theorem angular_counts_in_chart (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    {e : ℕ} (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e))
    {h : ℂ → ℂ} (hu : h 0 ∈ boundaryRoots (initialAngular p e)) (hh : AnalyticAt ℂ h 0)
    (hd : deriv h 0 ≠ 0) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (h1 : ∀ t : ℂ, ‖t‖ < r → dist (h t) (h 0) < W.rad ∧ AnalyticAt ℂ h t ∧
      deriv h t ≠ 0 ∧ (0 < t.im ↔ ‖h t‖ < 1))
    (hinj : InjOn h (ball 0 r))
    (hcomp : ∀ᶠ ρ : ℝ in 𝓝 0, AnalyticOnNhd ℂ (chartOutput p e h c ρ) (closedBall 0 r) ∧
      ∀ z : ℂ, ‖z‖ = r → chartOutput p e h c ρ z ≠ 0) :
    ∀ᶠ ρ : ℝ in 𝓝 0, upperSemidiskCount (chartOutput p e h c ρ) r =
      inwardAnalyticCount (analyticAngular p e ρ) (h 0) W.rad := by
  classical
  have hopen := (coordinate_neighborhood hh hd).2 r hr
  obtain ⟨d,hdpos,hdsub⟩ := Metric.mem_nhds_iff.mp hopen
  have hcluster := analytic_packet_clusters p hp hQ W hu hdpos
  filter_upwards [hcomp,hcluster,analytic_packet_conservation p hp hQ W,
    analyticAngular_holomorphic p hp e (S := 3) (half_pos W.inner_pos)] with ρ hcmp hcs hcons hA
  let G := analyticAngular p e ρ
  let F := chartOutput p e h c ρ
  have hmem (t : ℂ) : t ∈ analyticDiskZeros F 0 r ↔ ‖t‖ < r ∧ F t = 0 := by
    simpa only [sub_zero] using (analytic_disk_winding 0 hr hcmp.1 (by simpa using hcmp.2)).1 t
  have hwmem (z : ℂ) : z ∈ inwardAnalyticRoots G (h 0) W.rad ↔ dist z (h 0) < W.rad ∧
      ‖z‖ < 1 ∧ G z = 0 := by
    change z ∈ (analyticDiskZeros G (h 0) W.rad).filter _ ↔ _
    rw [Finset.mem_filter,(hcons _ hu).2]
    tauto
  have hmG (t : ℂ) (ht : ‖t‖ < r) : h t ≠ 0 ∧ AnalyticAt ℂ G (h t) := by
    have hdist := (h1 t ht).1
    have hl := W.disk_outside_inner hu hdist.le
    have hhi := dist_triangle (h t) (h 0) (0:ℂ)
    simp only [dist_zero_right,(W.root_mem hu).2] at hhi
    exact ⟨norm_pos_iff.mp (W.inner_pos.trans hl), hA _ ⟨by linarith [W.inner_pos],
      by linarith [W.rad_inside,W.inner_pos]⟩⟩
  have hzero (t : ℂ) (ht : ‖t‖ < r) : F t = 0 ↔ G (h t) = 0 := by
    simp [F,chartOutput,G,hc,(hmG t ht).1]
  unfold upperSemidiskCount inwardAnalyticCount
  apply Finset.sum_bij (fun t _ => h t)
  · intro t ht
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ht
    obtain ⟨hr',hz⟩ := (hmem t).mp ha
    exact (hwmem _).mpr ⟨(h1 t hr').1,(h1 t hr').2.2.2.mp hi,(hzero t hr').mp hz⟩
  · intro x hx y hy hxy
    apply hinj _ _ hxy <;> simpa using ((hmem _).mp (Finset.mem_filter.mp ‹_›).1).1
  · intro z hz
    obtain ⟨hzu,hzn,hz0⟩ := (hwmem z).mp hz
    obtain ⟨t,ht,hzt⟩ := hdsub (hcs z hzu.le hz0)
    have ht' : ‖t‖ < r := by simpa using ht
    refine ⟨t,Finset.mem_filter.mpr ⟨(hmem t).mpr ⟨ht',(hzero t ht').mpr (hzt ▸ hz0)⟩,
      (h1 t ht').2.2.2.mpr (hzt ▸ hzn)⟩,hzt⟩
  · intro t ht
    have hr' := ((hmem _).mp (Finset.mem_filter.mp ht).1).1
    exact chart_multiplicity (h1 t hr').2.1 (h1 t hr').2.2.1 (hmG t hr').1 hc (hmG t hr').2

end MixedLoewner.Analytic
