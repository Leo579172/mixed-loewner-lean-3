import MixedLoewner.AngularExtension

/-! # The two boundary windings of the holomorphic angular field

The field on the physical unit circle computes the local index of f, shifted by
the degree e. On the inner comparison circle its winding is the root count of the
initial angular polynomial Q in the open unit disk. Every zero of the actual
extension in between lies in a unique chosen boundary disk.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem analyticAngular_uniform (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius) (e : ℕ)
    {s S ε : ℝ} (hs : 0 < s) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ w : ℂ, s ≤ ‖w‖ → ‖w‖ ≤ S →
      ‖analyticAngular p e ρ w - (initialAngular p e).eval w‖ < ε := by
  filter_upwards [analyticAngular_truncations p hp e (S := S) hs,
    angularTaylor_uniform_on_annulus p hp e hs hS (half_pos hε)] with ρ ht hρ
  intro w hlo hhi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((ht.tendsto_at ⟨hlo,hhi⟩).sub_const ((initialAngular p e).eval w)).norm
  filter_upwards [eventually_ge_atTop e] with N hN
  simpa only [initialAngular,taylorAngular,angularInitial,eval_comp,eval_pow,eval_X] using
    (hρ N hN w hlo hhi).le

theorem analyticAngular_relative (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s S : ℝ} (hs : 0 < s) (hS : 0 ≤ S) {K : Set ℂ} (hK : IsCompact K)
    (hlo : ∀ w ∈ K, s ≤ ‖w‖) (hhi : ∀ w ∈ K, ‖w‖ ≤ S)
    (hn : ∀ w ∈ K, (initialAngular p e).eval w ≠ 0) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ w ∈ K, ‖analyticAngular p e ρ w - (initialAngular p e).eval w‖ <
      ‖(initialAngular p e).eval w‖ := by
  by_cases hne : K.Nonempty
  · let Q := initialAngular p e
    obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hne Q.continuous.norm.continuousOn
    filter_upwards [analyticAngular_uniform p hp e hs hS (norm_pos_iff.mpr (hn u hu))] with ρ hρ
    exact fun w hw => (hρ w (hlo w hw) (hhi w hw)).trans_le (hmin hw)
  · exact Eventually.of_forall fun _ w hw => (hne ⟨w,hw⟩).elim

theorem analyticAngular_annulus_cover (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    {e : ℕ} (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z : ℂ, W.inner ≤ ‖z‖ → ‖z‖ ≤ 1 → analyticAngular p e ρ z = 0 →
      ∃ u ∈ boundaryRoots (initialAngular p e), dist z u < W.rad := by
  have h := analyticAngular_relative p hp e W.inner_pos zero_le_one W.outside_compact
    (fun _ hw => hw.1) (fun _ hw => hw.2.1) (fun _ hw => W.outside_nonzero hQ hw)
  filter_upwards [h] with ρ hρ
  intro z hlo hhi he
  by_contra! hout
  have hz := hρ z ⟨hlo,hhi,hout⟩
  simp [he] at hz

theorem analyticAngular_contour_windings {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    (hQ : initialAngular p e ≠ 0) (W : AngularPacketWindow (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let G := analyticAngular p e ρ
      (∀ w : ℂ, W.inner ≤ ‖w‖ → ‖w‖ ≤ 1 → AnalyticAt ℂ G w) ∧
      (∀ w : ℂ, ‖w‖ = W.inner → G w ≠ 0) ∧ (∀ w : ℂ, ‖w‖ = 1 → G w ≠ 0) ∧
      circleWinding G W.inner (enclosed (initialAngular p e) 1 : ℤ) ∧ circleWinding G 1 (e + k) := by
  let Q := initialAngular p e
  have hs := W.inner_pos
  have hg : ∀ w : ℂ, ‖w‖ = W.inner → Q.eval w ≠ 0 := fun _ hw => W.eval_inner_ne hQ hw
  have sph (w : ℂ) (hw : w ∈ sphere (0:ℂ) W.inner) : ‖w‖ = W.inner := by simpa using hw
  have hrel := analyticAngular_relative p hp.radius_pos e hs hs.le (isCompact_sphere (0:ℂ) W.inner)
    (fun w hw => (sph w hw).ge) (fun w hw => (sph w hw).le) (fun w hw => hg w (sph w hw))
  have hunit := analyticAngular_on_unit hp lower
  have hhol := analyticAngular_holomorphic p hp.radius_pos e (S := 2) (half_pos hs)
  obtain ⟨T,hT,hwind⟩ := hk
  obtain ⟨_,S,hS,hn⟩ := hi
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hrel.filter_mono nhdsWithin_le_nhds,hhol.filter_mono nhdsWithin_le_nhds,hunit,hpos,
    (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hS).filter_mono nhdsWithin_le_nhds] with ρ hρ hholρ hU hr hrT hrS
  let G := analyticAngular p e ρ
  have han (w : ℂ) (hlo : W.inner ≤ ‖w‖) (hhi : ‖w‖ ≤ 1) : AnalyticAt ℂ G w :=
    hholρ w ⟨(half_lt_self hs).trans_le hlo,hhi.trans_lt (by norm_num)⟩
  have hne : (ρ:ℂ)^e ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have houter (w : ℂ) (hw : ‖w‖ = 1) : G w ≠ 0 := by
    have hwn : w ≠ 0 := by intro h; simp [h] at hw
    have he : ‖(ρ:ℂ)*w‖ = ρ := by simp [norm_mul,hw,abs_of_pos hr]
    rw [show G w = _ from hU w hw]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hwn) hne) (hn ((ρ:ℂ)*w) (by rwa [he]) (by rwa [he]))
  refine ⟨han,?_,houter,?_,?_⟩
  · intro w hw he
    have hh := hρ w (by simpa using hw)
    change G w = 0 at he
    change ‖G w - _‖ < _ at hh
    simp [he] at hh
  · have cont : Continuous (circleMap (0:ℂ) W.inner) := by unfold circleMap; fun_prop
    have cg : ContinuousOn G (sphere (0:ℂ) W.inner) := by
      intro w hw
      exact (han w (sph w hw).ge ((sph w hw).le.trans W.inner_lt.le)).continuousAt.continuousWithinAt
    have cc : Continuous (fun t => G (circleMap 0 W.inner t)) := cg.comp_continuous cont
      (fun t => circleMap_mem_sphere _ hs.le t)
    rw [←W.enclosed_eq]
    apply (circleWinding_iff_of_close (f := Q.eval) (g := G) (Q.continuous.comp cont) cc _).mp
      (polynomial_circle_winding Q hs hg)
    exact fun t => hρ _ (circleMap_mem_sphere _ hs.le t)
  · have scaled : circleWinding (fun w : ℂ => f (ρ*w)) 1 k := by
      simpa only [circleWinding,circleMap_zero,Complex.ofReal_one,one_mul] using hwind ρ hr hrT
    have fac := circleWinding_const_mul (inv_ne_zero hne) scaled
    have prod := circleWinding_mul (circleWinding_zpow zero_lt_one e) fac
    apply (circleWinding_congr_on (g := G) _).mp prod
    intro t
    have hw : ‖circleMap (0:ℂ) 1 t‖ = 1 := by simp
    rw [show G _ = _ from hU _ hw]
    simp only [div_eq_mul_inv,mul_assoc]

end MixedLoewner.Analytic
