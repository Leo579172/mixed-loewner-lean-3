import MixedLoewner.AnalyticSimpleRootPersistence
import MixedLoewner.ReciprocalChartConfinement

/-! # Exact simple-root counts after returning from scaled coordinates

Compact simple-root persistence supplies the roots on the scaled chart.
A genuine no-escape estimate for the physical family ensures that these
are all roots in the fixed physical interval. The inverse scaling map
also transfers simplicity, without an extra regularity assumption on the
physical family.
-/
noncomputable section
namespace MixedLoewner.Analytic
open Filter Set Finset
open scoped Topology

private theorem scaled_germ_deriv_ne_zero {f g : ℝ → ℝ} {ε u : ℝ} {m : ℕ}
    (he : ε ≠ 0) (hg : DifferentiableAt ℝ g u) (hs : deriv g u ≠ 0)
    (scale : (fun v => f (ε * v)) =ᶠ[𝓝 u] fun v => ε ^ m * g v) :
    deriv f (ε * u) ≠ 0 := by
  have hd : HasDerivAt (fun v => f (ε * v)) (ε ^ m * deriv g u) u :=
    (hg.hasDerivAt.const_mul (ε ^ m)).congr_of_eventuallyEq scale
  have hi : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) (ε * u) :=
    (hasDerivAt_id (ε * u)).div_const ε
  have hcomp := hd.comp_of_eq (ε * u) hi (by field_simp)
  have hf : HasDerivAt f ((ε ^ m * deriv g u) * (1 / ε)) (ε * u) := by
    convert hcomp using 1
    funext x
    simp [Function.comp_def, mul_div_cancel₀ _ he]
  rw [hf.deriv]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero m he) hs) (one_div_ne_zero he)

/-- Exact root count on a fixed interval from a scaled analytic profile
and an independently proved bound excluding escaping real zeros. -/
theorem scaled_simple_root_count (f : ℝ → ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (m : ℕ) (r M L : ℝ) (Z : Finset ℝ)
    (hr : 0 < r) (hM : 0 ≤ M) (hML : M < L)
    (hA : ∀ u ∈ Icc (-L) L, AnalyticAt ℝ G (0, u))
    (hZ : ∀ u, u ∈ Z ↔ u ∈ Icc (-L) L ∧ G (0, u) = 0)
    (hinside : ∀ u ∈ Z, u ∈ Ioo (-L) L)
    (hsimple : ∀ u ∈ Z, fderiv ℝ G (0, u) (0, 1) ≠ 0)
    (scale : ∀ u ∈ Icc (-L) L, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
      p.1 ≠ 0 → f p.1 (p.1 * p.2) = p.1 ^ m * G p)
    (confine : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x : ℝ,
      ε ≠ 0 → |x| ≤ r → f ε x = 0 → |x| < M * |ε|) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ S : Finset ℝ,
      (∀ x, x ∈ S ↔ x ∈ Icc (-r) r ∧ f ε x = 0) ∧
      S.card = Z.card ∧ (∀ x ∈ S, x ∈ Ioo (-r / 2) (r / 2)) ∧
      ∀ x ∈ S, deriv (f ε) x ≠ 0 := by
  classical
  have hL : 0 < L := hM.trans_lt hML
  have persist := compact_simple_root_persistence G (-L) L Z hA hZ hinside hsimple
  have uniform : ∀ᶠ ε : ℝ in 𝓝 0, ∀ u ∈ Icc (-L) L,
      AnalyticAt ℝ G (ε, u) ∧
      (ε ≠ 0 → (fun v => f ε (ε * v)) =ᶠ[𝓝 u] fun v => ε ^ m * G (ε, v)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    filter_upwards [(hA u hu).eventually_analyticAt, (scale u hu).eventually_nhds] with p hp hs
    refine ⟨hp, fun hep => ?_⟩
    have tend : Tendsto (fun v : ℝ => (p.1, v)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have near := tend.eventually hs
    exact near.mono fun _ hv => hv hep
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε * L < r / 2 :=
    (continuousAt_id.mul_const L).eventually (Iio_mem_nhds (by simpa using half_pos hr))
  filter_upwards [persist.filter_mono nhdsWithin_le_nhds,
    uniform.filter_mono nhdsWithin_le_nhds, confine.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hp hu hc he hε
  have hεpos : 0 < ε := hε
  have hεne : ε ≠ 0 := ne_of_gt hεpos
  obtain ⟨T, hT, card, simple⟩ := hp
  let S := T.image (fun u => ε * u)
  have tin (u : ℝ) (htu : u ∈ T) : u ∈ Icc (-L) L := ((hT u).mp htu).1
  have xsmall (u : ℝ) (htu : u ∈ T) : |ε * u| < r / 2 := by
    rw [abs_mul, abs_of_pos hεpos]
    have huabs : |u| ≤ L := abs_le.mpr (tin u htu)
    exact (mul_le_mul_of_nonneg_left huabs hεpos.le).trans_lt he
  have pointscale (u : ℝ) (huu : u ∈ Icc (-L) L) :
      f ε (ε * u) = ε ^ m * G (ε, u) := ((hu u huu).2 hεne).eq_of_nhds
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨u, htu, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨?_, ?_⟩
      · have hs := abs_lt.mp (xsmall u htu)
        constructor <;> linarith [hs.1, hs.2]
      · rw [pointscale u (tin u htu), ((hT u).mp htu).2, mul_zero]
    · intro hx
      have bound := hc x hεne (abs_le.mpr hx.1) hx.2
      have uabs : |x / ε| < L := by
        rw [abs_div, abs_of_pos hεpos, div_lt_iff₀ hεpos]
        exact bound.trans (by simpa only [abs_of_pos hεpos] using mul_lt_mul_of_pos_right hML hεpos)
      have uin : x / ε ∈ Icc (-L) L := abs_le.mp uabs.le
      have unscale : ε * (x / ε) = x := by field_simp
      have uproot : G (ε, x / ε) = 0 := by
        have eq := pointscale (x / ε) uin
        rw [unscale, hx.2] at eq
        exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero m hεne)
      exact Finset.mem_image.mpr ⟨x / ε, (hT _).mpr ⟨uin, uproot⟩, unscale⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hεne h)]
    exact card
  · intro x hx
    obtain ⟨u, htu, rfl⟩ := Finset.mem_image.mp hx
    simpa only [neg_div] using abs_lt.mp (xsmall u htu)
  · intro x hx
    obtain ⟨u, htu, rfl⟩ := Finset.mem_image.mp hx
    have ha := (hu u (tin u htu)).1
    have slice : AnalyticAt ℝ (fun v => G (ε, v)) u :=
      ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact scaled_germ_deriv_ne_zero hεne slice.differentiableAt
      (simple u htu) ((hu u (tin u htu)).2 hεne)

end MixedLoewner.Analytic
