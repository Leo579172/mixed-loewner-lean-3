import MixedLoewner.Harmonic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A genuine germ calculation. The input is the real part of a function
holomorphic near zero; there is no polynomial or global analyticity assumption. -/

noncomputable section
open Complex Filter Set
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

def paired (a : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ := (h z + a * conj (h z)) / 2

theorem factor_paired {h : ℂ → ℂ} {v z : ℂ} (dh : HasDerivAt h v z) (β a : ℂ) :
    factor β (paired a h) z = (v + β * a * conj v) / 2 := by
  have conj_two : conj (2 : ℂ) = 2 := map_ofNat _ _
  have hpair : paired a h = fun w => (1/2 : ℂ) * h w + conj ((conj a / 2) * h w) := by
    funext w
    simp [paired, map_div₀, conj_two]
    ring
  rw [hpair, factor_holo_add_conj (dh.const_mul (1/2)) (dh.const_mul (conj a / 2))]
  simp [map_div₀, conj_two]
  ring

/-- Changing the representative in a neighborhood preserves each factor. -/
theorem factor_congr_germ {f g : ℂ → ℂ} (hf : f =ᶠ[𝓝 0] g) (β : ℂ) :
    factor β f =ᶠ[𝓝 0] factor β g := by
  have hD : fderiv ℝ f =ᶠ[𝓝 0] fderiv ℝ g := hf.fderiv
  filter_upwards [hD] with z hz
  simp only [factor, dz, dbar, hz]

theorem mixed_realPart_germ (bs : List ℂ) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    mixed bs (asComplex fun z => (h z).re) =ᶠ[𝓝 0]
      paired bs.prod (deriv^[bs.length] h) := by
  induction bs with
  | nil =>
    apply Filter.Eventually.of_forall
    intro z
    simpa [mixed, asComplex, paired] using Complex.re_eq_add_conj (h z)
  | cons β bs ih =>
    change factor β (mixed bs (asComplex fun z => (h z).re)) =ᶠ[𝓝 0] _
    apply (factor_congr_germ ih β).trans
    have han := (hh.iterated_deriv bs.length).eventually_analyticAt
    filter_upwards [han] with z hz
    rw [factor_paired hz.differentiableAt.hasDerivAt]
    simp only [List.prod_cons, List.length_cons, Function.iterate_succ', Function.comp_apply, paired]

/-- Index and isolation depend only on the function on a neighborhood. -/
theorem isolatedZero_congr_germ {f g : ℂ → ℂ} (he : f =ᶠ[𝓝 0] g) :
    IsolatedZero f ↔ IsolatedZero g := by
  have e0 := he.eq_of_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  constructor <;> rintro ⟨h0, ε, hε, hz⟩ <;>
    refine ⟨by simpa [e0] using h0, min δ ε, lt_min hδ hε, ?_⟩ <;>
    intro z hpos hsmall <;>
    have hez := hball z (by simpa [Metric.mem_ball, dist_zero_right] using (lt_min_iff.mp hsmall).1) <;>
    simpa [hez] using hz z hpos (lt_min_iff.mp hsmall).2

theorem localIndex_congr_germ {f g : ℂ → ℂ} {k : ℤ} (he : f =ᶠ[𝓝 0] g) :
    HasLocalIndex f k ↔ HasLocalIndex g k := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  have atRadius (r : ℝ) (hr : 0 < r) (hsmall : r < δ) :
      circleWinding f r k ↔ circleWinding g r k := by
    have hp (t : ℝ) : f (circleMap 0 r t) = g (circleMap 0 r t) :=
      hball _ (by simpa [Metric.mem_ball, abs_of_pos hr] using hsmall)
    simp only [circleWinding, hp]
  constructor <;> rintro ⟨ε, hε, hr⟩ <;> refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  · intro r hp hs
    exact (atRadius r hp (lt_min_iff.mp hs).1).mp (hr r hp (lt_min_iff.mp hs).2)
  · intro r hp hs
    exact (atRadius r hp (lt_min_iff.mp hs).1).mpr (hr r hp (lt_min_iff.mp hs).2)

end MixedLoewner.Analytic
