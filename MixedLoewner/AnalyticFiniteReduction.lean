import MixedLoewner.CartesianPowerCone
import MixedLoewner.GermPreparation
import MixedLoewner.PowerSectors
import MixedLoewner.FiniteDetermination

/-! Every isolated zero of an arbitrary real analytic planar field admits a
power lower bound. Consequently the analytic mixed index conjecture is
equivalent to its restriction to polynomial inputs. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.Analytic

theorem cone_power_lower_of_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0)
    (hi : IsolatedZero f) : ConePowerLower f := by
  obtain ⟨F,hF,hres⟩ := exists_cartesian_holomorphic_extension hf
  obtain ⟨E,hE,hs,ha,C,r,hC,hr,hg⟩ := germ_puiseux_product_lower hF (vertical_germ_nonzero hi hres)
  obtain ⟨n,c,hc,hb⟩ := ramified_cone_of_preparation hi hres E hE hs
    (fun a h => (ha a h).1) (fun a h => (ha a h).2)
    (fun a h => hg.mono fun _ ht => (ht.1 a h).1) hC hr (hg.mono fun _ ht => ht.2)
  exact conePowerLower_of_ramified ⟨E,n,c,hE,hc,hb⟩

/-- The planar isolated-zero Łojasiewicz estimate, derived from holomorphic
fiber preparation, separation of nonreal sheets, and four real sectors. -/
theorem isolated_power_lower : IsolatedPowerLowerBound := by
  intro f hf hi
  have rot (u : ℂ) (hu : ‖u‖ = 1) : ConePowerLower (fun z => f (u*z)) := by
    apply cone_power_lower_of_analytic
    · exact hf.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
    · obtain ⟨r,hr,hn⟩ := hi.2
      refine ⟨by simpa using hi.1,r,hr,fun z hp hs => hn (u*z) ?_ ?_⟩
      · rwa [norm_mul,hu,one_mul]
      · rwa [norm_mul,hu,one_mul]
  exact powerLower_of_four_cones (cone_power_lower_of_analytic hf hi)
    (by simpa using rot (-1) (by simp)) (rot I (by simp)) (rot (-I) (by simp))

/-- Each real analytic input has a real polynomial input with the same
isolated mixed zero and the same exact local index. -/
theorem exists_index_preserving_polynomial {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) (bs : List ℂ)
    (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃ terms : List (ℝ × ℕ × ℕ), IsolatedZero (mixed bs (asComplex (polynomialInput terms))) ∧
      ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ↔
        HasLocalIndex (mixed bs (asComplex (polynomialInput terms))) k := by
  have hf := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs
  obtain ⟨a,c,hc,hb⟩ := isolated_power_lower _ hf hi
  obtain ⟨terms,hz,hj⟩ := exists_mixed_polynomial_jet hu bs a
  have hg := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp (polynomialInput_analyticAt terms 0)) bs
  have close := closeOutput_of_power_bounds hc hf.eventually_continuousAt hg.eventually_continuousAt hb hj
  exact ⟨terms,isolatedZero_of_close (hz.trans hi.1) close,fun _ => hasLocalIndex_iff_of_close close⟩

/-- The reduction to finite sums of homogeneous polynomial inputs has no
extra analytic premise. This equivalence supplies the polynomial-to-analytic
step; the polynomial bound is proved in the main proof dependencies. -/
theorem analytic_mixed_iff_polynomial : MixedIndexBound ↔ PolynomialMixedBound :=
  mixedIndexBound_iff_polynomial_of_power_lower isolated_power_lower

end MixedLoewner.Analytic
