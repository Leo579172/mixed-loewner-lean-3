import MixedLoewner.AngularMonomialChart

/-! # The signed crossing identity for actual analytic angular charts

For any real-axis parametrization of the physical circle which is conformal
at the chosen boundary point, the leading form determines the exponent.
The proof constructs the normalizing constant and an arbitrarily small
chart circle; no monomial comparison, crossing list, or argument lift is
assumed from the user.
-/
noncomputable section
open Complex Set Filter Metric MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem chartOutput_real {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    {h : ℂ → ℂ} (hreal : ∀ x : ℝ, ‖h x‖ = 1) (c : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ x : ℝ, chartOutput p e h c ρ x = f ((ρ:ℂ)*h x)/(ρ:ℂ)^e/c := by
  filter_upwards [analyticAngular_on_unit hp lower] with ρ hρ
  intro x
  have hn : h (x:ℂ) ≠ 0 := by intro hh; have h1 := hreal x; simp [hh] at h1
  rw [chartOutput,hρ _ (hreal x)]
  congr 1
  calc
    _ = (f ((ρ:ℂ)*h x)/(ρ:ℂ)^e) * (h x)^e / (h x)^e := by ring
    _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero _ hn)

theorem angular_chart_charge {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hd : deriv h 0 ≠ 0)
    (hreal : ∀ x : ℝ, ‖h x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count (h 0)
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let g := fun x : ℝ => f ((ρ:ℂ)*h x) / (ρ:ℂ)^e / c
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t =
          (m:ℤ) - 2*(upperSemidiskCount (chartOutput p e h c ρ) r : ℤ) := by
  obtain ⟨c,r,hc,hr,hre,hcomp⟩ := angular_chart_comparison p hp.radius_pos e (initialAngular_ne_zero first)
    hh hd (by simpa using hreal 0) hε
  refine ⟨c,r,hc,hr,hre,?_⟩
  obtain ⟨_,R,hR,hn⟩ := hi
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hcomp.filter_mono nhdsWithin_le_nhds,chartOutput_real hp lower hreal c,hpos,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with ρ hhρ hφ hρ hrR
  have hno (x : ℝ) (_ : |x| ≤ r) : chartOutput p e h c ρ x ≠ 0 := by
    rw [hφ x]
    have he : ‖(ρ:ℂ)*h (x:ℂ)‖ = ρ := by simp [norm_mul,hreal x,abs_of_pos hρ]
    have hfn := hn ((ρ:ℂ)*h x) (by rwa [he]) (by rwa [he])
    exact div_ne_zero (div_ne_zero hfn (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne'))) hc
  obtain ⟨S,hS,hD⟩ := semidisk_charge_identity hr _ hhρ.1 hno hhρ.2
  have heq : (fun x : ℝ => chartOutput p e h c ρ x) =
      fun x : ℝ => f ((ρ:ℂ)*h x)/(ρ:ℂ)^e/c := funext hφ
  exact ⟨S,by simpa only [hφ] using hS, heq ▸ hD⟩

end MixedLoewner.Analytic
