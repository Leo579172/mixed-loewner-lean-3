import MixedLoewner.AngularLocalization
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The actual holomorphic angular extension of a real analytic planar field

For a real Taylor series p, the Laurent series below converges normally on every
fixed closed annulus when the physical radius is small enough. On the unit
circle it equals the original field multiplied by w^e/ρ^e.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def angularTerm (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ : ℝ) (t : ℕ) (w : ℂ) : ℂ :=
  ((ρ:ℂ)/w)^t * (coordinatePolynomial (e+t) (diagonalCoefficients (p (e+t)))).eval (w^2)

def analyticAngular (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ : ℝ) (w : ℂ) : ℂ :=
  ∑' t : ℕ, angularTerm p e ρ t w

/-- Normal convergence on a fixed annulus for small physical radius. -/
theorem angular_normal_majorant (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s S : ℝ} (hs : 0 < s) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ t (w : ℂ), s ≤ ‖w‖ → ‖w‖ ≤ S → ‖angularTerm p e ρ t w‖ ≤ u t := by
  obtain ⟨C,r,hC,hr,hpbound⟩ := p.le_mul_pow_of_radius_pos hp
  let Q := 4 * max 1 (S^2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let K := Q*r
  have hK : 0 < K := by dsimp [K]; positivity
  let a (ρ : ℝ) := ‖ρ‖/s*K
  have ac : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have ha : ∀ᶠ ρ in 𝓝 0, a ρ < 1/2 :=
    ac.eventually_lt continuousAt_const (by simp [a])
  filter_upwards [ha] with ρ hρ
  refine ⟨fun t => (C*K^e) * (1/2)^t, summable_geometric_two.mul_left _, ?_⟩
  intro t w hlo hhi
  have hc (j : ℕ) : ‖(coordinatePolynomial j (diagonalCoefficients (p j))).eval (w^2)‖ ≤ C*K^j := by
    calc
      _ ≤ Q^j * ‖p j‖ := by
        apply (norm_coordinatePolynomial_diagonal_on_disk (p j) (w^2)).trans
        have hw2 : ‖w^2‖ ≤ S^2 := (norm_pow w 2).le.trans (pow_le_pow_left₀ (norm_nonneg _) hhi 2)
        dsimp [Q]
        gcongr
      _ ≤ Q^j * (C*r^j) := by gcongr; exact hpbound j
      _ = _ := by dsimp [K]; rw [mul_pow]; ring
  simp only [angularTerm,norm_mul,norm_pow,norm_div,Complex.norm_real]
  have ha0 : 0 ≤ a ρ := by dsimp [a]; positivity
  calc
    _ ≤ (‖ρ‖/s)^t * (C*K^(e+t)) := by gcongr; exact hc _
    _ = C*K^e * (a ρ)^t := by simp only [a,mul_pow,pow_add]; ring
    _ ≤ _ := by gcongr

/-- The extension is holomorphic throughout this open angular annulus. -/
theorem analyticAngular_holomorphic (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s S : ℝ} (hs : 0 < s) :
    ∀ᶠ ρ : ℝ in 𝓝 0, AnalyticOnNhd ℂ (analyticAngular p e ρ) {w : ℂ | s < ‖w‖ ∧ ‖w‖ < S} := by
  have hU : IsOpen {w : ℂ | s < ‖w‖ ∧ ‖w‖ < S} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [angular_normal_majorant p hp e (S := S) hs] with ρ hh
  obtain ⟨u,hu,hb⟩ := hh
  apply DifferentiableOn.analyticOnNhd _ hU
  apply Complex.differentiableOn_tsum_of_summable_norm hu _ hU
    (fun t w hw => hb t w hw.1.le hw.2.le)
  intro t w hw
  have hne : w ≠ 0 := norm_pos_iff.mp (hs.trans hw.1)
  have hpoly := (coordinatePolynomial (e+t) (diagonalCoefficients (p (e+t)))).differentiable
  apply DifferentiableAt.differentiableWithinAt
  exact (((differentiableAt_const (ρ:ℂ)).div differentiableAt_id hne).pow t).mul
    ((hpoly _).comp w (differentiableAt_id.pow 2))

/-- On such a closed annulus the actual angular function is the uniform limit
of the normalized Taylor numerator fields of increasing truncation degree. -/
theorem analyticAngular_truncations (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius) (e : ℕ)
    {s S : ℝ} (hs : 0 < s) :
    ∀ᶠ ρ : ℝ in 𝓝 0, TendstoUniformlyOn
      (fun N w => (taylorAngular p e N ρ).eval w / w^(N-e)) (analyticAngular p e ρ) atTop
      {w : ℂ | s ≤ ‖w‖ ∧ ‖w‖ ≤ S} := by
  filter_upwards [angular_normal_majorant p hp e (S := S) hs] with ρ hh
  obtain ⟨u,hu,hb⟩ := hh
  have h := tendstoUniformlyOn_tsum_nat (f := angularTerm p e ρ) (s := {w : ℂ | s ≤ ‖w‖ ∧ ‖w‖ ≤ S})
    hu (fun t w hw => hb t w hw.1 hw.2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  filter_upwards [eventually_ge_atTop (M+e)] with N hN
  intro w hw
  have hh := hM (N-e+1) (by omega) w hw
  have hn : w ≠ 0 := norm_pos_iff.mp (hs.trans_le hw.1)
  change dist _ ((angularPolynomial e N _ ρ).eval w / w^(N-e)) < ε
  rw [angularPolynomial_div_pow (by omega) _ ρ hn]
  exact hh

/-- Restriction to the physical unit circle. -/
theorem analyticAngular_on_unit {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ w : ℂ, ‖w‖ = 1 →
      analyticAngular p e ρ w = (w^e/(ρ:ℂ)^e)*f (ρ*w) := by
  have hseries : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun j => p j (fun _ => z)) (f z) := by
    obtain ⟨R,hR⟩ := hp
    filter_upwards [EMetric.ball_mem_nhds (0:ℂ) hR.r_pos] with z hz
    simpa only [zero_add] using hR.hasSum hz
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp hseries
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hpos,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with ρ hρ hlt
  intro w hw
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hρn : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  let z : ℂ := (ρ:ℂ)*w
  have hs := hball (y := z) (by simpa [z,norm_mul,hw,abs_of_pos hρ] using hlt)
  have hlow : ∑ i ∈ Finset.range e, p i (fun _ => z) = 0 :=
    Finset.sum_eq_zero fun i hi => lower i (Finset.mem_range.mp hi) z
  have htail := (hasSum_nat_add_iff' e).mpr hs
  rw [hlow,sub_zero] at htail
  apply HasSum.tsum_eq
  apply (htail.mul_left (w^e/(ρ:ℂ)^e)).congr_fun
  intro t
  change angularTerm p e ρ t w = (w^e/(ρ:ℂ)^e)*p (t+e) (fun _ => z)
  rw [Nat.add_comm t e,diagonal_eq_realCoordinateForm]
  unfold angularTerm
  rw [←realCoordinateForm_on_unit _ _ hw]
  dsimp [z]
  rw [realCoordinateForm_scale,pow_add,pow_add,div_pow]
  field_simp
  ring

end MixedLoewner.Analytic
