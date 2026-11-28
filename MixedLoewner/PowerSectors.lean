import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Recovering a full-disk power lower bound from ramified planar sectors -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.Analytic

def ConePowerLower (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y| ≤ x →
    c*x^n ≤ ‖f ((x:ℂ)+(y:ℂ)*I)‖

def RamifiedConePowerLower (f : ℂ → ℂ) : Prop :=
  ∃ (E n : ℕ) (c : ℝ), 0 < E ∧ 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y| ≤ t^E →
    c*t^n ≤ ‖f (((t^E:ℝ):ℂ)+(y:ℂ)*I)‖

theorem conePowerLower_of_ramified {f : ℂ → ℂ} (h : RamifiedConePowerLower f) : ConePowerLower f := by
  obtain ⟨E,n,c,hE,hc,hb⟩ := h
  let T (x : ℝ) := x^(E:ℝ)⁻¹
  have hne : (E:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hE.ne')
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa [T,Real.zero_rpow hne] using ((Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg E))).continuousAt (x := 0)).tendsto
  have ht' : Tendsto T (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht.mono_left nhdsWithin_le_nhds,(show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).mono fun x hx => Real.rpow_pos_of_pos hx _⟩
  refine ⟨n,c,hc,?_⟩
  filter_upwards [ht'.eventually hb,(ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hest hsmall hpos
  intro y hy
  have hx : 0 < x := hpos
  have hT : 0 < T x := Real.rpow_pos_of_pos hx _
  have heq : (T x)^E = x := Real.rpow_inv_natCast_pow hx.le hE.ne'
  have hle : x ≤ T x := by
    simpa only [heq,pow_one] using pow_le_pow_of_le_one hT.le (le_of_lt hsmall) hE
  have hbnd := hest y (heq.symm ▸ hy)
  rw [heq] at hbnd
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hle n) hc.le).trans hbnd

private def front (z : ℂ) : Prop := 0 < z.re ∧ |z.im| ≤ z.re

private theorem sectorBound {f : ℂ → ℂ} (u : ℂ) (hu : ‖u‖ = 1)
    (h : ConePowerLower (fun z => f (u*z))) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ z : ℂ in 𝓝 0, front (u⁻¹*z) → c*‖z‖^n ≤ ‖f z‖ := by
  obtain ⟨n,c,hc,hb⟩ := h
  have hne : u ≠ 0 := fun hv => by simp [hv] at hu
  let W (z : ℂ) := u⁻¹*z
  have hW : ∀ z, ‖W z‖ = ‖z‖ := by intro z; simp [W,norm_mul,hu]
  have ht : Tendsto (fun z : ℂ => (W z).re) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun z : ℂ => (W z).re) := by dsimp [W]; fun_prop
    simpa [W] using (h.continuousAt (x := 0)).tendsto
  refine ⟨n,c/2^n,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hb)] with z hz
  rintro ⟨hpos,hle⟩
  have h := hz hpos (W z).im hle
  rw [re_add_im,show u*W z = z by dsimp [W]; field_simp] at h
  have hmax : ‖z‖ ≤ 2*(W z).re := by
    rw [← hW z]
    have hn := norm_le_abs_re_add_abs_im (W z)
    change |(W z).im| ≤ (W z).re at hle
    rw [abs_of_pos hpos] at hn
    linarith
  have hh := pow_le_pow_left₀ (norm_nonneg z) hmax n
  rw [mul_pow] at hh
  calc
    c/2^n*‖z‖^n ≤ c/2^n*((2:ℝ)^n*(W z).re^n) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = c*(W z).re^n := by field_simp; ring
    _ ≤ _ := h

private theorem four_front (z : ℂ) (hz : z ≠ 0) :
    front z ∨ front (-z) ∨ front ((-I)*z) ∨ front (I*z) := by
  have hn : 0 < |z.re| ∨ 0 < |z.im| := by
    by_contra! h
    exact hz (Complex.ext (abs_nonpos_iff.mp h.1) (abs_nonpos_iff.mp h.2))
  simp only [front,neg_re,neg_im,abs_neg,neg_mul,I_mul_re,I_mul_im,neg_neg]
  rcases le_total |z.im| |z.re| with h | h
  · by_cases h' : 0 ≤ z.re
    · left; rw [abs_of_nonneg h'] at *; exact ⟨by rcases hn with h1|h2 <;> linarith,h⟩
    · right; left; rw [abs_of_neg (lt_of_not_ge h')] at h; exact ⟨by linarith,h⟩
  · by_cases h' : 0 ≤ z.im
    · right; right; left; rw [abs_of_nonneg h'] at *; exact ⟨by rcases hn with h1|h2 <;> linarith,h⟩
    · right; right; right; rw [abs_of_neg (lt_of_not_ge h')] at h; exact ⟨by linarith,h⟩

/-- Four right-facing estimates, after quarter turns, give one radial power
lower bound on a full neighborhood including zero. -/
theorem powerLower_of_four_cones {f : ℂ → ℂ} (h0 : ConePowerLower f)
    (h1 : ConePowerLower (fun z => f (-z))) (h2 : ConePowerLower (fun z => f (I*z)))
    (h3 : ConePowerLower (fun z => f ((-I)*z))) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ z in 𝓝 0, c*‖z‖^n ≤ ‖f z‖ := by
  obtain ⟨n0,c0,hc0,hs0⟩ := sectorBound (f := f) 1 (by simp) (by simpa using h0)
  obtain ⟨n1,c1,hc1,hs1⟩ := sectorBound (f := f) (-1) (by simp) (by simpa using h1)
  obtain ⟨n2,c2,hc2,hs2⟩ := sectorBound (f := f) I (by simp) h2
  obtain ⟨n3,c3,hc3,hs3⟩ := sectorBound (f := f) (-I) (by simp) h3
  let n := n0+n1+n2+n3+1
  let c := min (min c0 c1) (min c2 c3)
  have hc : 0 < c := lt_min (lt_min hc0 hc1) (lt_min hc2 hc3)
  refine ⟨n,c,hc,?_⟩
  filter_upwards [hs0,hs1,hs2,hs3,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)]
    with z hz0 hz1 hz2 hz3 hz
  by_cases he : z = 0
  · subst z; simp [n]
  have hzsmall : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa using hz).le
  have finish (k : ℕ) (d : ℝ) (hk : k ≤ n) (hd : c ≤ d) (h : d*‖z‖^k ≤ ‖f z‖) : c*‖z‖^n ≤ ‖f z‖ :=
    (mul_le_mul hd (pow_le_pow_of_le_one (norm_nonneg _) hzsmall hk) (by positivity) (hc.le.trans hd)).trans h
  rcases four_front z he with h|h|h|h
  · exact finish n0 c0 (by dsimp [n]; omega) ((min_le_left _ _).trans (min_le_left _ _)) (hz0 (by simpa using h))
  · exact finish n1 c1 (by dsimp [n]; omega) ((min_le_left _ _).trans (min_le_right _ _)) (hz1 (by simpa using h))
  · exact finish n2 c2 (by dsimp [n]; omega) ((min_le_right _ _).trans (min_le_left _ _)) (hz2 (by simpa using h))
  · exact finish n3 c3 (by dsimp [n]; omega) ((min_le_right _ _).trans (min_le_right _ _)) (hz3 (by simpa using h))

end MixedLoewner.Analytic
