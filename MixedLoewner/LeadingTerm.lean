import MixedLoewner.CircleModes
import MixedLoewner.Perturbation
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Index near a nondegenerate two-mode leading term

We allow an arbitrary continuous germ with a genuine little-o remainder,
in both orientations. The order-one corollary applies to an invertible
real-linear first term. -/

noncomputable section
open Complex Filter Asymptotics
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- A pair of opposite homogeneous modes with independent coefficients. -/
def leadingModes (A B : ℂ) (k : ℕ) (z : ℂ) : ℂ := A*z^k + B*(conj z)^k

theorem leadingModes_lower (A B : ℂ) (k : ℕ) (z : ℂ) :
    |‖A‖ - ‖B‖| * ‖z‖^k ≤ ‖leadingModes A B k z‖ := by
  have h := abs_norm_sub_norm_le (A*z^k) (-(B*(conj z)^k))
  simpa only [norm_mul, norm_pow, norm_neg, norm_conj, ← sub_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg z) k), sub_neg_eq_add, leadingModes] using h

theorem leadingModes_pos_index {A B : ℂ} (h : ‖B‖ < ‖A‖) (k : ℕ) :
    HasLocalIndex (leadingModes A B k) (k : ℤ) := by
  have hA : A ≠ 0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt h)
  have hratio : ‖B/A‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hA)]
    exact h
  have hf : leadingModes A B k = twoMode A (B/A) k := by
    funext z
    simp only [leadingModes, twoMode]
    field_simp
    ring
  rw [hf]
  exact twoMode_hasLocalIndex _ _ hA hratio k

theorem leadingModes_neg_index {A B : ℂ} (h : ‖A‖ < ‖B‖) (k : ℕ) :
    HasLocalIndex (leadingModes A B k) (-(k : ℤ)) := by
  have h' : ‖conj A‖ < ‖conj B‖ := by simpa using h
  have hf : (fun z => conj (leadingModes (conj B) (conj A) k z)) =
      leadingModes A B k := by
    funext z
    simp [leadingModes, add_comm]
  rw [← hf]
  exact localIndex_conj (leadingModes_pos_index h' k)

/-- A genuine asymptotic error yields the relative closeness needed for winding stability. -/
theorem closeOutput_of_twoMode_littleO {A B : ℂ} (hne : ‖A‖ ≠ ‖B‖)
    (k : ℕ) {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hrem : (fun z => g z - leadingModes A B k z) =o[𝓝 0] (fun z : ℂ => z^k)) :
    CloseOutput (leadingModes A B k) g := by
  let δ := |‖A‖ - ‖B‖|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hbound : ∀ᶠ z : ℂ in 𝓝 0, ‖g z - leadingModes A B k z‖ ≤ δ/2 * ‖z‖^k := by
    simpa only [norm_pow] using hrem.bound (half_pos hδ)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp (hg.and hbound)
  refine ⟨R,hR,fun z hz hzR => ?_⟩
  obtain ⟨hgz,he⟩ := hball (by simpa using hzR : dist z 0 < R)
  refine ⟨((continuous_const.mul (continuous_id.pow k)).add
      (continuous_const.mul (Complex.continuous_conj.pow k))).continuousAt, hgz, ?_⟩
  exact (he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) (pow_pos hz k))).trans_le
    (leadingModes_lower A B k z)

/-- An actual continuous germ with a two-mode leading term is assigned the signed order. -/
theorem localIndex_of_leadingModes {A B : ℂ} (hne : ‖A‖ ≠ ‖B‖)
    (k : ℕ) {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hrem : (fun z => g z - leadingModes A B k z) =o[𝓝 0] (fun z : ℂ => z^k)) :
    HasLocalIndex g (if ‖B‖ < ‖A‖ then (k : ℤ) else -(k : ℤ)) := by
  apply (hasLocalIndex_iff_of_close (closeOutput_of_twoMode_littleO hne k hg hrem)).mp
  split_ifs with h
  · exact leadingModes_pos_index h k
  · exact leadingModes_neg_index (lt_of_le_of_ne (le_of_not_gt h) hne) k

/-- The nondegenerate first-order case of the mixed bound for arbitrary positive
operator order, allowing nonhomogeneous remainders in the actual output. -/
theorem mixed_bound_of_nonsingular_leading {u : ℂ → ℝ} (bs : List ℂ) (hb : bs ≠ [])
    {A B : ℂ} (hne : ‖A‖ ≠ ‖B‖)
    (hc : ∀ᶠ z in 𝓝 0, ContinuousAt (mixed bs (asComplex u)) z)
    (he : (fun z => mixed bs (asComplex u) z - (A*z+B*conj z)) =o[𝓝 0] (fun z : ℂ => z)) :
    ∃ j : ℤ, HasLocalIndex (mixed bs (asComplex u)) j ∧ -(bs.length : ℤ) ≤ j := by
  have hh : (fun z => mixed bs (asComplex u) z - leadingModes A B 1 z)
      =o[𝓝 0] (fun z : ℂ => z^1) := by simpa [leadingModes] using he
  refine ⟨_,localIndex_of_leadingModes hne 1 hc hh,?_⟩
  have hlen : 0 < bs.length := List.length_pos_iff.mpr hb
  split_ifs <;> omega

/-- Every mixed operator preserves real analyticity. -/
theorem mixed_analyticAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℝ f x) (bs : List ℂ) :
    AnalyticAt ℝ (mixed bs f) x := by
  induction bs with
  | nil => exact hf
  | cons β bs ih =>
    let F := mixed bs f
    have he (w : ℂ) : AnalyticAt ℝ (fun z => fderiv ℝ F z w) x :=
      ((ContinuousLinearMap.apply ℝ ℂ w).analyticAt _).comp ih.fderiv
    have hI : AnalyticAt ℝ (fun z => I * fderiv ℝ F z I) x := analyticAt_const.mul (he I)
    have hdz : AnalyticAt ℝ (dz F) x := ((he 1).sub hI).div analyticAt_const (by norm_num)
    have hdb : AnalyticAt ℝ (dbar F) x := ((he 1).add hI).div analyticAt_const (by norm_num)
    exact hdz.add (analyticAt_const.mul hdb)

/-- Decompose the real differential into its two complex modes. -/
theorem fderiv_wirtinger (f : ℂ → ℂ) (x z : ℂ) :
    fderiv ℝ f x z = dz f x * z + dbar f x * conj z := by
  let L := fderiv ℝ f x
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  have hL : L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
    calc
      L z = L (z.re • (1 : ℂ) + z.im • I) := congrArg L hz.symm
      _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  change L z = ((L 1 - I * L I)/2)*z + ((L 1 + I * L I)/2)*(conj z)
  rw [hL]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

/-- At a nonsingular zero of the actual analytic mixed output, the claimed
index bound holds at every positive order. -/
theorem analytic_mixed_bound_of_nonsingular_zero {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (bs : List ℂ) (hb : bs ≠ []) (hz : mixed bs (asComplex u) 0 = 0)
    (hn : ‖dz (mixed bs (asComplex u)) 0‖ ≠ ‖dbar (mixed bs (asComplex u)) 0‖) :
    ∃ j : ℤ, HasLocalIndex (mixed bs (asComplex u)) j ∧ -(bs.length : ℤ) ≤ j := by
  let F := mixed bs (asComplex u)
  have huC : AnalyticAt ℝ (asComplex u) 0 := (Complex.ofRealCLM.analyticAt _).comp hu
  have hF : AnalyticAt ℝ F 0 := mixed_analyticAt huC bs
  have he := hasFDerivAt_iff_isLittleO_nhds_zero.mp hF.differentiableAt.hasFDerivAt
  have hlin : (fun z => F z - (dz F 0 * z + dbar F 0 * conj z)) =o[𝓝 0] (fun z : ℂ => z) := by
    simpa only [zero_add, show F 0 = 0 from hz, sub_zero, fderiv_wirtinger F 0] using he
  exact mixed_bound_of_nonsingular_leading bs hb hn hF.eventually_continuousAt hlin

end MixedLoewner.Analytic
