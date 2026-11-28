import MixedLoewner.TraceMatrixBound
import MixedLoewner.TraceRadius

/-!
# Convergence of the formal ramified mixed trace inverse

A single small radius makes the strictly lower part of the normalized mixed
system a contraction in the weighted coefficient norm. Therefore every
geometrically bounded set of trace data and multiplier coefficients produces a
unique formal solution that converges absolutely at a positive radius.
-/

open MixedLoewner.Moments MixedLoewner.Interpolation
open scoped BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem falling_one_le {w : ℝ} {s : ℕ} (hw : (s : ℝ) ≤ w) : 1 ≤ fallingFactor w s := by
  have hh := fallingFactor_ratio_le_one (w := w) (W := w) (j := 0) (s := s)
    (Nat.zero_le _) hw le_rfl
  have hz : fallingFactor w 0 = 1 := by simp [fallingFactor]
  rwa [hz, abs_one, div_le_one (fallingFactor_pos hw)] at hh

/-- Estimate on the formal solution at a radius making the lower terms small. -/
theorem solution_weighted_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hm : IsUnit M)
    (order : Fin d → ℕ) (S e : ℕ) (E : ℝ) (h : Fin d → ℕ → ℝ)
    (u data : ℕ → Fin d → ℝ) (solve : ∀ n, trace M order e E h u n = data n)
    (horder : ∀ i, order i ≤ S) (hsE : ∀ i, (order i : ℝ) ≤ E)
    {t δ D : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (h₀ : ∀ i, h i 0 = 1) (tail : ∀ i, TailBound (h i) t δ)
    (small : (matrixMass M⁻¹ * matrixMass M) * ((1+δ)^S-1) ≤ 1/2)
    (forcing : ∀ n i, |data n i| * t^n ≤ D) :
    ∀ n i, |u n i| * t^n ≤ 2 * matrixMass M⁻¹ * D := by
  let B := matrixMass M⁻¹
  let C := 2 * B * D
  let ε := (1+δ)^S - 1
  have hB : 0 ≤ B := matrixMass_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hε : 0 ≤ ε := sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1+δ))
  have hM := matrixMass_nonneg M
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let v := initialSegment (fun j : Fin n => u j)
    have hv (j : ℕ) (hj : j ≤ n) (i : Fin d) : |v j i| * t^j ≤ C := by
      rcases lt_or_eq_of_le hj with hlt | rfl
      · simpa [v, initialSegment, hlt] using ih j hlt i
      · simpa [v, initialSegment] using hC
    have hvzero (i : Fin d) : v n i = 0 := by simp [v, initialSegment]
    have next (i : Fin d) : |M.mulVec (u n) i| * t^n ≤ D + matrixMass M * C * ε := by
      let P := fallingFactor (E+(n : ℝ)/e) (order i)
      have hw := (hsE i).trans (le_add_of_nonneg_right
        (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg e)))
      have hp : 0 < P := fallingFactor_pos hw
      have dataBound : |data n i| * t^n / P ≤ D :=
        (div_le_iff₀ hp).mpr ((forcing n i).trans (le_mul_of_one_le_right hD (falling_one_le hw)))
      let z := trace M order e E h v n i
      have previous : |z| * t^n / P ≤ matrixMass M * C * ε :=
        mass_trace_bound M order e E h v ht hδ hC h₀ tail S n horder hsE hv hvzero i
      have equation : M.mulVec (u n) i = (data n i - z) / P := by
        apply (eq_div_iff hp.ne').mpr
        have hh := congrFun (solve n) i
        rw [split_current M order e E h h₀ u n i] at hh
        change P * M.mulVec (u n) i + z = data n i at hh
        rw [mul_comm]
        exact eq_sub_iff_add_eq.mpr hh
      rw [equation, abs_div, abs_of_pos hp]
      calc
        _ = |data n i - z| * t^n / P := by ring
        _ ≤ (|data n i| + |z|) * t^n / P := by
          apply div_le_div_of_nonneg_right _ hp.le
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg ht _)
        _ = |data n i| * t^n / P + |z| * t^n / P := by ring
        _ ≤ _ := add_le_add dataBound previous
    intro i
    apply (mass_inverse_bound M hm (u n) n ht
      (add_nonneg hD (mul_nonneg (mul_nonneg hM hC) hε)) next i).trans
    change B * (D + matrixMass M * C * ε) ≤ C
    have hc := mul_le_mul_of_nonneg_right small hC
    change B * matrixMass M * ε * C ≤ (1/2) * C at hc
    calc
      _ = B*D + B*matrixMass M*ε*C := by ring
      _ ≤ B*D + (1/2)*C := add_le_add_left hc _
      _ = _ := by dsimp [C]; ring

private theorem termwise_summable {u : ℕ → ℝ} {t B : ℝ} (ht : 0 < t)
    (h : ∀ n, |u n| * t^n ≤ B) : Summable (fun n : ℕ => |u n| * (t/2)^n) := by
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left B
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)) _ hg
  intro n
  calc
    _ = (|u n| * t^n) * (1/2 : ℝ)^n := by rw [show t/2 = t*(1/2) by ring, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h n) (by positivity)

/-- Geometric coefficient bounds on the prescribed ramified traces and the
unit characteristic multipliers imply absolute convergence of the unique
coefficient solution on a common positive radius. -/
theorem convergent_mixed_trace {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (order : Fin d → ℕ) (S : ℕ) (horder : ∀ i, order i ≤ S)
    (E : ℝ) (hsE : ∀ i, (order i : ℝ) ≤ E)
    (h : Fin d → ℕ → ℝ) (h₀ : ∀ i, h i 0 = 1) (data : ℕ → Fin d → ℝ)
    {A R D : ℝ} (hA : 0 < A) (hR : 0 < R) (hD : 0 ≤ D)
    (multiplier : ∀ i n, |h i n| ≤ A*R^n) (datum : ∀ n i, |data n i| ≤ D*R^n) :
    ∃! u : ℕ → Fin d → ℝ,
      (∀ n, trace (characteristicMatrix v weights r) order e E h u n = data n) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, Summable (fun n : ℕ => |u n i| * ρ^n) := by
  let M := characteristicMatrix v weights r
  have hm : IsUnit M := characteristicMatrix_isUnit hr v weights hv hw
  obtain ⟨u, solve, unique⟩ := unique_mixed_trace hr he v weights hv hw order E hsE h h₀ data
  obtain ⟨t, δ, ht, hδ, hRt, tail, small⟩ :=
    exists_small_radius h hA hR (matrixMass M⁻¹ * matrixMass M) S multiplier
  have forcing (n : ℕ) (i : Fin d) : |data n i| * t^n ≤ D := by
    calc
      _ ≤ (D*R^n)*t^n := mul_le_mul_of_nonneg_right (datum n i) (pow_nonneg ht.le n)
      _ = D*(R*t)^n := by rw [mul_pow]; ring
      _ ≤ D := mul_le_of_le_one_right hD (pow_le_one₀ (mul_nonneg hR.le ht.le) hRt)
  have bound := solution_weighted_bound M hm order S e E h u data solve horder hsE ht.le hδ hD
    h₀ tail small forcing
  exact ⟨u, ⟨solve, t/2, half_pos ht, fun i => termwise_summable ht (fun n => bound n i)⟩,
    fun w ⟨sol, _⟩ => unique w sol⟩

end
end MixedLoewner.RamifiedTrace
