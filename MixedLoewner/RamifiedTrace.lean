import MixedLoewner.TraceRecursion

/-!
# Formal ramified characteristic derivatives

For a series `x^E ∑ₙ uₙ x^(n/e)` and a multiplier `h(x) = ∑ₙ hₙ x^(n/e)`
with `h₀ = 1`, applying `h(x) d/dx` gives a series of weight `E-1` by the
ordinary derivative and Cauchy product rules. Iterating that explicit
coefficient operation supplies the lower triangular system of the mixed
characteristic trace problem. The formal existence and uniqueness statement
here does not require convergence.
-/

open MixedLoewner.Moments MixedLoewner.Interpolation MixedLoewner.TraceRecursion
open scoped BigOperators

namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Coefficients after `s` applications of `h(x) d/dx`, at base weight `E - s`. -/
def iterated (e : ℕ) (E : ℝ) (h u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => u
  | s+1 => fun n => ∑ j ∈ Finset.range (n+1),
      h (n-j) * (E + (j : ℝ) / e - s) * iterated e E h u s j

/-- The exact effect of replacing the coefficient at `n` while keeping its
predecessors fixed. Later input coefficients are unrestricted. -/
theorem difference_of_prefix_eq (e : ℕ) (E : ℝ) (h u v : ℕ → ℝ)
    (h₀ : h 0 = 1) (s n : ℕ) (hp : ∀ j < n, u j = v j) :
    iterated e E h u s n - iterated e E h v s n =
      fallingFactor (E+(n : ℝ)/e) s * (u n - v n) := by
  induction s generalizing n with
  | zero => simp [iterated, fallingFactor]
  | succ s ih =>
    have lower : ∀ j < n, iterated e E h u s j = iterated e E h v s j := by
      intro j hj
      have hh := ih j (fun k hk => hp k (hk.trans hj))
      rw [hp j hj, sub_self, mul_zero, sub_eq_zero] at hh
      exact hh
    have sums : (∑ j ∈ Finset.range n,
        h (n-j) * (E+(j : ℝ)/e-s) * iterated e E h u s j) =
        ∑ j ∈ Finset.range n, h (n-j) * (E+(j : ℝ)/e-s) * iterated e E h v s j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [lower j (Finset.mem_range.mp hj)]
    simp only [iterated, Finset.sum_range_succ]
    rw [sums,
      Nat.sub_self, h₀, one_mul, add_sub_add_left_eq_sub, ← mul_sub, ih n hp]
    simp only [fallingFactor, Finset.prod_range_succ]
    ring

/-- Initial segment of a vector of coefficient data, extended by zero. -/
def initialSegment {V : Type*} [Zero V] {n : ℕ} (u : Fin n → V) (j : ℕ) : V :=
  if h : j < n then u ⟨j, h⟩ else 0

/-- Actual trace equations, one row per derivative order and direction. -/
def trace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (order : Fin d → ℕ)
    (e : ℕ) (E : ℝ) (h : Fin d → ℕ → ℝ) (u : ℕ → Fin d → ℝ) (n : ℕ) (row : Fin d) : ℝ :=
  ∑ i, M row i * iterated e E (h i) (fun j => u j i) (order row) n

theorem split_current {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (order : Fin d → ℕ)
    (e : ℕ) (E : ℝ) (h : Fin d → ℕ → ℝ) (h₀ : ∀ i, h i 0 = 1)
    (u : ℕ → Fin d → ℝ) (n : ℕ) (row : Fin d) :
    trace M order e E h u n row =
      fallingFactor (E+(n : ℝ)/e) (order row) * M.mulVec (u n) row +
        trace M order e E h (initialSegment (fun j : Fin n => u j)) n row := by
  let v := initialSegment (fun j : Fin n => u j)
  have hd (i : Fin d) : iterated e E (h i) (fun j => u j i) (order row) n =
      fallingFactor (E+(n : ℝ)/e) (order row) * u n i +
      iterated e E (h i) (fun j => v j i) (order row) n := by
    have hp (j : ℕ) (hj : j < n) : u j i = v j i := by simp [v, initialSegment, hj]
    have hh := difference_of_prefix_eq e E (h i) (fun j => u j i)
      (fun j => v j i) (h₀ i) (order row) n hp
    have hz : v n i = 0 := by simp [v, initialSegment]
    simp only [hz, sub_zero] at hh
    exact sub_eq_iff_eq_add.mp hh
  change _ = _ + trace M order e E h v n row
  simp only [trace, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i]
  ring

/-- The actual mixed rows on a ramification grid have exactly one formal
solution for every sequence of prescribed traces. At every order and on each
direction, the multiplier may have arbitrary higher coefficients. -/
theorem unique_mixed_trace {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (order : Fin d → ℕ) (E : ℝ) (ho : ∀ i, (order i : ℝ) ≤ E)
    (h : Fin d → ℕ → ℝ) (h₀ : ∀ i, h i 0 = 1) (data : ℕ → Fin d → ℝ) :
    ∃! u : ℕ → Fin d → ℝ, ∀ n, trace (characteristicMatrix v weights r) order e E h u n =
      data n := by
  let M := characteristicMatrix v weights r
  let forward := fun (n : ℕ) (y : Fin d → ℝ) (i : Fin d) =>
    fallingFactor (E+(n : ℝ)/e) (order i) * M.mulVec y i
  have hforward (n : ℕ) : Function.Bijective (forward n) := by
    apply scaledIndicial_bijective hr v weights hv hw (E+(n : ℝ)/e) order
    intro i
    have hepos : 0 < (e : ℝ) := by exact_mod_cast he
    exact le_trans (ho i) (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hepos.le))
  let rhs := fun (n : ℕ) (hist : Fin n → (Fin d → ℝ)) =>
    data n - trace M order e E h (initialSegment hist) n
  have hiff (u : ℕ → Fin d → ℝ) :
      (∀ n, trace M order e E h u n = data n) ↔
        ∀ n, forward n (u n) = rhs n (fun j => u j) := by
    constructor
    · intro ht n
      funext i
      have hh := congrFun (ht n) i
      rw [split_current M order e E h h₀ u n i] at hh
      exact eq_sub_iff_add_eq.mpr hh
    · intro hf n
      funext i
      rw [split_current M order e E h h₀ u n i]
      exact eq_sub_iff_add_eq.mp (congrFun (hf n) i)
  obtain ⟨u, hu, unique⟩ := unique_formal_coefficients forward hforward rhs
  exact ⟨u, (hiff u).mpr hu, fun w hw => unique w ((hiff w).mp hw)⟩

end
end MixedLoewner.RamifiedTrace
