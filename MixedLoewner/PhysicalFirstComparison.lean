import MixedLoewner.PhysicalCrossings
import MixedLoewner.PhasePassages
import MixedLoewner.VariationZeros

/-! # The first two nonprimitive F1 comparisons for actual fields

In the strict case sample alternate imaginary half-axes at successive
descending half-integer argument levels. In the tied case take the first
descending passages of integer levels. There the derivative residual has
strictly alternating signs, including at tangencies. These samples count
actual real zeros of the companion or its derivative residual.
-/
noncomputable section
open Complex Set Real Filter
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

private theorem sampling_bound {v W q : ℝ → ℝ} {l r σ : ℝ} {k missing : ℕ} {D : ℤ}
    (hc : ContinuousOn W (Icc l r)) (cap : ZeroCap W l r k) (hn : W r ≠ 0)
    (inc : StrictMono q)
    (hit : ∀ i : ℕ, (i:ℤ)+missing < D → ∃ t ∈ Ioo l r, v t = q i ∧
      (∀ y ∈ Ico l t, q i < v y) ∧ 0 < (σ * (-1:ℝ)^i)*W t) :
    D ≤ (k:ℤ)+missing+1 ∧ (D=(k:ℤ)+missing+1 → 0 < σ*W r) := by
  have bounds (n : ℕ) (hh : (n:ℤ)+missing < D) : n ≤ k ∧ (n=k → 0 < σ*W r) := by
    have H (i : Fin (n+1)) := hit i (by have := i.isLt; omega)
    choose t hm he hb hs using H
    apply signed_samples_bound hc cap t _ hm hs hn
    intro i j hij
    apply passage_order (hm i).1.le (he i) (he j) (inc (by exact_mod_cast hij)) (hb j)
  constructor
  · by_contra! hh
    have h := (bounds (k+1) (by omega)).1
    omega
  · intro he
    exact (bounds k (by omega)).2 rfl

private theorem base_data {f v l r D} (lift : Lift f v l r) (hl : l ≤ r) (hl0 : (f l).re ≠ 0)
    (hr0 : (f r).re ≠ 0) (segments : Segments f l r D) :
    D = turn (v l)-turn (v r) ∧
    ((turn (v l):ℝ)-1/2)*π < v l ∧ v r < ((turn (v r):ℝ)+1/2)*π ∧
    0 < (-1:ℝ)^turn (v r)*(f r).re := by
  have left := lift_components lift (left_mem_Icc.mpr hl)
  have right := lift_components lift (right_mem_Icc.mpr hl)
  have hlcos : Real.cos (v l) ≠ 0 := by intro h; simp [h] at left; exact hl0 left.1
  have hrcos : Real.cos (v r) ≠ 0 := by intro h; simp [h] at right; exact hr0 right.1
  obtain ⟨_,hR,he⟩ := turn_sector hrcos
  refine ⟨segments.count lift,(turn_sector hlcos).1,hR,?_⟩
  rw [right.1,←mul_left_comm]
  exact mul_pos (norm_pos_iff.mpr (lift.phase r (right_mem_Icc.mpr hl)).1) he

theorem strict_physical_comparison {f : ℝ → ℂ} {l r : ℝ} (S : Finset ℝ) (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Icc l r, f x ≠ 0)
    (hl0 : (f l).re ≠ 0) (hr0 : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0) {k : ℕ}
    (cap : ZeroCap (fun x => (f x).im) l r k) (ext : (f r).im ≠ 0) :
    let D := ∑ x ∈ S, crossingCharge f x
    D ≤ (k:ℤ)+1 ∧ (D=(k:ℤ)+1 → 0 < (f r).re*(f r).im) := by
  obtain ⟨v,hv⟩ := interval_argument hl hc hn
  let D := ∑ x ∈ S, crossingCharge f x
  have seg := segments_of_finite_zeros f S hl hc hn hl0 hr0 hs
  obtain ⟨hD,left,right,sg⟩ := base_data hv hl hl0 hr0 seg
  let b := turn (v r)
  let σ := (-1:ℝ)^b
  let q (i : ℝ) := ((b:ℝ)+i+1/2)*π
  have hq : StrictMono q := fun i j hij => mul_lt_mul_of_pos_right (by linarith) pi_pos
  have hit (i : ℕ) (hi : (i:ℤ)+(0:ℕ)<D) :
      ∃ t ∈ Ioo l r, v t = q i ∧ (∀ y ∈ Ico l t, q i < v y) ∧
        0 < (σ*(-1:ℝ)^i)*(f t).im := by
    have h1 : (b:ℤ)+(i:ℤ)+1 ≤ turn (v l) := by change _ < _ at hi; dsimp [b,D] at *; omega
    have h1' : (b:ℝ)+(i:ℝ)+1 ≤ (turn (v l):ℝ) := by exact_mod_cast h1
    have bot : v r < q i := right.trans_le (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) i]) pi_pos.le)
    have top : q i < v l := (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ)+(i:ℝ)+1/2 ≤ (turn (v l):ℝ)-1/2) pi_pos.le).trans_lt left
    obtain ⟨t,ht,he,hb⟩ := first_passage hl hv.cont bot top
    refine ⟨t,ht,he,hb,?_⟩
    let j := b+(i:ℤ)
    have he' : v t = π/2+(j:ℝ)*π := by rw [he]; dsimp [q,j]; push_cast; ring
    have hj : (-1:ℝ)^j = σ*(-1:ℝ)^i := by simp [j,σ,zpow_add₀]
    have him := (lift_components hv ⟨ht.1.le,ht.2.le⟩).2
    rw [him,he',Real.sin_add_int_mul_pi,Real.sin_pi_div_two,mul_one,←hj]
    have hn' := norm_pos_iff.mpr (hn t ⟨ht.1.le,ht.2.le⟩)
    nlinarith [mul_pos hn' (sq_pos_of_ne_zero (zpow_ne_zero j (by norm_num : (-1:ℝ)≠0)))]
  have res := sampling_bound (missing:=0) (D:=D) (Complex.continuous_im.comp_continuousOn hc) cap ext hq hit
  simp only [Nat.cast_zero,add_zero] at res
  refine ⟨res.1,fun e => ?_⟩
  have eh : 0 < σ*(f r).im := res.2 e
  change 0 < σ*(f r).re at sg
  rcases mul_pos_iff.mp sg with ⟨h,h'⟩|⟨h,h'⟩
  · exact mul_pos h' ((mul_pos_iff_of_pos_left h).mp eh)
  · exact mul_pos_of_neg_of_neg h' (by rcases mul_pos_iff.mp eh with a|a <;> linarith [a.1,a.2])

/-- Tied comparison with E=Z′−aH. The analytic zero cap is for the genuine
derivative residual. The conclusion includes the sharp equality sign. -/
theorem tied_physical_comparison {f : ℝ → ℂ} {l r : ℝ} (S : Finset ℝ) (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hn : ∀ x ∈ Icc l r, f x ≠ 0)
    (hl0 : (f l).re ≠ 0) (hr0 : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0) {k : ℕ}
    {a : ℝ} (ha : 0<a) (hd : ∀ t ∈ Ioo l r, DifferentiableAt ℝ (fun x => (f x).im) t)
    (E : ℝ → ℝ) (hE : ∀ t ∈ Ioo l r, E t = deriv (fun x => (f x).im) t-a*(f t).re)
    (cE : ContinuousOn E (Icc l r)) (cap : ZeroCap E l r k) (ext : E r ≠ 0) :
    let D := ∑ x ∈ S, crossingCharge f x
    D ≤ (k:ℤ)+2 ∧ (D=(k:ℤ)+2 → 0 < (f r).re*E r) := by
  obtain ⟨v,hv⟩ := interval_argument hl hc hn
  let D := ∑ x ∈ S, crossingCharge f x
  have seg := segments_of_finite_zeros f S hl hc hn hl0 hr0 hs
  obtain ⟨hD,left,right,sg⟩ := base_data hv hl hl0 hr0 seg
  let b := turn (v r)
  let σ := (-1:ℝ)^b
  let q (i : ℝ) := ((b:ℝ)+i+1)*π
  have hq : StrictMono q := fun i j hij => mul_lt_mul_of_pos_right (by linarith) pi_pos
  have hit (i : ℕ) (hi : (i:ℤ)+(1:ℕ)<D) :
      ∃ t ∈ Ioo l r, v t = q i ∧ (∀ y ∈ Ico l t, q i < v y) ∧ 0 < (σ*(-1:ℝ)^i)*E t := by
    have h1 : (b:ℤ)+(i:ℤ)+2 ≤ turn (v l) := by dsimp [b,D] at *; omega
    have h1' : (b:ℝ)+(i:ℝ)+2 ≤ (turn (v l):ℝ) := by exact_mod_cast h1
    have bot : v r < q i := right.trans_le (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) i]) pi_pos.le)
    have top : q i < v l := (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ)+(i:ℝ)+1 ≤ (turn (v l):ℝ)-1/2) pi_pos.le).trans_lt left
    obtain ⟨t,ht,he,hb⟩ := first_passage hl hv.cont bot top
    let j := b+(i:ℤ)+1
    have qj : q i = (j:ℝ)*π := by simp [q,j]
    obtain hres := first_integer_residual hv ha ht j (he.trans qj) (qj ▸ hb) (hd t ht)
    have hj : (-1:ℝ)^j = -(σ*(-1:ℝ)^i) := by simp [j,σ,zpow_add₀]
    rw [hj,←hE t ht,neg_mul,neg_lt_zero] at hres
    exact ⟨t,ht,he,hb,hres⟩
  have res := sampling_bound (missing:=1) (D:=D) cE cap ext hq hit
  refine ⟨by omega,fun he => ?_⟩
  have eh : 0 < σ*E r := res.2 (by omega)
  change 0 < σ*(f r).re at sg
  rcases mul_pos_iff.mp sg with ⟨h,h'⟩|⟨h,h'⟩
  · exact mul_pos h' ((mul_pos_iff_of_pos_left h).mp eh)
  · exact mul_pos_of_neg_of_neg h' (by rcases mul_pos_iff.mp eh with z|z <;> linarith [z.1,z.2])

end MixedLoewner.Crossings
