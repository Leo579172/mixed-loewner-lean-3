import MixedLoewner.ShiftedWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! An exact signed crossing identity on an actual complex path. On a segment
avoiding the imaginary axis the half-turn counter is constant. On a segment
lying above or below the real axis, its change is computed from the endpoint
signs. These statements use the continuous argument of the field. -/
noncomputable section
open Complex Set Real
namespace MixedLoewner.Crossings

private def turns (v : ℝ) : ℤ := ⌊v/π + 1/2⌋

private theorem floor_same {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn u (Icc a b)) (hn : ∀ t ∈ Icc a b, ∀ i : ℤ, u t ≠ i) :
    ⌊u a⌋ = ⌊u b⌋ := by
  rcases lt_trichotomy ⌊u a⌋ ⌊u b⌋ with h | h | h
  · have h1 := Int.lt_floor_add_one (u a)
    have h2 : (⌊u a⌋:ℝ)+1 ≤ (⌊u b⌋:ℝ) := by exact_mod_cast h
    obtain ⟨t, ht, hv⟩ := intermediate_value_Icc hab hc ⟨h1.le,h2.trans (Int.floor_le _)⟩
    exact False.elim (hn t ht (⌊u a⌋+1) (by simpa using hv))
  · exact h
  · have h1 := Int.lt_floor_add_one (u b)
    have h2 : (⌊u b⌋:ℝ)+1 ≤ (⌊u a⌋:ℝ) := by exact_mod_cast h
    obtain ⟨t, ht, hv⟩ := intermediate_value_Icc' hab hc ⟨h1.le,h2.trans (Int.floor_le _)⟩
    exact False.elim (hn t ht (⌊u b⌋+1) (by simpa using hv))

private theorem turns_vertical {v : ℝ} (hs : Real.sin v ≠ 0) (hc : Real.cos v ≠ 0) :
    turns v = ⌊v/π⌋ + (if Real.cos v * Real.sin v < 0 then 1 else 0) := by
  let n := ⌊v/π⌋
  let x := v-(n:ℝ)*π
  have hv : v = x+(n:ℝ)*π := by simp [x]
  have hlim := Int.floor_le (v/π)
  have hhigh := Int.lt_floor_add_one (v/π)
  change (n:ℝ) ≤ v/π at hlim
  change v/π < (n:ℝ)+1 at hhigh
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((le_div_iff₀ pi_pos).mp hlim)
  have hxp : x < π := by dsimp [x]; linarith [(div_lt_iff₀ pi_pos).mp hhigh]
  have vs : Real.sin v = (-1:ℝ)^n * Real.sin x := hv ▸ Real.sin_add_int_mul_pi x n
  have vc : Real.cos v = (-1:ℝ)^n * Real.cos x := hv ▸ Real.cos_add_int_mul_pi x n
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (fun he => hs (by rw [vs,←he]; simp))
  have sn := Real.sin_pos_of_pos_of_lt_pi hxpos hxp
  have coef : 0 < ((-1:ℝ)^n)^2 := sq_pos_of_ne_zero (zpow_ne_zero _ (by norm_num))
  have hmul : Real.cos v * Real.sin v = ((-1:ℝ)^n)^2 * (Real.cos x * Real.sin x) := by
    rw [vc,vs]; ring
  rcases lt_trichotomy x (π/2) with h | h | h
  · have cp := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],h⟩)
    rw [if_neg (not_lt_of_ge (by rw [hmul]; positivity)),add_zero]
    apply Int.floor_eq_iff.mpr
    constructor
    · linarith
    · have hvsmall : v < ((n:ℝ)+1/2)*π := by dsimp [x] at h; linarith
      linarith [(div_lt_iff₀ pi_pos).mpr hvsmall]
  · exact False.elim (hc (by rw [vc,h,Real.cos_pi_div_two,mul_zero]))
  · have cn := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos])
    rw [if_pos (by rw [hmul]; exact mul_neg_of_pos_of_neg coef (mul_neg_of_neg_of_pos cn sn))]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · have hvlarge : ((n:ℝ)+1/2)*π < v := by dsimp [x] at h; linarith
      linarith [(lt_div_iff₀ pi_pos).mpr hvlarge]
    · linarith

/-- Continuous choice of argument, retaining the relation to each actual field value. -/
structure Lift (f : ℝ → ℂ) (v : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn v (Icc a b)
  phase : ∀ t ∈ Icc a b, f t ≠ 0 ∧ f t = (‖f t‖ : ℂ) * Complex.exp ((v t : ℂ) * I)

private theorem Lift.components {f v a b} (l : Lift f v a b) {t} (ht : t ∈ Icc a b) :
    (f t).re = ‖f t‖ * Real.cos (v t) ∧ (f t).im = ‖f t‖ * Real.sin (v t) := by
  obtain ⟨_,he⟩ := l.phase t ht
  constructor
  · simpa [Complex.mul_re] using congrArg Complex.re he
  · simpa [Complex.mul_im] using congrArg Complex.im he

private theorem Lift.restrict {f v a b c d} (l : Lift f v a b) (hac : a ≤ c) (hdb : d ≤ b) :
    Lift f v c d := ⟨l.cont.mono (Icc_subset_Icc hac hdb),fun x hx => l.phase x (Icc_subset_Icc hac hdb hx)⟩

private theorem real_avoids {f v a b} (l : Lift f v a b) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, (f t).re ≠ 0) : turns (v b) = turns (v a) := by
  apply Eq.symm (floor_same hab ((l.cont.div_const π).add continuousOn_const) ?_)
  intro t ht n he
  have ht' : v t / π + 1/2 = (n:ℝ) := he
  have h1 : v t = -π/2 + (n:ℝ)*π := by
    have h2 : v t / π = (n:ℝ)-1/2 := by linarith
    have := (div_eq_iff pi_ne_zero).mp h2
    linarith
  apply hr t ht
  rw [(l.components ht).1,h1,Real.cos_add_int_mul_pi]
  simp [neg_div]

/-- At a crossing, the sign used in the manuscript is the sign of the
companion times the change of the positive-real indicator. -/
def signedJump (positiveY : Bool) (left right : ℝ) : ℤ :=
  (if positiveY then 1 else -1) * ((if 0 < right then 1 else 0) - (if 0 < left then 1 else 0))

private theorem imag_avoids {f v a b} (l : Lift f v a b) (hab : a ≤ b)
    (positiveY : Bool) (hy : ∀ t ∈ Icc a b, if positiveY then 0 < (f t).im else (f t).im < 0)
    (ha : (f a).re ≠ 0) (hb : (f b).re ≠ 0) :
    turns (v a) - turns (v b) = signedJump positiveY (f a).re (f b).re := by
  have hat : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hbt : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have ns {t} (ht : t ∈ Icc a b) : Real.sin (v t) ≠ 0 := by
    intro hz
    have h := hy t ht
    rw [(l.components ht).2,hz,mul_zero] at h
    cases positiveY <;> simp at h
  have nc {t} (ht : t ∈ Icc a b) (hr : (f t).re ≠ 0) : Real.cos (v t) ≠ 0 := by
    intro hc
    exact hr (by rw [(l.components ht).1,hc,mul_zero])
  have eqn : ⌊v a/π⌋ = ⌊v b/π⌋ := floor_same hab (l.cont.div_const π) (by
    intro t ht n h
    exact ns ht (Real.sin_eq_zero_iff.mpr ⟨n,((div_eq_iff pi_ne_zero).mp h).symm⟩))
  rw [turns_vertical (ns hat) (nc hat ha),turns_vertical (ns hbt) (nc hbt hb),eqn]
  have signs {t} (ht : t ∈ Icc a b) : Real.cos (v t) * Real.sin (v t) < 0 ↔
      (f t).re * (f t).im < 0 := by
    rw [(l.components ht).1,(l.components ht).2,
      show ‖f t‖ * Real.cos (v t) * (‖f t‖ * Real.sin (v t)) =
        ‖f t‖^2 * (Real.cos (v t) * Real.sin (v t)) by ring]
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (l.phase t ht).1)
    simp [mul_neg_iff, hpos, not_lt_of_gt hpos]
  simp only [signs hat,signs hbt]
  have ya := hy a hat
  have yb := hy b hbt
  cases positiveY <;> simp only [Bool.false_eq_true,if_false,if_true] at ya yb ⊢
  · simp [signedJump,mul_neg_iff, ya, yb, not_lt_of_gt ya, not_lt_of_gt yb]
  · simp only [signedJump,if_true,one_mul,mul_neg_iff]
    simp only [ya,yb,not_lt_of_gt ya,not_lt_of_gt yb,and_true,and_false,false_or]
    rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with j | j <;>
      simp [h,j,not_lt_of_gt h,not_lt_of_gt j]

/-- A finite subdivision of an actual path into segments avoiding the
imaginary axis and crossing neighborhoods of constant companion sign. -/
inductive Segments (f : ℝ → ℂ) : ℝ → ℝ → ℤ → Prop where
  | nil (a : ℝ) : Segments f a a 0
  | regular {a b c D} (hab : a ≤ b) (hbc : b ≤ c) (h : ∀ t ∈ Icc a b, (f t).re ≠ 0)
      (tail : Segments f b c D) : Segments f a c D
  | crossing {a b c D} (hab : a ≤ b) (hbc : b ≤ c) (s : Bool)
      (h : ∀ t ∈ Icc a b, if s then 0 < (f t).im else (f t).im < 0)
      (ha : (f a).re ≠ 0) (hb : (f b).re ≠ 0) (tail : Segments f b c D) :
      Segments f a c (signedJump s (f a).re (f b).re + D)

theorem Segments.count {f v a b D} (s : Segments f a b D) (l : Lift f v a b) :
    D = turns (v a) - turns (v b) := by
  induction s with
  | nil => simp
  | regular hab hbc h tail ih =>
    have le := real_avoids (l.restrict le_rfl hbc) hab h
    rw [ih (l.restrict hab le_rfl),le]
  | crossing hab hbc pos h ha hb tail ih =>
    have eq := imag_avoids (l.restrict le_rfl hbc) hab pos h ha hb
    rw [←eq,ih (l.restrict hab le_rfl)]
    omega

/-- The exact signed sum for a closed loop in the convention D=lower−upper.
A positive turn gives two negative signed crossings of the imaginary axis. -/
theorem signed_sum_of_winding {f : ℝ → ℂ} {k D : ℤ} (w : MixedLoewner.Analytic.angularWinding f k)
    (s : Segments f 0 (2*π) D) : D = -2*k := by
  obtain ⟨v,hc,hf,he⟩ := w
  have h := s.count (⟨hc,hf⟩ : Lift f v 0 (2*π))
  have ht : v (2*π)/π+1/2 = (v 0/π+1/2)+((2*k:ℤ):ℝ) := by
    push_cast; field_simp; nlinarith
  simpa only [turns, ht, Int.floor_add_intCast] using (show
    D = ⌊v 0/π+1/2⌋ - ⌊v (2*π)/π+1/2⌋ from h) |>.trans (by rw [ht, Int.floor_add_intCast]; ring)

end MixedLoewner.Crossings
