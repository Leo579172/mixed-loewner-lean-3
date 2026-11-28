import MixedLoewner.Analytic

/-! # Winding forces distinct intersections with every line

Count parameters in the half-open angular interval, so that the seam of the
loop contributes at most once. No transversality or finiteness is needed to
construct the intersections. -/

noncomputable section
open Complex Set
namespace MixedLoewner.Analytic

private theorem upward_levels {b : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn b (Icc 0 T)) (m : ℕ) (hs : b T - b 0 = (m : ℝ)) :
    ∃ t : Fin m → ℝ, Function.Injective t ∧
      ∀ i, t i ∈ Ico 0 T ∧ ∃ j : ℤ, b (t i) = (j : ℝ) := by
  let c : ℤ := ⌈b 0⌉
  have hc₀ : b 0 ≤ (c : ℝ) := Int.le_ceil _
  have hc₁ : (c : ℝ) < b 0 + 1 := Int.ceil_lt_add_one _
  have hit (i : Fin m) : ∃ t ∈ Ico 0 T, b t = (c : ℝ) + (i.val : ℝ) := by
    have hi : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    have hlow : b 0 ≤ (c : ℝ) + (i.val : ℝ) := hc₀.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hhigh : (c : ℝ) + (i.val : ℝ) < b T := by linarith
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le hc ⟨hlow,hhigh.le⟩
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, he⟩
    rintro rfl
    linarith
  choose t ht he using hit
  refine ⟨t, ?_, fun i => ⟨ht i, c+i.val, by simpa using he i⟩⟩
  intro i j hij
  have hv : (i.val : ℝ) = (j.val : ℝ) := by
    have eq := congrArg b hij
    rw [he,he] at eq
    linarith
  exact Fin.ext (by exact_mod_cast hv)

/-- A lift whose endpoints differ by `2πk` takes at least `2|k|` distinct
parameters to the prescribed angle class modulo π. -/
theorem windingLift_line_samples {a : ℝ → ℝ} {k : ℤ}
    (ha : ContinuousOn a (Icc 0 (2*Real.pi)))
    (hend : a (2*Real.pi) - a 0 = 2*Real.pi*(k : ℝ)) (θ : ℝ) :
    ∃ t : Fin (2*k.natAbs) → ℝ, Function.Injective t ∧
      ∀ i, t i ∈ Ico 0 (2*Real.pi) ∧ ∃ j : ℤ, a (t i)-θ = (j : ℝ)*Real.pi := by
  let b (t : ℝ) := (a t - θ) / Real.pi
  have hc : ContinuousOn b (Icc 0 (2*Real.pi)) := (ha.sub continuousOn_const).div_const _
  have he : b (2*Real.pi) - b 0 = 2*(k : ℝ) := by
    dsimp [b]
    rw [← sub_div, sub_sub_sub_cancel_right, hend]
    field_simp
    ring
  by_cases hn : 0 ≤ k
  · have hk : (k.natAbs : ℝ) = (k : ℝ) := by
      have h : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hn
      simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) h
    obtain ⟨t,hi,ht⟩ := upward_levels Real.two_pi_pos hc (2*k.natAbs) (by simpa [hk] using he)
    refine ⟨t, hi, fun i => ?_⟩
    obtain ⟨hm,j,hh⟩ := ht i
    exact ⟨hm,j,(div_eq_iff Real.pi_ne_zero).mp hh⟩
  · have hk : (k.natAbs : ℝ) = -(k : ℝ) := by
      have h : (k.natAbs : ℤ) = -k := by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hn)]
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg ((↑) : ℤ → ℝ) h
    obtain ⟨t,hi,ht⟩ := upward_levels Real.two_pi_pos hc.neg (2*k.natAbs) (by
      simp only [Pi.neg_apply, Nat.cast_mul, Nat.cast_ofNat, hk]; linarith)
    refine ⟨t, hi, fun i => ?_⟩
    obtain ⟨hm,j,hh⟩ := ht i
    change -(b (t i)) = (j : ℝ) at hh
    refine ⟨hm,-j,(div_eq_iff Real.pi_ne_zero).mp ?_⟩
    change b (t i) = _
    push_cast
    linarith

/-- The projection perpendicular to the line making angle `θ` with the real axis. -/
def lineProjection (θ : ℝ) (z : ℂ) : ℝ := (z * exp (((-θ : ℝ) : ℂ)*I)).im

theorem circleWinding_line_samples {f : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (h : circleWinding f r k) (θ : ℝ) :
    ∃ t : Fin (2*k.natAbs) → ℝ, Function.Injective t ∧
      ∀ i, t i ∈ Ico 0 (2*Real.pi) ∧ lineProjection θ (f (circleMap 0 r (t i))) = 0 := by
  obtain ⟨a,ha,he,hh⟩ := h
  obtain ⟨t,hi,ht⟩ := windingLift_line_samples ha hh θ
  refine ⟨t,hi,fun i => ?_⟩
  obtain ⟨hm,j,hj⟩ := ht i
  obtain ⟨_,hz⟩ := he (t i) ⟨hm.1,hm.2.le⟩
  refine ⟨hm,?_⟩
  unfold lineProjection
  rw [hz, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← sub_eq_add_neg, hj,
    Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
    Real.sin_int_mul_pi, mul_zero]

/-- A finite list of possible perpendicular-projection zeros immediately bounds the index. -/
theorem circleWinding_bound_of_line_crossings {f : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (h : circleWinding f r k) (θ : ℝ) (s : Finset ℝ)
    (hs : ∀ t ∈ Ico 0 (2*Real.pi), lineProjection θ (f (circleMap 0 r t)) = 0 → t ∈ s) :
    2*k.natAbs ≤ s.card := by
  obtain ⟨t,hi,ht⟩ := circleWinding_line_samples h θ
  simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (2*k.natAbs))))
    (t := s) t (fun i _ => hs _ (ht i).1 (ht i).2) hi.injOn

end MixedLoewner.Analytic
