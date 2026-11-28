import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open Filter Set
open scoped BigOperators Topology

namespace MixedLoewner.SlopeOperator

/-- For all sufficiently small positive shifts, translating the zero angles
back gives exactly the zeros in the fixed interval (0, π]. -/
theorem fixed_projective_zero_set (f : ℝ → ℝ)
    (hfree : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≠ 0)
    (hperiod : ∀ t, f (t + Real.pi) = 0 ↔ f t = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ Y : Finset ℝ,
      (∀ t, t ∈ Y ↔ t ∈ Ioo 0 Real.pi ∧ f (t + s) = 0) →
      ∀ x, x ∈ Y.image (fun t => t + s) ↔ x ∈ Ioc 0 Real.pi ∧ f x = 0 := by
  classical
  obtain ⟨b, hb, hinterval⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hfree
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨b, hb, ?_⟩
  intro s hs Y hY
  obtain ⟨hspos, hsb⟩ := hs
  have hsmall (r : ℝ) (hr : 0 < r) (hle : r ≤ s) : f r ≠ 0 :=
    hinterval ⟨hr, hle.trans_lt hsb⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨htpos, htpi⟩, hf⟩ := (hY t).mp ht
    refine ⟨⟨by linarith, ?_⟩, hf⟩
    by_contra! hpi
    have hz : f (t + s - Real.pi) = 0 :=
      (hperiod _).mp (by simpa using hf)
    exact hsmall _ (by linarith) (by linarith) hz
  · rintro ⟨⟨hxpos, hxpi⟩, hx⟩
    have hsx : s < x := lt_of_not_ge fun h => hsmall x hxpos h hx
    refine Finset.mem_image.mpr ⟨x - s, (hY _).mpr ?_, sub_add_cancel _ _⟩
    exact ⟨⟨sub_pos.mpr hsx, by linarith⟩, by simpa using hx⟩

/-- Translating a root-free cut slightly to the right preserves the weighted zero count on
one half-turn. The half-open interval counts an endpoint line exactly once. -/
theorem fixed_projective_sum (f : ℝ → ℝ) (w : ℝ → ℕ)
    (hfree : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≠ 0)
    (hperiod : ∀ t, f (t + Real.pi) = 0 ↔ f t = 0)
    (hweight : ∀ t, f t ≠ 0 → w t = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ Y : Finset ℝ,
      (∀ t, t ∈ Y ↔ t ∈ Ioo 0 Real.pi ∧ f (t + s) = 0) →
      (∑ᶠ t : ℝ, if t ∈ Ioc 0 Real.pi then (w t : ℤ) else 0) =
        ∑ t ∈ Y, (w (t + s) : ℤ) := by
  classical
  filter_upwards [fixed_projective_zero_set f hfree hperiod] with s hset
  intro Y hY
  let Z := Y.image (fun t => t + s)
  have hZ (x : ℝ) : x ∈ Z ↔ x ∈ Ioc 0 Real.pi ∧ f x = 0 := hset Y hY x
  calc
    (∑ᶠ x : ℝ, if x ∈ Ioc 0 Real.pi then (w x : ℤ) else 0) =
        ∑ x ∈ Z, if x ∈ Ioc 0 Real.pi then (w x : ℤ) else 0 := by
      apply finsum_eq_sum_of_support_subset
      intro x hx
      change (if x ∈ Ioc 0 Real.pi then (w x : ℤ) else 0) ≠ 0 at hx
      by_cases hi : x ∈ Ioc 0 Real.pi
      · refine (hZ x).mpr ⟨hi, ?_⟩
        by_contra hn
        simp [hi, hweight x hn] at hx
      · simp [hi] at hx
    _ = ∑ x ∈ Z, (w x : ℤ) := by
      exact Finset.sum_congr rfl fun x hx => if_pos ((hZ x).mp hx).1
    _ = ∑ t ∈ Y, (w (t + s) : ℤ) :=
      Finset.sum_image (fun _ _ _ _ he => add_right_cancel he)

end MixedLoewner.SlopeOperator
