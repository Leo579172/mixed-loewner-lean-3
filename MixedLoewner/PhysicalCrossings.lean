import MixedLoewner.CrossingNormalization
import MixedLoewner.AngularRolle
import MixedLoewner.ChartAssembly

/-! # Crossing sums for a realized projection and companion on a real interval -/
noncomputable section
open Complex Set Filter Real Metric
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

theorem interval_argument {f : ℝ → ℂ} {l r : ℝ} (hl : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hn : ∀ t ∈ Icc l r, f t ≠ 0) : ∃ v, Lift f v l r := by
  let c (s t : ℝ) := (1-s)*l+s*t
  have cm (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc l r) : c s t ∈ Icc l r := by
    dsimp [c]
    constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr ht.1),
      mul_nonneg hs.1 (sub_nonneg.mpr ht.2),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hl)]
  have cc : Continuous (Function.uncurry c) := by unfold c; fun_prop
  obtain ⟨v,hv,h⟩ := argument_of_contraction (K := Icc l r) (H := fun s t => f (c s t)) (w := f l)
    isCompact_Icc (hc.comp cc.continuousOn fun p hp => cm _ _ hp.1 hp.2)
    (fun s hs t ht => hn _ (cm _ _ hs ht)) (by simp [c])
  exact ⟨v,hv,fun t ht => ⟨hn _ ht,by simpa [c] using h t ht⟩⟩

/-- The companion only needs the prescribed sign at zeros of the real
projection. The formula applies to even contacts and multiple odd roots. -/
theorem constant_companion_charge (f : ℝ → ℂ) (S : Finset ℝ) {l r : ℝ} (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hl0 : (f l).re ≠ 0) (hr0 : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0) (s : Bool)
    (hsg : ∀ x ∈ S, (0 < (f x).im) ↔ s = true) :
    ∑ x ∈ S, crossingCharge f x = signedJump s (f l).re (f r).re := by
  let Y : ℝ := if s then 1 else -1
  let g (x : ℝ) : ℂ := ⟨(f x).re,Y⟩
  have hg : ContinuousOn g (Icc l r) :=
    (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hc)).add
      (continuousOn_const (c := (Y:ℂ)*I)) |>.congr (fun t _ => by simp [g,Complex.ext_iff])
  have hy : Y ≠ 0 := by cases s <;> norm_num [Y]
  have hng (t : ℝ) (_ : t ∈ Icc l r) : g t ≠ 0 := by
    intro he
    exact hy (congrArg Complex.im he)
  obtain ⟨v,hv⟩ := interval_argument hl hg hng
  have s1 := (segments_of_finite_zeros g S hl hg hng hl0 hr0 hs).count hv
  have s2 := (Segments.crossing (f := g) hl le_rfl s
    (fun _ _ => by cases s <;> norm_num [g,Y]) hl0 hr0 (.nil r)).count hv
  have he : ∑ t ∈ S, crossingCharge f t = ∑ t ∈ S, crossingCharge g t := by
    apply Finset.sum_congr rfl
    intro t ht
    unfold crossingCharge
    have hg' : (0 < (g t).im) ↔ s = true := by cases s <;> norm_num [g,Y]
    simp only [hsg t ht,hg']
    rfl
  rw [he,s1,←s2,add_zero]

/-- The alternating form used by the rank-zero terminal constructor. -/
theorem zero_exit_charge (f : ℝ → ℂ) (S : Finset ℝ) {l r : ℝ} (hl : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hl0 : (f l).re ≠ 0) (hr0 : (f r).re ≠ 0)
    (hs : ∀ x : ℝ, x ∈ S ↔ x ∈ Ioo l r ∧ (f x).re = 0) (s : Bool)
    (hsg : ∀ x ∈ S, (0 < (f x).im) ↔ s = true) (n : ℕ)
    (hends : decide (0 < (f l).re) = if n%2 = 1 then !decide (0 < (f r).re) else decide (0 < (f r).re)) :
    ∑ x ∈ S, crossingCharge f x = ChartAssembly.alternating n (decide (0 < (f r).re)) s := by
  rw [constant_companion_charge f S hl hc hl0 hr0 hs s hsg,ChartAssembly.alternating_eq]
  by_cases ho : n%2 = 1 <;> by_cases hL : 0 < (f l).re <;> by_cases hR : 0 < (f r).re <;>
    cases s <;> simp [signedJump,Ray.exitJump,hL,hR,ho] at hends ⊢

end MixedLoewner.Crossings
