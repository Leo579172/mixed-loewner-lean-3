import MixedLoewner.BoundaryCrossingFormula
import MixedLoewner.HomogeneousBoundary

/-! # Reading signed contacts from the leading real coefficients -/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic MixedLoewner.HomogeneousBoundary

/-- A genuine scalar germ with its order and nonvanishing analytic factor. -/
structure ScalarJet (h : ℝ → ℝ) (x : ℝ) where
  order : ℕ
  unit : ℝ → ℝ
  regular : AnalyticAt ℝ unit x
  nonzero : unit x ≠ 0
  expansion : ∀ᶠ t in 𝓝 x, h t = (t-x)^order * unit t

theorem exists_scalar_jet {h : ℝ → ℝ} {x : ℝ} (hh : AnalyticAt ℝ h x)
    (ht : hh.order ≠ ⊤) : Nonempty (ScalarJet h x) := by
  obtain ⟨u,cu,nu,eu⟩ := hh.order_ne_top_iff.mp ht
  exact ⟨⟨_,u,cu,nu,eu⟩⟩

theorem ScalarJet.same {h x} (a b : ScalarJet h x) :
    a.order = b.order ∧ a.unit x = b.unit x := by
  have eq : a.order = b.order := AnalyticAt.unique_eventuallyEq_pow_smul_nonzero
    (𝕜:=ℝ) (z₀:=x) (f:=h) ⟨a.unit,a.regular,a.nonzero,a.expansion⟩
      ⟨b.unit,b.regular,b.nonzero,b.expansion⟩
  refine ⟨eq,?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (a.regular.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
    (b.regular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [a.expansion.filter_mono (nhdsWithin_le_nhds (s:=Ioi x)),
    b.expansion.filter_mono (nhdsWithin_le_nhds (s:=Ioi x)),self_mem_nhdsWithin] with t ha hb hp
  rw [eq] at ha
  exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (show x<t from hp)))) (ha.symm.trans hb)

theorem ScalarJet.order_zero {h x} (a : ScalarJet h x) : a.order = 0 ↔ h x ≠ 0 := by
  have eq := a.expansion.self_of_nhds
  rw [sub_self] at eq
  by_cases he : a.order=0
  · simpa [he] using (show h x ≠ 0 from by simpa [eq,he] using a.nonzero)
  · simp [he,eq,zero_pow he]

theorem ScalarJet.right_positive {h x} (a : ScalarJet h x) :
    (∀ᶠ t in 𝓝[>] x, 0 < h t) ↔ 0 < a.unit x := by
  rcases lt_or_gt_of_ne a.nonzero with hneg|hpos
  · have neg := a.regular.continuousAt.eventually_lt continuousAt_const hneg
    have h : ∀ᶠ t in 𝓝[>] x, h t < 0 := by
      filter_upwards [a.expansion.filter_mono nhdsWithin_le_nhds,neg.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t he hn ht
      rw [he]; exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr (show x<t from ht)) _) hn
    exact iff_of_false (fun j => by obtain ⟨_,p,n⟩ := (j.and h).exists; exact lt_asymm p n) (not_lt_of_gt hneg)
  · have pos := continuousAt_const.eventually_lt a.regular.continuousAt hpos
    refine iff_of_true ?_ hpos
    filter_upwards [a.expansion.filter_mono nhdsWithin_le_nhds,pos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t he hn ht
    rw [he]; exact mul_pos (pow_pos (sub_pos.mpr (show x<t from ht)) _) hn

theorem ScalarJet.left_positive {h x} (a : ScalarJet h x) :
    (∀ᶠ t in 𝓝[<] x, 0 < h t) ↔ (if a.order % 2 = 1 then a.unit x < 0 else 0 < a.unit x) := by
  have sign : ∀ᶠ t in 𝓝 x, (0 < a.unit t ↔ 0 < a.unit x) ∧ (a.unit t < 0 ↔ a.unit x < 0) := by
    rcases lt_or_gt_of_ne a.nonzero with neg|pos
    · filter_upwards [a.regular.continuousAt.eventually_lt continuousAt_const neg] with t nt
      simp [nt,neg,not_lt_of_gt nt,not_lt_of_gt neg]
    · filter_upwards [continuousAt_const.eventually_lt a.regular.continuousAt pos] with t pt
      simp [pt,pos,not_lt_of_gt pt,not_lt_of_gt pos]
  have he : ∀ᶠ t in 𝓝[<] x, (0 < h t ↔ (if a.order % 2 = 1 then a.unit x < 0 else 0 < a.unit x)) := by
    filter_upwards [a.expansion.filter_mono nhdsWithin_le_nhds,sign.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hv hu ht
    have ht' := sub_neg.mpr (show t<x from ht)
    rw [hv]
    by_cases odd : a.order % 2 = 1
    · have hn := (Nat.odd_iff.mpr odd).pow_neg_iff.mpr ht'
      simpa [odd, mul_pos_iff,hn,not_lt_of_gt hn] using hu.2
    · have hp := (Nat.even_iff.mpr (show a.order % 2 = 0 by omega)).pow_pos ht'.ne
      simpa [odd,mul_pos_iff,hp,not_lt_of_gt hp] using hu.1
  exact ⟨fun hh => by obtain ⟨_,h1,h2⟩ := (hh.and he).exists; exact h2.mp h1,
    fun hh => he.mono fun _ h => h.mpr hh⟩

/-- Signed contact for a divided, nonzero complex pair in terms of its
leading projection coefficient and the actual companion value. -/
theorem crossingCharge_of_jet {g : ℝ → ℂ} {x : ℝ}
    (a : ScalarJet (fun t => (g t).re) x) (hn : (g x).im ≠ 0) :
    crossingCharge g x = jump 0 a.order (a.unit x * (g x).im) := by
  unfold crossingCharge jump
  rw [a.right_positive,a.left_positive]
  rcases lt_or_gt_of_ne a.nonzero with n|n <;> rcases lt_or_gt_of_ne hn with p|p <;>
    by_cases odd : a.order % 2 = 1 <;>
    simp [odd,n,p,not_lt_of_gt n,not_lt_of_gt p,mul_pos_iff]

end MixedLoewner.Crossings
