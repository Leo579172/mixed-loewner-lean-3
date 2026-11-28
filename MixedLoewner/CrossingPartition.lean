import MixedLoewner.SignedCrossings
import Mathlib.Data.Finset.Max

/-! Construction of the signed crossing sum directly from the finite zero
set of the real projection. The signs at a multiple zero are defined by
one-sided neighborhoods; an even contact contributes zero. -/
noncomputable section
open Complex Set Real Filter Metric
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

/-- Sign of the companion times the right-minus-left change of sign,
with each side recorded by its positive indicator. -/
def crossingCharge (f : ℝ → ℂ) (x : ℝ) : ℤ := by
  classical
  exact (if 0 < (f x).im then 1 else -1) *
    ((if ∀ᶠ t in 𝓝[>] x, 0 < (f t).re then 1 else 0) -
     (if ∀ᶠ t in 𝓝[<] x, 0 < (f t).re then 1 else 0))

theorem Segments.le {f a b D} (h : Segments f a b D) : a ≤ b := by
  cases h with
  | nil => rfl
  | regular h₁ h₂ _ _ => exact h₁.trans h₂
  | crossing h₁ h₂ _ _ _ _ _ => exact h₁.trans h₂

theorem Segments.append {f a b c D E} (s : Segments f a b D) (t : Segments f b c E) :
    Segments f a c (D+E) := by
  induction s with
  | nil => simpa using t
  | regular hab hbc hn _ ih => exact .regular hab (hbc.trans t.le) hn (ih t)
  | crossing hab hbc sign hn ha hb _ ih =>
    rw [add_assoc]
    exact .crossing hab (hbc.trans t.le) sign hn ha hb (ih t)

private theorem same_positive {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) (hn : ∀ t ∈ Icc a b, h t ≠ 0) :
    0 < h a ↔ 0 < h b := by
  constructor
  · intro ha
    by_contra! hb
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hab hc ⟨hb,ha.le⟩
    exact hn t ht hz
  · intro hb
    by_contra! ha
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hab hc ⟨ha,hb.le⟩
    exact hn t ht hz

private theorem subset_lt {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) (test : ℝ → Prop)
    [DecidablePred test] (h : ¬test x) : S.filter test ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
  intro eq
  have hi : x ∈ S.filter test := by rw [eq]; exact hx
  exact h (Finset.mem_filter.mp hi).2

/-- Only the actual finite projection-zero set is supplied. A crossing
partition carrying exactly the sum of its one-sided charges is constructed. -/
theorem segments_of_finite_zeros (f : ℝ → ℂ) (S : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, f t ≠ 0) (ha : (f a).re ≠ 0) (hb : (f b).re ≠ 0)
    (roots : ∀ t, t ∈ S ↔ t ∈ Ioo a b ∧ (f t).re = 0) :
    Segments f a b (∑ x ∈ S, crossingCharge f x) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    obtain ⟨⟨hax,hxb⟩,hx0⟩ := (roots x).mp hx
    have interior : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
    have cfx := (hc x ⟨hax.le,hxb.le⟩).continuousAt interior
    have hy : (f x).im ≠ 0 := by
      intro hy
      exact hn x ⟨hax.le,hxb.le⟩ (Complex.ext (by simpa using hx0) (by simpa using hy))
    let sign := decide (0 < (f x).im)
    have hY : ∀ᶠ t in 𝓝 x, if sign then 0 < (f t).im else (f t).im < 0 := by
      rcases lt_or_gt_of_ne hy with hy | hy
      · simpa [sign,not_lt_of_gt hy] using
          ((continuous_im.continuousAt.comp cfx).eventually_lt continuousAt_const hy)
      · simpa [sign,hy] using
          (continuousAt_const.eventually_lt (continuous_im.continuousAt.comp cfx) hy)
    have hxdel : x ∉ (↑(S.erase x) : Set ℝ) := by simp
    have avoid : ∀ᶠ t in 𝓝 x, t ∉ S.erase x := (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds hxdel
    obtain ⟨δ,hδ,hgood⟩ := Metric.eventually_nhds_iff.mp
      (hY.and (avoid.and (Ioo_mem_nhds hax hxb)))
    let l := x-δ/2
    let r := x+δ/2
    have hl : l < x := by dsimp [l]; linarith
    have hr : x < r := by dsimp [r]; linarith
    have inside (t : ℝ) (ht : t ∈ Icc l r) : dist t x < δ := by
      rw [Real.dist_eq,abs_lt]
      dsimp [l,r] at ht; constructor <;> linarith [ht.1,ht.2]
    have gl := hgood (inside l (left_mem_Icc.mpr (hl.trans hr).le))
    have gr := hgood (inside r (right_mem_Icc.mpr (hl.trans hr).le))
    have other (t : ℝ) (ht : t ∈ Icc l r) (hne : t ≠ x) : (f t).re ≠ 0 := by
      intro hz
      obtain ⟨_,hm,hin⟩ := hgood (inside t ht)
      exact hm (Finset.mem_erase.mpr ⟨hne,(roots t).mpr ⟨hin,hz⟩⟩)
    have leftnz := other l (left_mem_Icc.mpr (hl.trans hr).le) hl.ne
    have rightnz := other r (right_mem_Icc.mpr (hl.trans hr).le) hr.ne'
    have recont := continuous_re.comp_continuousOn hc
    have hleft : ∀ᶠ t in 𝓝[<] x, (0 < (f t).re ↔ 0 < (f l).re) := by
      filter_upwards [Ioo_mem_nhdsLT hl] with t ht
      exact (same_positive ht.1.le
        (recont.mono (Icc_subset_Icc gl.2.2.1.le (ht.2.trans hxb).le))
        (fun w hw => other w ⟨hw.1,(hw.2.trans ht.2.le).trans hr.le⟩ (hw.2.trans_lt ht.2).ne)).symm
    have hright : ∀ᶠ t in 𝓝[>] x, (0 < (f t).re ↔ 0 < (f r).re) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact same_positive ht.2.le
        (recont.mono (Icc_subset_Icc (hax.trans ht.1).le gr.2.2.2.le))
        (fun w hw => other w ⟨(hl.trans ht.1).le.trans hw.1,hw.2⟩ (ht.1.trans_le hw.1).ne')
    have charge : crossingCharge f x = signedJump sign (f l).re (f r).re := by
      unfold crossingCharge signedJump
      simp only [sign,decide_eq_true_eq]
      have liftIff {l : Filter ℝ} [l.NeBot] {u : ℝ → Prop} {v : Prop}
          (eq : ∀ᶠ t in l, u t ↔ v) : (∀ᶠ t in l, u t) ↔ v := by
        constructor
        · intro hu
          obtain ⟨t, ht, he⟩ := (hu.and eq).exists
          exact he.mp ht
        · intro hv
          exact eq.mono (fun _ he => he.mpr hv)
      simp only [liftIff hright,liftIff hleft]
    let L := S.filter (· < x)
    let R := S.filter (x < ·)
    have leftRoots (t : ℝ) : t ∈ L ↔ t ∈ Ioo a l ∧ (f t).re = 0 := by
      change t ∈ S.filter _ ↔ _
      rw [Finset.mem_filter, roots]
      constructor
      · rintro ⟨⟨ht,hz⟩,hx'⟩
        refine ⟨⟨ht.1,?_⟩,hz⟩
        apply lt_of_not_ge
        intro hle
        exact other t ⟨hle,(hx'.trans hr).le⟩ hx'.ne hz
      · rintro ⟨ht,hz⟩
        exact ⟨⟨⟨ht.1,(ht.2.trans hl).trans hxb⟩,hz⟩,ht.2.trans hl⟩
    have rightRoots (t : ℝ) : t ∈ R ↔ t ∈ Ioo r b ∧ (f t).re = 0 := by
      change t ∈ S.filter _ ↔ _
      rw [Finset.mem_filter, roots]
      constructor
      · rintro ⟨⟨ht,hz⟩,hx'⟩
        refine ⟨⟨?_,ht.2⟩,hz⟩
        apply lt_of_not_ge
        intro hle
        exact other t ⟨(hl.trans hx').le,hle⟩ hx'.ne' hz
      · rintro ⟨ht,hz⟩
        exact ⟨⟨⟨hax.trans (hr.trans ht.1),ht.2⟩,hz⟩,hr.trans ht.1⟩
    have smallL : L.card < S.card := Finset.card_lt_card (subset_lt hx _ (lt_irrefl x))
    have smallR : R.card < S.card := Finset.card_lt_card (subset_lt hx _ (lt_irrefl x))
    have inL : Icc a l ⊆ Icc a b := Icc_subset_Icc le_rfl (hl.trans hxb).le
    have inR : Icc r b ⊆ Icc a b := Icc_subset_Icc (hax.trans hr).le le_rfl
    have left := segments_of_finite_zeros f L gl.2.2.1.le (hc.mono inL) (fun t ht => hn t (inL ht))
      ha leftnz leftRoots
    have right := segments_of_finite_zeros f R gr.2.2.2.le (hc.mono inR) (fun t ht => hn t (inR ht))
      rightnz hb rightRoots
    have path := left.append (Segments.crossing (hl.trans hr).le gr.2.2.2.le sign
      (fun t ht => (hgood (inside t ht)).1) leftnz rightnz right)
    have decomp : S = insert x (L ∪ R) := by
      ext z
      simp only [L,R,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
      rcases lt_trichotomy z x with h | rfl | h
      · simp [h,h.ne,not_lt_of_gt h]
      · simp [hx]
      · simp [h,h.ne',not_lt_of_gt h]
    have sep : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro t h1 h2
      exact (lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hxLR : x ∉ L ∪ R := by simp [L,R]
    rw [decomp,Finset.sum_insert hxLR,Finset.sum_union sep,charge]
    convert path using 1; ring
  · have S0 := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [S0,Finset.sum_empty]
    apply Segments.regular hab le_rfl _ (.nil b)
    intro t ht hz
    have hl : a < t := lt_of_le_of_ne ht.1 (by intro eq; subst t; exact ha hz)
    have hr : t < b := lt_of_le_of_ne ht.2 (by intro eq; subst t; exact hb hz)
    exact hS ⟨t,(roots t).mpr ⟨⟨hl,hr⟩,hz⟩⟩
termination_by S.card

theorem winding_from_actual_crossings {f : ℝ → ℂ} {k : ℤ} (w : MixedLoewner.Analytic.angularWinding f k)
    (hc : ContinuousOn f (Icc 0 (2*π))) (ha : (f 0).re ≠ 0) (hb : (f (2*π)).re ≠ 0)
    (S : Finset ℝ) (roots : ∀ t, t ∈ S ↔ t ∈ Ioo 0 (2*π) ∧ (f t).re = 0) :
    ∑ x ∈ S, crossingCharge f x = -2*k := by
  have hw := w
  obtain ⟨_,_,h,_⟩ := hw
  apply signed_sum_of_winding w
  exact segments_of_finite_zeros f S Real.two_pi_pos.le hc (fun t ht => (h t ht).1) ha hb roots

end MixedLoewner.Crossings
