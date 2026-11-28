import MixedLoewner.CrossingHomotopy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First descending passages of a continuous argument

The companion's derivative is constrained at the first passage through
an integer multiple of π. The argument itself only needs continuity.
-/
noncomputable section
open Complex Set Real Filter
open scoped Topology
namespace MixedLoewner.Crossings

def turn (x : ℝ) : ℤ := ⌊x/π+1/2⌋

theorem lift_components {f v a b} (h : Lift f v a b) {t} (ht : t ∈ Icc a b) :
    (f t).re = ‖f t‖*Real.cos (v t) ∧ (f t).im = ‖f t‖*Real.sin (v t) := by
  have he := (h.phase t ht).2
  exact ⟨by simpa [Complex.mul_re] using congrArg Complex.re he,
    by simpa [Complex.mul_im] using congrArg Complex.im he⟩

theorem turn_sector {θ : ℝ} (hn : Real.cos θ ≠ 0) :
    ((turn θ:ℝ)-1/2)*π < θ ∧ θ < ((turn θ:ℝ)+1/2)*π ∧ 0 < (-1:ℝ)^(turn θ)*Real.cos θ := by
  let n := turn θ
  have h₁ : (n:ℝ) ≤ θ/π+1/2 := Int.floor_le _
  have h₂ : θ/π+1/2 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have hlo := (le_div_iff₀ Real.pi_pos).mp (show (n:ℝ)-1/2 ≤ θ/π by linarith)
  have hhi := (div_lt_iff₀ Real.pi_pos).mp (show θ/π < (n:ℝ)+1/2 by linarith)
  have hl : ((n:ℝ)-1/2)*π < θ := lt_of_le_of_ne hlo (by
    intro he
    apply hn
    have he' : θ = -(π/2)+(n:ℝ)*π := by linarith
    simp [he',Real.cos_add_int_mul_pi])
  have hpos := Real.cos_pos_of_mem_Ioo (show θ-(n:ℝ)*π ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith)
  exact ⟨hl,hhi,by simpa only [Real.cos_sub_int_mul_pi] using hpos⟩

/-- The first parameter at which the descending level is reached. All
earlier parameters on the interval have argument strictly above it. -/
theorem first_passage {v : ℝ → ℝ} {l r q : ℝ} (hl : l ≤ r) (hc : ContinuousOn v (Icc l r))
    (hr : v r < q) (hq : q < v l) :
    ∃ t ∈ Ioo l r, v t = q ∧ ∀ y ∈ Ico l t, q < v y := by
  classical
  let K := {x : Icc l r | v x = q}
  have hK : IsClosed K := isClosed_eq hc.restrict continuous_const
  have hcomp := hK.isCompact.image (continuous_subtype_val (p := fun t => t ∈ Icc l r))
  obtain ⟨w,hw,hwq⟩ := intermediate_value_Icc' hl hc ⟨hr.le,hq.le⟩
  have hex : (((↑) : Icc l r → ℝ) '' K).Nonempty := ⟨w,⟨⟨w,hw⟩,hwq,rfl⟩⟩
  obtain ⟨t,⟨x,hx,rfl⟩,hmin⟩ := hcomp.exists_isLeast hex
  have hxq : v x = q := hx
  have hlx : l < (x:ℝ) := lt_of_le_of_ne x.property.1 (by rintro h; rw [h,hxq] at hq; exact lt_irrefl _ hq)
  have hxr : (x:ℝ)<r := lt_of_le_of_ne x.property.2 (by rintro h; rw [←h,hxq] at hr; exact lt_irrefl _ hr)
  refine ⟨x,⟨hlx,hxr⟩,hxq,?_⟩
  intro y hy
  by_contra! hh
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy.1
    (hc.mono (Icc_subset_Icc le_rfl (hy.2.trans hxr).le)) ⟨hh,hq.le⟩
  have := hmin (show z ∈ ((↑) : Icc l r → ℝ) '' K from
    ⟨⟨z,⟨hz.1,hz.2.trans (hy.2.trans hxr).le⟩⟩,he,rfl⟩)
  linarith [hz.2,hy.2]

theorem passage_order {v : ℝ → ℝ} {l a b A B : ℝ} (ha : l ≤ a)
    (ea : v a = A) (eb : v b = B) (order : A < B)
    (first : ∀ y ∈ Ico l b, B < v y) : b < a := by
  by_contra! h
  rcases h.eq_or_lt with e|h'
  · rw [e,eb] at ea
    linarith
  · have := first a ⟨ha,h'⟩
    linarith

/-- The derivative constraint holds even when the passage is tangent or of
arbitrary odd order. Multiplication by the sign of the real axis at jπ
puts the left-hand imaginary values in the upper half-plane. -/
theorem first_integer_residual {f v l r} (lift : Lift f v l r) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Ioo l r) (j : ℤ) (eq : v t = (j:ℝ)*π)
    (first : ∀ y ∈ Ico l t, (j:ℝ)*π < v y)
    (hd : DifferentiableAt ℝ (fun z => (f z).im) t) :
    (-1:ℝ)^j * (deriv (fun z => (f z).im) t - a*(f t).re) < 0 := by
  let s : ℝ := (-1:ℝ)^j
  have hs : s ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hcnt := lift_components lift ⟨ht.1.le,ht.2.le⟩
  have hre : (f t).re = ‖f t‖*s := by simpa [eq,s,show Real.cos ((j:ℝ)*π)=(-1:ℝ)^j from by simpa using Real.cos_add_int_mul_pi 0 j] using hcnt.1
  have him : (f t).im = 0 := by simpa [eq] using hcnt.2
  let g := fun x => s*(f x).im
  have hg := hd.hasDerivAt.const_mul s
  have hz : g t = 0 := by simp [g,him]
  have hv := (lift.cont t ⟨ht.1.le,ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hclose := hv.eventually_lt continuousAt_const (show v t < (j:ℝ)*π+π by linarith [pi_pos])
  have hleft : ∀ᶠ y in 𝓝[<] t, 0 ≤ g y := by
    filter_upwards [Ioo_mem_nhdsLT ht.1,hclose.filter_mono nhdsWithin_le_nhds] with y hy hδ
    have him' := (lift_components lift ⟨hy.1.le,(hy.2.trans ht.2).le⟩).2
    have hy' := first y ⟨hy.1.le,hy.2⟩
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ v y-(j:ℝ)*π by linarith) (show v y-(j:ℝ)*π ≤ π by linarith)
    rw [Real.sin_sub_int_mul_pi] at hsin
    dsimp [g]
    rw [him',←mul_left_comm]
    exact mul_nonneg (norm_nonneg _) hsin
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE t)
  have hder : s * deriv (fun z => (f z).im) t ≤ 0 := by
    apply le_of_tendsto hslope
    filter_upwards [hleft,self_mem_nhdsWithin (s := Iio t)] with y hy hyt
    change slope g t y ≤ 0
    rw [slope_def_field,hz,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr (le_of_lt hyt))
  have hnf := norm_pos_iff.mpr (lift.phase t ⟨ht.1.le,ht.2.le⟩).1
  have hres : 0 < s*(a*(f t).re) := by rw [hre]; nlinarith [mul_pos (mul_pos ha hnf) (sq_pos_of_ne_zero hs)]
  change s * _ < 0
  rw [mul_sub]
  linarith

end MixedLoewner.Crossings
