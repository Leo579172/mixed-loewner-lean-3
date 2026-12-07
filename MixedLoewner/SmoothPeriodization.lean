import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Smooth signed periodization of a compactly supported correction

The translate sum is locally a single smooth summand: the topological
support lies strictly inside one period. This proves smoothness through
the period boundaries and supplies the required zero germs there.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MixedLoewner.Analytic

/-- The signed translate sum, allowing any nonzero real monodromy. -/
def signedPeriodization (T σ : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, σ^n*c (x-(n:ℝ)*T)

private theorem support_period_margin {a T : ℝ} {c : ℝ → ℝ}
    (support : tsupport c⊆Ioo a (a+T)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ y : ℝ, y≤a+ε ∨ a+T-ε≤y → c y=0 := by
  have ha : a∉tsupport c := fun h => (lt_irrefl a) (support h).1
  have hb : a+T∉tsupport c := fun h => (lt_irrefl (a+T)) (support h).2
  obtain ⟨α,hα,zα⟩ := Metric.eventually_nhds_iff.mp (not_mem_tsupport_iff_eventuallyEq.mp ha)
  obtain ⟨β,hβ,zβ⟩ := Metric.eventually_nhds_iff.mp (not_mem_tsupport_iff_eventuallyEq.mp hb)
  let ε := min α β/2
  have ep : 0<ε := div_pos (lt_min hα hβ) (by norm_num)
  have ea : ε<α := by have := min_le_left α β; dsimp [ε]; linarith
  have eb : ε<β := by have := min_le_right α β; dsimp [ε]; linarith
  refine ⟨ε,ep,fun y hy=>?_⟩
  rcases hy with hy|hy
  · by_cases outside : y≤a
    · exact image_eq_zero_of_nmem_tsupport (fun h => (not_lt_of_ge outside) (support h).1)
    · apply zα
      rw [Real.dist_eq,abs_of_nonneg (by linarith : 0≤y-a)]
      linarith
  · by_cases outside : a+T≤y
    · exact image_eq_zero_of_nmem_tsupport (fun h => (not_lt_of_ge outside) (support h).2)
    · apply zβ
      rw [Real.dist_eq,abs_of_nonpos (by linarith : y-(a+T)≤0)]
      linarith

private theorem period_cell (a : ℝ) {T : ℝ} (hT : 0<T) (x : ℝ) :
    ∃ n : ℤ, a+(n:ℝ)*T≤x ∧ x≤a+((n:ℝ)+1)*T := by
  let n : ℤ := ⌊(x-a)/T⌋
  have lo : (n:ℝ)≤(x-a)/T := Int.floor_le _
  have hi : (x-a)/T<(n:ℝ)+1 := Int.lt_floor_add_one _
  have lo' := (le_div_iff₀ hT).mp lo
  have hi' := (div_lt_iff₀ hT).mp hi
  exact ⟨n,by linarith,by linarith⟩

/-- On a neighborhood of each point of a closed period cell, the whole
translate sum equals its one central translate. -/
theorem signedPeriodization_local {a T σ : ℝ} (hT : 0<T) {c : ℝ → ℝ}
    (support : tsupport c⊆Ioo a (a+T)) (n : ℤ) {x : ℝ}
    (cell : a+(n:ℝ)*T≤x ∧ x≤a+((n:ℝ)+1)*T) :
    signedPeriodization T σ c =ᶠ[𝓝 x] fun y => σ^n*c (y-(n:ℝ)*T) := by
  obtain ⟨ε,ep,vanish⟩ := support_period_margin support
  filter_upwards [Metric.ball_mem_nhds x ep] with y hy
  have hd : |y-x|<ε := by simpa only [Metric.mem_ball,Real.dist_eq] using hy
  obtain ⟨left,right⟩ := abs_lt.mp hd
  apply tsum_eq_single n
  intro j hj
  have z : c (y-(j:ℝ)*T)=0 := by
    apply vanish
    rcases lt_or_gt_of_ne hj with before|after
    · right
      have gap : (j:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr before)
      have mul := mul_le_mul_of_nonneg_right gap hT.le
      linarith [cell.1]
    · left
      have gap : (n:ℝ)+1≤(j:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr after)
      have mul := mul_le_mul_of_nonneg_right gap hT.le
      linarith [cell.2]
  simp [z]

/-- Smooth periodization with prescribed nonzero real monodromy. The
hypothesis on topological support supplies zero neighborhoods at both
ends; a separate compact-support assumption is unnecessary. -/
theorem smooth_signed_periodization {a T σ : ℝ} (hT : 0<T) (hσ : σ≠0)
    {c : ℝ → ℝ} (smooth : ContDiff ℝ ∞ c) (support : tsupport c⊆Ioo a (a+T)) :
    ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧
      (∀ x : ℝ, C (x+T)=σ*C x) ∧
      EqOn C c (Icc a (a+T)) ∧
      ∀ n : ℤ, C =ᶠ[𝓝 (a+(n:ℝ)*T)] (0:ℝ → ℝ) := by
  let C := signedPeriodization T σ c
  have near (n : ℤ) {x : ℝ} (cell : a+(n:ℝ)*T≤x ∧ x≤a+((n:ℝ)+1)*T) :
      C =ᶠ[𝓝 x] fun y => σ^n*c (y-(n:ℝ)*T) := signedPeriodization_local hT support n cell
  refine ⟨C,?_,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨n,cell⟩ := period_cell a hT x
    have term : ContDiff ℝ ∞ (fun y : ℝ => σ^n*c (y-(n:ℝ)*T)) :=
      contDiff_const.mul (smooth.comp (contDiff_id.sub contDiff_const))
    exact term.contDiffAt.congr_of_eventuallyEq (near n cell)
  · intro x
    obtain ⟨n,cell⟩ := period_cell a hT x
    have next : a+((n+1:ℤ):ℝ)*T≤x+T ∧ x+T≤a+(((n+1:ℤ):ℝ)+1)*T := by
      push_cast
      constructor <;> nlinarith [cell.1,cell.2]
    rw [(near (n+1) next).eq_of_nhds,(near n cell).eq_of_nhds,
      zpow_add₀ hσ n 1,zpow_one]
    have same : x+T-((n+1:ℤ):ℝ)*T=x-(n:ℝ)*T := by push_cast; ring
    rw [same]
    ring
  · intro x hx
    have cell : a+((0:ℤ):ℝ)*T≤x ∧ x≤a+(((0:ℤ):ℝ)+1)*T := by simpa using hx
    simpa using (near 0 cell).eq_of_nhds
  · intro n
    have ha : a∉tsupport c := fun h => (lt_irrefl a) (support h).1
    have z := not_mem_tsupport_iff_eventuallyEq.mp ha
    have ct : Tendsto (fun y : ℝ => y-(n:ℝ)*T) (𝓝 (a+(n:ℝ)*T)) (𝓝 a) := by
      simpa only [id_eq,add_sub_cancel_right] using
        (continuousAt_id.sub continuousAt_const : ContinuousAt (fun y : ℝ => y-(n:ℝ)*T) (a+(n:ℝ)*T)).tendsto
    have cell : a+(n:ℝ)*T≤a+(n:ℝ)*T ∧ a+(n:ℝ)*T≤a+((n:ℝ)+1)*T := by
      constructor
      · exact le_rfl
      · nlinarith
    filter_upwards [near n cell,ct.eventually z] with y hy hz
    simp only [hy,hz,mul_zero,Pi.zero_apply]

/-- The periodic and antiperiodic special cases used by weighted Rolle. -/
theorem smooth_periodic_or_antiperiodic_extension {a T σ : ℝ} (hT : 0<T)
    (sign : σ=1 ∨ σ= -1) {c : ℝ → ℝ} (smooth : ContDiff ℝ ∞ c)
    (support : tsupport c⊆Ioo a (a+T)) :
    ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧ (∀ x : ℝ, C (x+T)=σ*C x) ∧
      EqOn C c (Icc a (a+T)) ∧ ∀ n : ℤ, C =ᶠ[𝓝 (a+(n:ℝ)*T)] (0:ℝ → ℝ) := by
  apply smooth_signed_periodization hT _ smooth support
  rcases sign with rfl|rfl <;> norm_num

end MixedLoewner.Analytic
