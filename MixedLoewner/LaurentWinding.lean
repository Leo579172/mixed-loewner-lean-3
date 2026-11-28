import MixedLoewner.HomogeneousFactorization
import MixedLoewner.HolomorphicIndex
import MixedLoewner.CircleExistence

/-! The winding of an actual polynomial on a circle equals the number
of its enclosed roots with multiplicities. In particular it increases
weakly with radius across zero-free comparison circles. This permits an
inner-circle lower bound even when a limiting polynomial vanishes on
the unit circle. -/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.Analytic

theorem circleWinding_congr_on {f g : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (h : ∀ t : ℝ, f (circleMap 0 r t) = g (circleMap 0 r t)) :
    circleWinding f r k ↔ circleWinding g r k := by simp only [circleWinding, h]

theorem circleWinding_const {r : ℝ} (hr : 0 < r) (c : ℂ) (hc : c ≠ 0) :
    circleWinding (fun _ => c) r 0 := by
  have h : (fun _ : ℂ => c) = twoMode c 0 0 := by funext t; simp [twoMode]
  rw [h]
  exact twoMode_circleWinding c 0 hc (by simp) 0 r hr

theorem circleWinding_zpow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    circleWinding (fun z : ℂ => z^n) r (n : ℤ) := by
  have h : (fun z : ℂ => z^n) = twoMode 1 0 n := by funext t; simp [twoMode]
  rw [h]
  exact twoMode_circleWinding 1 0 one_ne_zero (by simp) n r hr

theorem linear_circle_winding {r : ℝ} (hr : 0 < r) (a : ℂ) (hne : ‖a‖ ≠ r) :
    circleWinding (fun z => z-a) r (if ‖a‖ < r then 1 else 0) := by
  have hm : Continuous (circleMap (0 : ℂ) r) := by unfold circleMap; fun_prop
  by_cases h : ‖a‖ < r
  · rw [if_pos h]
    apply (circleWinding_iff_of_close (f := id) (g := fun z => z-a) hm (hm.sub continuous_const) ?_).mp
    · simpa using circleWinding_zpow hr 1
    · intro t
      simpa [abs_of_pos hr] using h
  · rw [if_neg h]
    have hp : r < ‖a‖ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    have han : -a ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (hr.trans hp))
    apply (circleWinding_iff_of_close (f := fun _ => -a) (g := fun z => z-a)
      continuous_const (hm.sub continuous_const) ?_).mp (circleWinding_const hr _ han)
    intro t
    simpa [abs_of_pos hr] using hp

private theorem rootFactors_wind (r : ℝ) (hr : 0 < r) (xs : List ℂ)
    (h : ∀ x ∈ xs, ‖x‖ ≠ r) :
    circleWinding (fun z => (xs.map (fun a => z-a)).prod) r
      ((xs.filter (fun a => decide (‖a‖ < r))).length : ℤ) := by
  induction xs with
  | nil => simpa using circleWinding_const hr 1 one_ne_zero
  | cons x xs ih =>
    have hx := linear_circle_winding hr x (h x (by simp))
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hm := circleWinding_mul hx ht
    by_cases hp : ‖x‖ < r <;> simpa [hp, add_comm] using hm

def enclosed (p : Polynomial ℂ) (r : ℝ) : ℕ :=
  (p.roots.toList.filter (fun a => decide (‖a‖ < r))).length

theorem enclosed_mono (p : Polynomial ℂ) {r s : ℝ} (hrs : r ≤ s) :
    enclosed p r ≤ enclosed p s := by
  unfold enclosed
  generalize p.roots.toList = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h1 : ‖x‖ < r
    · simp [h1, h1.trans_le hrs, ih]
    · by_cases h2 : ‖x‖ < s
      · simp [h1, h2]; omega
      · simpa [h1,h2] using ih

theorem polynomial_circle_winding (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (hfree : ∀ z : ℂ, ‖z‖ = r → p.eval z ≠ 0) :
    circleWinding p.eval r (enclosed p r : ℤ) := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hfree r (by simp [abs_of_pos hr]) (by simp)
  have ht := rootFactors_wind r hr p.roots.toList (by
    intro a ha han
    have hroot : a ∈ p.roots := by simpa using ha
    exact hfree a han ((Polynomial.mem_roots hp).mp hroot))
  apply (circleWinding_congr_on ?_).mp
    (circleWinding_const_mul (Polynomial.leadingCoeff_ne_zero.mpr hp) ht)
  intro t
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p)]
  conv_rhs => rw [← Multiset.coe_toList p.roots]
  rfl

theorem polynomial_circle_winding_mono (p : Polynomial ℂ) {r s : ℝ} {k l : ℤ}
    (hr : 0 < r) (hrs : r ≤ s)
    (fr : ∀ z : ℂ, ‖z‖ = r → p.eval z ≠ 0) (fs : ∀ z : ℂ, ‖z‖ = s → p.eval z ≠ 0)
    (wr : circleWinding p.eval r k) (ws : circleWinding p.eval s l) : k ≤ l := by
  rw [circleWinding_unique wr (polynomial_circle_winding p hr fr),
      circleWinding_unique ws (polynomial_circle_winding p (hr.trans_le hrs) fs)]
  exact_mod_cast enclosed_mono p hrs

end MixedLoewner.Analytic
