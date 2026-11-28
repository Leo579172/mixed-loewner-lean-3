import MixedLoewner.AngularPolynomialFamily
import MixedLoewner.LaurentWinding
import MixedLoewner.LocalIndex

/-! For arbitrary finite sums of homogeneous complex-valued binary forms,
the first output degree gives a local index lower bound. Real directions
on which the first homogeneous term vanishes are allowed. -/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic

private theorem gap_list (xs : List ℂ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ z ∈ xs, z = 0 ∨ r < ‖z‖ := by
  induction xs with
  | nil => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | cons z xs ih =>
    obtain ⟨s, hs, hs1, h⟩ := ih
    by_cases hz : z = 0
    · exact ⟨s,hs,hs1,fun w hw => by rcases List.mem_cons.mp hw with rfl | ht; exact Or.inl hz; exact h w ht⟩
    · let r := min s (‖z‖/2)
      have hpos := norm_pos_iff.mpr hz
      have hrs : r ≤ s := min_le_left _ _
      refine ⟨r, lt_min hs (half_pos hpos), hrs.trans_lt hs1, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · exact Or.inr ((min_le_right _ _).trans_lt (half_lt_self hpos))
      · exact (h w ht).imp_right (hrs.trans_lt ·)

def angularInitial (e : ℕ) (cs : ℕ → ℕ → ℂ) : Polynomial ℂ :=
  (coordinatePolynomial e (cs e)).comp (X^2)

theorem angularInitial_gap {e : ℕ} {cs : ℕ → ℕ → ℂ}
    (hfirst : ∃ z, realCoordinateForm e (cs e) z ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w : ℂ, ‖w‖ = s → (angularInitial e cs).eval w ≠ 0 := by
  have hn := coordinatePolynomial_ne_zero hfirst
  have hp : angularInitial e cs ≠ 0 := by
    intro hz
    rcases comp_eq_zero_iff.mp hz with h | ⟨_, h⟩
    · exact hn h
    · have hd := congrArg Polynomial.natDegree h
      simp at hd
  obtain ⟨s,hs,hs1,h⟩ := gap_list (angularInitial e cs).roots.toList
  refine ⟨s,hs,hs1,fun w hw hz => ?_⟩
  have hm := (Polynomial.mem_roots hp).mpr hz
  rcases h w (by simpa using hm) with rfl | hr
  · simp at hw
    linarith
  · exact (ne_of_lt hr) hw.symm

theorem sphere_lower {g : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hc : ContinuousOn g (sphere 0 s))
    (hn : ∀ w : ℂ, ‖w‖ = s → g w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, ‖w‖ = s → c ≤ ‖g w‖ := by
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0:ℂ) s).exists_isMinOn
    ⟨_, circleMap_mem_sphere 0 hs.le 0⟩ hc.norm
  exact ⟨_,norm_pos_iff.mpr (hn w (by simpa using hw)),fun z hz =>
    hm (by simpa using hz : z ∈ sphere (0:ℂ) s)⟩

/-- Compare windings on a single physical circle and a comparison circle in the
complex angular variable. All the data are finite polynomial evaluations. -/
theorem angular_counts_at_radius {e N : ℕ} (he : e ≤ N) (cs : ℕ → ℕ → ℂ)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hgap : ∀ w : ℂ, ‖w‖ = s → (angularInitial e cs).eval w ≠ 0)
    (hclose : ∀ w : ℂ, ‖w‖ = s →
      ‖(angularPolynomial e N cs ρ).eval w - w^(N-e)*(angularInitial e cs).eval w‖ <
      ‖w^(N-e)*(angularInitial e cs).eval w‖)
    (hn : ∀ z : ℂ, ‖z‖ = ρ → finiteCoordinateForm e N cs z ≠ 0)
    {k : ℤ} (hk : circleWinding (finiteCoordinateForm e N cs) ρ k) :
    let p := angularPolynomial e N cs ρ
    ((enclosed p 1 : ℤ) = N + k) ∧
      (enclosed p s : ℤ) = (N : ℤ) - e + (enclosed (angularInitial e cs) s : ℤ) := by
  let p := angularPolynomial e N cs ρ
  let q := angularInitial e cs
  let lim := fun w : ℂ => w^(N-e)*q.eval w
  have cont : Continuous (circleMap (0:ℂ) s) := by unfold circleMap; fun_prop
  have cl : Continuous lim := by dsimp [lim]; fun_prop
  have cs0 := (circleWinding_iff_of_close (f := lim) (g := p.eval)
    (cl.comp cont) (p.continuous.comp cont) (fun t => hclose _ (by simp [abs_of_pos hs]))).mp
    (circleWinding_mul (circleWinding_zpow hs (N-e)) (polynomial_circle_winding q hs hgap))
  have hp0 (w : ℂ) (hw : ‖w‖ = s) : p.eval w ≠ 0 := by
    intro h
    have hlt := hclose w hw
    change ‖p.eval w - lim w‖ < ‖lim w‖ at hlt
    simp [h] at hlt
  have hp1 (w : ℂ) (hw : ‖w‖ = 1) : p.eval w ≠ 0 := by
    intro h
    have hid := angularPolynomial_on_unit he cs ρ hw
    change _ * p.eval w = _ at hid
    rw [h, mul_zero] at hid
    have wn : w ≠ 0 := by intro h; simp [h] at hw
    exact (mul_ne_zero (pow_ne_zero _ wn) (hn _ (by simp [norm_mul, hw, abs_of_pos hρ]))) hid.symm
  have scaled : circleWinding (fun w : ℂ => finiteCoordinateForm e N cs (ρ*w)) 1 k := by
    simpa only [circleWinding,circleMap_zero,Complex.ofReal_one,one_mul] using hk
  have outer := circleWinding_mul (circleWinding_zpow zero_lt_one N) scaled
  have wouter := polynomial_circle_winding p zero_lt_one hp1
  have wc := circleWinding_const_mul (pow_ne_zero e (Complex.ofReal_ne_zero.mpr hρ.ne')) wouter
  have eqw := (circleWinding_congr_on (r := 1) (k := (enclosed p 1 : ℤ))
    (f := fun w => (ρ:ℂ)^e * p.eval w) (g := fun w => w^N * finiteCoordinateForm e N cs (ρ*w))
    (fun t => angularPolynomial_on_unit he cs ρ (w := circleMap 0 1 t) (by simp))).mp wc
  have keq := circleWinding_unique eqw outer
  have slow := circleWinding_unique cs0 (polynomial_circle_winding p hs hp0)
  change (enclosed p 1 : ℤ) = N + k ∧ (enclosed p s : ℤ) = (N : ℤ) - e + (enclosed q s : ℤ)
  exact ⟨keq,by omega⟩

/-- Compare windings on a single physical circle and a smaller circle in the
complex angular variable. All the data are finite polynomial evaluations. -/
theorem angular_inner_count_bound {e N : ℕ} (he : e ≤ N) (cs : ℕ → ℕ → ℂ)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hgap : ∀ w : ℂ, ‖w‖ = s → (angularInitial e cs).eval w ≠ 0)
    (hclose : ∀ w : ℂ, ‖w‖ = s →
      ‖(angularPolynomial e N cs ρ).eval w - w^(N-e)*(angularInitial e cs).eval w‖ <
      ‖w^(N-e)*(angularInitial e cs).eval w‖)
    (hn : ∀ z : ℂ, ‖z‖ = ρ → finiteCoordinateForm e N cs z ≠ 0)
    {k : ℤ} (hk : circleWinding (finiteCoordinateForm e N cs) ρ k) :
    (enclosed (angularInitial e cs) s : ℤ) - e ≤ k := by
  obtain ⟨h1,h2⟩ := angular_counts_at_radius he cs hρ hs hgap hclose hn hk
  have hm := enclosed_mono (angularPolynomial e N cs ρ) hs1
  omega

theorem finiteCoordinate_index_lower {e N : ℕ} (he : e ≤ N) (cs : ℕ → ℕ → ℂ)
    (hfirst : ∃ z, realCoordinateForm e (cs e) z ≠ 0)
    (hi : IsolatedZero (finiteCoordinateForm e N cs)) {k : ℤ}
    (hk : HasLocalIndex (finiteCoordinateForm e N cs) k) : -(e : ℤ) ≤ k := by
  obtain ⟨s,hs,hs1,hgap⟩ := angularInitial_gap hfirst
  let L := fun w : ℂ => w^(N-e)*(angularInitial e cs).eval w
  have hL : Continuous L := by dsimp [L]; fun_prop
  obtain ⟨c,hc,hl⟩ := sphere_lower hs hL.continuousOn (fun w hw =>
    mul_ne_zero (pow_ne_zero _ (by intro h; simp [h] at hw; linarith)) (hgap w hw))
  have herr := angularPolynomial_uniform e N cs s hc
  obtain ⟨δ,hδ,hsm⟩ := Metric.eventually_nhds_iff.mp herr
  obtain ⟨_,R,hR,hn⟩ := hi
  obtain ⟨T,hT,hw⟩ := hk
  let ρ := min δ (min R T) / 2
  have hr : 0 < ρ := half_pos (lt_min hδ (lt_min hR hT))
  have hm := half_lt_self (lt_min hδ (lt_min hR hT))
  have hd : ρ < δ := hm.trans_le (min_le_left _ _)
  have hh : ρ < min R T := hm.trans_le (min_le_right _ _)
  apply le_trans (b := (enclosed (angularInitial e cs) s : ℤ) - e) (by omega)
  apply angular_inner_count_bound he cs hr hs hs1.le hgap _ _ (hw ρ hr (lt_min_iff.mp hh).2)
  · intro w hsw
    simpa [L,angularInitial,eval_comp] using (hsm (y := ρ) (by simpa [Real.dist_eq, abs_of_pos hr] using hd) w hsw).trans_le (hl w hsw)
  · intro z hz
    exact hn z (by simpa [hz] using hr) (by rw [hz]; exact (lt_min_iff.mp hh).1)

end MixedLoewner.Analytic
