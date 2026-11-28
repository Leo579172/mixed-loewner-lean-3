import MixedLoewner.AnalyticDisk

/-! # Argument principle on the upper semidisk

Collapsing the lower semicircle vertically onto the real diameter gives an
ordinary circle winding for the positively oriented boundary. A root above
the diameter contributes one, a root below it contributes zero. The nonvanishing
analytic factor contracts through the disk.
-/
noncomputable section
open Complex Set Metric Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def upperCollapse (z : ℂ) : ℂ := ⟨z.re, max 0 z.im⟩

theorem upperCollapse_cont : Continuous upperCollapse := by
  have h : upperCollapse = fun z => (z.re:ℂ) + ((max 0 z.im : ℝ):ℂ)*I := by
    funext z
    apply Complex.ext <;> simp [upperCollapse]
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_re).add
    ((Complex.continuous_ofReal.comp (continuous_const.max continuous_im)).mul continuous_const)

theorem upperCollapse_of_nonneg {z : ℂ} (h : 0 ≤ z.im) : upperCollapse z = z := by
  apply Complex.ext <;> simp [upperCollapse,max_eq_right h]

theorem upperCollapse_of_nonpos {z : ℂ} (h : z.im ≤ 0) : upperCollapse z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [upperCollapse,max_eq_left h]

theorem norm_upperCollapse_le (z : ℂ) : ‖upperCollapse z‖ ≤ ‖z‖ := by
  rcases le_total 0 z.im with h | h
  · rw [upperCollapse_of_nonneg h]
  · simpa [upperCollapse_of_nonpos h] using Complex.abs_re_le_norm z

theorem upperCollapse_linear_wind {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ < r)
    (hne : a.im ≠ 0) : circleWinding (fun z => upperCollapse z-a) r (if 0 < a.im then 1 else 0) := by
  by_cases hup : 0 < a.im
  · rw [if_pos hup]
    let H (s : ℝ) (z : ℂ) := ((1-s:ℝ):ℂ)*z+(s:ℂ)*upperCollapse z-a
    have hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) := by
      apply Continuous.continuousOn
      exact ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul (upperCollapse_cont.comp continuous_snd))).sub
          continuous_const)
    have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : H s z ≠ 0 := by
      intro he
      change ((1-s:ℝ):ℂ)*z+(s:ℂ)*upperCollapse z-a = 0 at he
      have heq := sub_eq_zero.mp he
      by_cases hi : 0 ≤ z.im
      · rw [upperCollapse_of_nonneg hi,←add_mul,←Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_mul] at heq
        have hzr : ‖z‖ = r := by simpa using hz
        exact ha.ne (heq ▸ hzr)
      · have him := congrArg Complex.im heq
        simp only [upperCollapse_of_nonpos (le_of_not_ge hi),Complex.add_im,Complex.im_ofReal_mul,
          Complex.ofReal_im,mul_zero,add_zero] at him
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (le_of_not_ge hi)]
    have hom := circleWinding_iff_of_homotopy hr hc hn 1
    have h0 : H 0 = fun z => z-a := by funext z; simp [H]
    have h1 : H 1 = fun z => upperCollapse z-a := by funext z; simp [H]
    rw [h0,h1] at hom
    apply hom.mp
    simpa [ha] using linear_circle_winding hr a ha.ne
  · rw [if_neg hup]
    have ha' : a.im < 0 := lt_of_le_of_ne (le_of_not_gt hup) hne
    let H (s : ℝ) (z : ℂ) := (s:ℂ)*upperCollapse z-a
    have hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) := by
      dsimp [H,Function.uncurry]
      exact ((Complex.continuous_ofReal.comp continuous_fst).mul
        (upperCollapse_cont.comp continuous_snd)).continuousOn.sub continuousOn_const
    have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : ℂ) (_ : z ∈ sphere (0:ℂ) r) : H s z ≠ 0 := by
      intro he
      change (s:ℂ)*upperCollapse z-a=0 at he
      have him := congrArg Complex.im (sub_eq_zero.mp he)
      rw [Complex.im_ofReal_mul] at him
      have hn : 0 ≤ (upperCollapse z).im := le_max_left 0 z.im
      exact (not_le_of_gt ha') (him ▸ mul_nonneg hs.1 hn)
    have hom := circleWinding_iff_of_homotopy hr hc hn 0
    have h0 : H 0 = fun _ => -a := by funext z; simp [H]
    have h1 : H 1 = fun z => upperCollapse z-a := by funext z; simp [H]
    rw [h0,h1] at hom
    apply hom.mp (circleWinding_const hr _ (neg_ne_zero.mpr _))
    intro h
    simp [h] at hne

/-- Upper analytic zero count in the full disk, after removing all diameter zeros. -/
def upperSemidiskCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ a ∈ (analyticDiskZeros f 0 r).filter (fun a => 0 < a.im), analyticMultiplicity f a

/-- Only holomorphy on the disk and genuine boundary/diameter nonvanishing are used. -/
theorem upper_semidisk_winding {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hb : ∀ z : ℂ, ‖z‖ = r → f z ≠ 0)
    (hd : ∀ t : ℝ, |t| ≤ r → f t ≠ 0) :
    circleWinding (fun z => f (upperCollapse z)) r (upperSemidiskCount f r : ℤ) := by
  classical
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) r := by simpa using hr.le
  have hn0 := hd 0 (by simpa using hr.le)
  have hgerm : (hf 0 h0).order ≠ ⊤ := by
    rw [(hf 0 h0).order_eq_zero_iff.mpr (by simpa using hn0)]
    simp
  have hnt (a : ℂ) (ha : a ∈ closedBall (0:ℂ) r) : (hf a ha).order ≠ ⊤ :=
    hf.order_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected h0 ha hgerm
  obtain ⟨Z,g,hZ,hg,hgn,he⟩ := factor_analytic_zeros_with_unit (isCompact_closedBall (0:ℂ) r) hf hnt
  have hset : Z = analyticDiskZeros f 0 r := by
    ext a
    rw [hZ,(analytic_disk_winding 0 hr hf (by simpa using hb)).1]
    simp only [mem_closedBall,dist_zero_right,sub_zero]
    exact ⟨fun h => ⟨h.1.lt_of_ne (fun q => hb a q h.2),h.2⟩,fun h => ⟨h.1.le,h.2⟩⟩
  have hu : circleWinding (fun z => g (upperCollapse z)) r 0 := by
    let φ (s : ℝ) (z : ℂ) := (s:ℂ)*upperCollapse z
    have cφ : Continuous (Function.uncurry φ) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (upperCollapse_cont.comp continuous_snd)
    have hm : MapsTo (Function.uncurry φ) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) (closedBall 0 r) := by
      intro x hx
      have hs := hx.1
      have hz : ‖x.2‖ = r := by simpa using hx.2
      simp only [Function.uncurry,φ,mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      calc
        _ ≤ 1 * ‖x.2‖ := mul_le_mul hs.2 (norm_upperCollapse_le _) (norm_nonneg _) zero_le_one
        _ = _ := by simpa using hz
    let H (s : ℝ) (z : ℂ) := g (φ s z)
    have hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) :=
      hg.continuousOn.comp cφ.continuousOn hm
    have hom := circleWinding_iff_of_homotopy hr hc (fun s hs z hz => hgn (φ s z) (hm (x := (s,z)) ⟨hs,hz⟩)) 0
    have eq0 : H 0 = fun _ => g 0 := by funext z; simp [H,φ]
    have eq1 : H 1 = fun z => g (upperCollapse z) := by funext z; simp [H,φ]
    rw [eq0,eq1] at hom
    exact hom.mp (circleWinding_const hr _ (hgn _ h0))
  have hp (S : Finset ℂ) (sub : S ⊆ Z) :
      circleWinding (fun z => ∏ a ∈ S, (upperCollapse z-a)^(analyticMultiplicity f a)) r
        (∑ a ∈ S, if 0 < a.im then (analyticMultiplicity f a : ℤ) else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa using circleWinding_const hr 1 one_ne_zero
    | @insert a S ha ih =>
      have haZ := (hZ a).mp (sub (by simp))
      have hal : ‖a‖ < r := (show ‖a‖ ≤ r by simpa using haZ.1).lt_of_ne (fun h => hb a h haZ.2)
      have hai : a.im ≠ 0 := by
        intro h
        have heq : (a.re:ℂ) = a := Complex.ext rfl (by simp [h])
        exact hd a.re ((Complex.abs_re_le_norm a).trans hal.le) (heq ▸ haZ.2)
      have hw := pow_circle_winding hr (upperCollapse_linear_wind hr hal hai) (analyticMultiplicity f a)
      have ht := ih (fun x hx => sub (Finset.mem_insert_of_mem hx))
      by_cases hi : 0 < a.im <;> simpa [ha,hi] using circleWinding_mul hw ht
  have hfW := circleWinding_mul (hp Z (by rfl)) hu
  have hh (z : ℂ) : (∏ a ∈ Z, (upperCollapse z-a)^(analyticMultiplicity f a))*g (upperCollapse z) =
      f (upperCollapse z) := (he _).symm
  simp only [add_zero] at hfW
  apply (circleWinding_congr_on (f := fun z => (∏ a ∈ Z, (upperCollapse z-a)^(analyticMultiplicity f a))*g (upperCollapse z)) (fun t => hh (circleMap 0 r t))).mp
  convert hfW using 1
  simp [upperSemidiskCount,←hset,Finset.sum_filter]

end MixedLoewner.Analytic
