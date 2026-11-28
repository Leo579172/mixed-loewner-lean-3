import MixedLoewner.Analytic

/-! Every nonvanishing continuous complex field on one circle admits a winding number.
The proof builds a continuous argument from finitely many principal arguments
of quotients of neighboring samples. -/

noncomputable section
open Complex Set
namespace MixedLoewner.Analytic

private theorem exists_angle {p : ℝ} (hp : 0 < p) {v : ℝ → ℂ}
    (hc : ContinuousOn v (Icc 0 p)) (hu : ∀ t ∈ Icc 0 p, ‖v t‖ = 1) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 p) ∧
      ∀ t ∈ Icc 0 p, exp ((a t : ℂ) * I) = v t := by
  let S := Icc 0 p
  have hnon (t : ℝ) (ht : t ∈ S) : v t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hu t ht]
    norm_num
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (p / δ)
  have hpos : (0 : ℝ) < N := lt_trans (div_pos hp hδ) hN
  have hmesh : p / N < δ := by
    apply (div_lt_iff₀ hpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hN
  let sample (i : ℕ) (t : ℝ) := (i : ℝ) * t / N
  have hs {i : ℕ} (hi : i ≤ N) {t : ℝ} (ht : t ∈ S) : sample i t ∈ S := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg i) ht.1) hpos.le,
      (div_le_iff₀ hpos).mpr ?_⟩
    calc
      (i : ℝ) * t ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht.1
      _ ≤ (N : ℝ) * p := mul_le_mul_of_nonneg_left ht.2 hpos.le
      _ = p * (N : ℝ) := mul_comm _ _
  have hsc (i : ℕ) (hi : i ≤ N) : ContinuousOn (fun t => v (sample i t)) S :=
    hc.comp (by dsimp [sample]; fun_prop) (fun _ ht => hs hi ht)
  have hstep (i : ℕ) (hi : i+1 ≤ N) {t : ℝ} (ht : t ∈ S) :
      v (sample (i+1) t) / v (sample i t) ∈ slitPlane := by
    apply ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one (hnon (sample i t) (hs (by omega) ht)), norm_div,
        hu (sample i t) (hs (by omega) ht), div_one, ← dist_eq_norm]
    apply hclose _ (hs hi ht) _ (hs (by omega) ht)
    rw [Real.dist_eq, show sample (i+1) t - sample i t = t/N by dsimp [sample]; push_cast; ring,
      abs_of_nonneg (div_nonneg ht.1 hpos.le)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right ht.2 hpos.le) hmesh
  have hbuild (j : ℕ) : j ≤ N → ∃ a : ℝ → ℝ, ContinuousOn a S ∧
      ∀ t ∈ S, exp ((a t : ℂ) * I) = v (sample j t) := by
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => arg (v 0), continuousOn_const, fun t _ => ?_⟩
      simpa [hu 0 ⟨le_rfl, hp.le⟩, sample] using norm_mul_exp_arg_mul_I (v 0)
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, hw⟩ := ih (by omega)
      let q (t : ℝ) := v (sample (i+1) t) / v (sample i t)
      have hq : ContinuousOn q S := (hsc _ hi).div (hsc _ (by omega)) (fun t ht => hnon (sample i t) (hs (by omega) ht))
      have harg : ContinuousOn (fun t => arg (q t)) S :=
        fun t ht => (continuousAt_arg (hstep i hi ht)).comp_continuousWithinAt (f := q) (hq t ht)
      refine ⟨fun t => a t + arg (q t), ha.add harg, fun t ht => ?_⟩
      have hqu : ‖q t‖ = 1 := by simp [q, norm_div, hu _ (hs hi ht), hu (sample i t) (hs (by omega) ht)]
      have hpq : exp ((arg (q t) : ℂ) * I) = q t := by simpa [hqu] using norm_mul_exp_arg_mul_I (q t)
      rw [ofReal_add, add_mul, exp_add, hw t ht, hpq]
      field_simp [q, hnon (sample i t) (hs (by omega) ht)]
  obtain ⟨a, ha, he⟩ := hbuild N le_rfl
  exact ⟨a, ha, fun t ht => by simpa [sample, mul_div_cancel_left₀ _ hpos.ne'] using he t ht⟩

theorem exists_circleWinding {f : ℂ → ℂ} {r : ℝ}
    (hc : ContinuousOn (fun t => f (circleMap 0 r t)) (Icc 0 (2*Real.pi)))
    (hn : ∀ t ∈ Icc 0 (2*Real.pi), f (circleMap 0 r t) ≠ 0) :
    ∃ k : ℤ, circleWinding f r k := by
  let p := 2*Real.pi
  let g (t : ℝ) := f (circleMap 0 r t)
  let v (t : ℝ) := g t / (‖g t‖ : ℂ)
  have hn0 (t : ℝ) (ht : t ∈ Icc 0 p) : (‖g t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hn t ht)
  have hv : ContinuousOn v (Icc 0 p) :=
    hc.div (continuous_ofReal.comp_continuousOn hc.norm) hn0
  have hu (t : ℝ) (ht : t ∈ Icc 0 p) : ‖v t‖ = 1 := by
    have ng : g t ≠ 0 := hn t ht
    simp [v, norm_div, abs_of_nonneg, div_self (norm_ne_zero_iff.mpr ng)]
  obtain ⟨a, ha, he⟩ := exists_angle Real.two_pi_pos hv hu
  have hp : 0 ≤ p := Real.two_pi_pos.le
  have hloop : v p = v 0 := by simp [v, g, p, (periodic_circleMap 0 r).eq]
  have hcircle : Circle.exp (a p) = Circle.exp (a 0) :=
    Subtype.ext ((he p ⟨hp, le_rfl⟩).trans (hloop.trans (he 0 ⟨le_rfl, hp⟩).symm))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hcircle
  refine ⟨k, a, ha, fun t ht => ⟨hn t ht, ?_⟩, ?_⟩
  · rw [he t ht]
    change g t = (‖g t‖ : ℂ) * (g t / (‖g t‖ : ℂ))
    field_simp [hn0 t ht]
  · dsimp [p] at hk
    linarith

end MixedLoewner.Analytic
