import MixedLoewner.Perturbation

/-! # Homotopy invariance of winding on a fixed circle

On the compact product of the parameter interval and a circle the nonvanishing
family has a positive minimum norm. Uniform continuity compares consecutive
members of a finite subdivision by the winding perturbation theorem.
-/

noncomputable section
open Complex Set Metric
namespace MixedLoewner.Analytic

set_option maxHeartbeats 650000 in
theorem circleWinding_iff_of_homotopy {H : ℝ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r))
    (hn : ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ sphere (0:ℂ) r, H s z ≠ 0) (k : ℤ) :
    circleWinding (H 0) r k ↔ circleWinding (H 1) r k := by
  let K := Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hKne : K.Nonempty := ⟨(0,circleMap 0 r 0),⟨le_rfl,zero_le_one⟩,circleMap_mem_sphere 0 hr.le 0⟩
  obtain ⟨w,hw,hm⟩ := hK.exists_isMinOn hKne hc.norm
  have hpos : 0 < ‖Function.uncurry H w‖ := norm_pos_iff.mpr (hn _ hw.1 _ hw.2)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) _ hpos
  have hcont (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Continuous (fun t => H s (circleMap 0 r t)) := by
    apply hc.comp_continuous (f := fun t => (s,circleMap 0 r t))
      (continuous_const.prodMk (by unfold circleMap; fun_prop))
    exact fun t => ⟨hs,circleMap_mem_sphere 0 hr.le t⟩
  have step {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : dist t s < δ) :
      circleWinding (H s) r k ↔ circleWinding (H t) r k := by
    apply circleWinding_iff_of_close (hcont s hs) (hcont t ht)
    intro α
    let z := circleMap 0 r α
    have hz : z ∈ sphere (0:ℂ) r := circleMap_mem_sphere 0 hr.le α
    have hpair : dist (t,z) (s,z) < δ := by simpa [Prod.dist_eq] using And.intro hst hδ
    have hdiff := hclose (t,z) ⟨ht,hz⟩ (s,z) ⟨hs,hz⟩ hpair
    have hmin : ‖Function.uncurry H w‖ ≤ ‖H s z‖ := hm (show (s,z) ∈ K from ⟨hs,hz⟩)
    change ‖H t z - H s z‖ < ‖H s z‖
    exact (show ‖H t z - H s z‖ < ‖Function.uncurry H w‖ by simpa only [dist_eq_norm, Function.uncurry_apply_pair] using hdiff).trans_le hmin
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNpos : (0:ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have hmesh : 1/(N:ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hN
  let sample (i : ℕ) : ℝ := i/N
  have hsamp (i : ℕ) (hi : i ≤ N) : sample i ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hi)⟩
  have hseq (i : ℕ) : i ≤ N → (circleWinding (H 0) r k ↔ circleWinding (H (sample i)) r k) := by
    induction i with
    | zero => simp [sample]
    | succ i ih =>
      intro hi
      apply (ih (by omega)).trans (step (hsamp i (by omega)) (hsamp (i+1) hi) ?_)
      rw [Real.dist_eq, show sample (i+1) - sample i = 1/N by dsimp [sample]; push_cast; ring,
        abs_of_pos (one_div_pos.mpr hNpos)]
      exact hmesh
  simpa [sample,div_self (ne_of_gt hNpos)] using hseq N le_rfl

end MixedLoewner.Analytic
