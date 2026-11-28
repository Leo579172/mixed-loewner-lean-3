import MixedLoewner.FittedComparison

/-! # Combined descendant comparison for two existing fitted kernels -/
open Filter MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem normalizedIterate_sub {U V H : ℝ → ℝ} (hu : AnalyticAt ℝ U 0)
    (hv : AnalyticAt ℝ V 0) (hh : AnalyticAt ℝ H 0) (e : ℕ) (E : ℝ) (s : ℕ) :
    normalizedIterate e E H (fun t => U t-V t) s =ᶠ[𝓝 0]
      fun t => normalizedIterate e E H U s t - normalizedIterate e E H V s t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let A := normalizedIterate e E H U s
    let B := normalizedIterate e E H V s
    have ha : AnalyticAt ℝ A 0 := normalizedIterate_analytic hh hu _ _ _
    have hb : AnalyticAt ℝ B 0 := normalizedIterate_analytic hh hv _ _ _
    filter_upwards [ih, ih.deriv, ha.eventually_analyticAt, hb.eventually_analyticAt] with t hval hd hat hbt
    change deriv _ t = deriv (fun t => A t-B t) t at hd
    rw [(HasDerivAt.sub hat.differentiableAt.hasDerivAt hbt.differentiableAt.hasDerivAt).deriv] at hd
    simp only [normalizedIterate,hval,hd,A,B]
    ring

theorem sub_row {d : ℕ} (c : Fin d → ℝ) (e s : ℕ) (E : ℝ) (H U V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0) :
    (fun t => ∑ i, c i*normalizedIterate e E (H i) (fun x => U i x - V i x) s t) =ᶠ[𝓝 0]
    (fun t => (∑ i, c i*normalizedIterate e E (H i) (U i) s t)
      - ∑ i, c i*normalizedIterate e E (H i) (V i) s t) := by
  filter_upwards [eventually_all.mpr fun i => normalizedIterate_sub (hU i) (hV i) (hH i) e E s] with t ht
  simp only [ht,mul_sub,Finset.sum_sub_distrib]

theorem sub_output {d : ℕ} (v w : Fin d → ℝ) (r e : ℕ) (E : ℝ) (H U V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0) :
    nextOutput v w r e E H (fun i t => U i t-V i t) =ᶠ[𝓝 0]
      fun t => nextOutput v w r e E H U t - nextOutput v w r e E H V t := by
  unfold nextOutput
  simp_rw [show ∀ (i : Fin d) (x : ℝ), w i*x*v i^r = (w i*v i^r)*x by intros; ring]
  exact sub_row _ e _ E H U V hH hU hV

theorem merge_weighted_coefficients {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (m n : ℕ) : ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧
      (∀ t : ℝ, t^m*f t + t^n*g t = t^(min m n)*T t) ∧
      T 0 = (if m ≤ n then f 0 else 0) + (if n ≤ m then g 0 else 0) := by
  let j := min m n
  let T := fun t : ℝ => t^(m-j)*f t + t^(n-j)*g t
  refine ⟨T, ((analyticAt_id.pow _).mul hf).add ((analyticAt_id.pow _).mul hg),fun t => ?_,?_⟩
  · change _ = t^j*(t^(m-j)*f t + t^(n-j)*g t)
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le (min_le_left m n), Nat.add_sub_of_le (min_le_right m n)]
  · rcases lt_trichotomy m n with h | rfl | h
    · simp [T,j,min_eq_left h.le,h.le,not_le.mpr h,zero_pow (Nat.sub_pos_of_lt h).ne']
    · simp [T,j]
    · simp [T,j,min_eq_right h.le,h.le,not_le.mpr h,zero_pow (Nat.sub_pos_of_lt h).ne']

/-- The two M5 columns combine for existing parent and descendant amplitudes.
Input differences are required only in the vertical rows. The old companion
is measured in its own rows. No condition on the descendant's complementary
rows and no sign condition on the sum of the tied coefficients are imposed.
The output is the descendant's actual next trace minus the fit of its lower
companion rows alone. -/
theorem descendant_comparison_pinned {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H old new : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (ho : ∀ i, AnalyticAt ℝ (old i) 0) (hn : ∀ i, AnalyticAt ℝ (new i) 0)
    (input out : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (hout : ∀ l ≤ r, AnalyticAt ℝ (out l) 0)
    (inputReadings : ∀ j : Fin d, j.val ≤ L →
      (fun t => mixedRow v w r e E H new j t - mixedRow v w r e E H old j t) =ᶠ[𝓝[>] 0]
      (fun t => t^m * (t^((L-j.val)*(P-e))*input j.val t)))
    (lowerReadings : ∀ j : Fin d, L < j.val → mixedRow v w r e E H old j =ᶠ[𝓝[>] 0]
      (fun t => t^n * (t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (directReading : nextOutput v w r e E H old =ᶠ[𝓝[>] 0] fun t => t^n*out r t) :
    ∃ (corr : Fin d → ℝ → ℝ) (T : ℝ → ℝ) (C : ℝ),
      (∀ i, AnalyticAt ℝ (corr i) 0) ∧ (∀ j : Fin d, mixedRow v w r e E H corr j =ᶠ[𝓝 0]
        (fun t => if j.val ≤ L then 0 else mixedRow v w r e E H new j t)) ∧
      AnalyticAt ℝ T 0 ∧ (0 < C ∧ ∀ heig : ((2*d-1:ℕ):ℝ) ≤ E+(m:ℝ)/e,
        C = inputMultiplier shape v w hv hw (E+(m:ℝ)/e) heig) ∧
      ((fun t => nextOutput v w r e E H new t - nextOutput v w r e E H corr t)
        =ᶠ[𝓝[>] 0] fun t => t^(min m n)*T t) ∧
      T 0 = (if m ≤ n then C*input L 0 else 0) + (if n ≤ m then out r 0 else 0) := by
  have hl (j : Fin d) : j.val < d-r ↔ j.val ≤ L := by omega
  obtain ⟨A,B,hab,ra,rb,_,sumOld⟩ := mixed_trace_superposition (r := r) (by omega) he v w hv hw E hE H old hH h₀ ho
  obtain ⟨A',B',hab',ra',rb',_,sumNew⟩ := mixed_trace_superposition (r := r) (by omega) he v w hv hw E hE H new hH h₀ hn
  let D := fun i t => A' i t-A i t
  have hD (i : Fin d) : AnalyticAt ℝ (D i) 0 := (hab' i).1.sub (hab i).1
  have di (j : Fin d) : mixedRow v w r e E H D j =ᶠ[𝓝[>] 0] fun t =>
      t^m * (if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0) := by
    have hur : mixedRow v w r e E H D j =ᶠ[𝓝 0] fun t =>
        mixedRow v w r e E H A' j t - mixedRow v w r e E H A j t :=
      sub_row _ e _ E H A' A hH (fun i => (hab' i).1) (fun i => (hab i).1)
    have eq' := hur.trans ((ra' j).sub (ra j))
    by_cases hj : j.val ≤ L
    · simpa only [hl j,if_pos hj,Pi.sub_apply] using (eq'.filter_mono nhdsWithin_le_nhds).trans
        (by simpa only [hl j,if_pos hj,Pi.sub_apply] using inputReadings j hj)
    · simpa only [hl j,if_neg hj,Pi.sub_apply,sub_self,mul_zero] using eq'.filter_mono nhdsWithin_le_nhds
  obtain ⟨R,hR,rVal,rc⟩ := fitted_recentered_input_pinned shape he hP v w hv hw m E hE H D hH h₀ hD input hin di
  have heig := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  let C := inputMultiplier shape v w hv hw (E+(m:ℝ)/e) heig
  have hC : 0 < C := inputMultiplier_pos .. 
  have oo (j : Fin d) : mixedRow v w r e E H B j =ᶠ[𝓝[>] 0] fun t =>
      t^n * (if j.val ≤ L then 0 else t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t) := by
    by_cases hj : j.val ≤ L
    · simpa only [hl j,if_pos hj,mul_zero] using (rb j).filter_mono nhdsWithin_le_nhds
    · simpa only [hl j,if_neg hj] using ((rb j).filter_mono nhdsWithin_le_nhds).trans
        (by simpa only [hl j,if_neg hj] using lowerReadings j (lt_of_not_ge hj))
  obtain ⟨S,hS,sc,sVal⟩ := fitted_recentered_output shape he hP v w hv hw n E hE H B hH h₀ (fun i => (hab i).2)
    out hout oo
  obtain ⟨T,hT,ht,tc⟩ := merge_weighted_coefficients hR hS m n
  refine ⟨B',T,C,fun i => (hab' i).2,fun j => by simpa only [hl] using rb' j,hT,⟨hC,fun _ => rfl⟩,?_,?_⟩
  · have dVal := sub_output v w r e E H A' A hH (fun i => (hab' i).1) (fun i => (hab i).1)
    filter_upwards [directReading,nhdsWithin_le_nhds sumNew,nhdsWithin_le_nhds sumOld,
      nhdsWithin_le_nhds dVal,nhdsWithin_le_nhds rVal,nhdsWithin_le_nhds sVal] with t hd hN hO hdif hR' hS'
    change nextOutput v w r e E H D t = _ at hdif
    change nextOutput v w r e E H D t = _ at hR'
    rw [hN,← ht]
    rw [hd] at hO
    linarith only [hdif,hR',hS',hO]
  · simpa only [rc,sc] using tc

theorem descendant_comparison {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H old new : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (ho : ∀ i, AnalyticAt ℝ (old i) 0) (hn : ∀ i, AnalyticAt ℝ (new i) 0)
    (input out : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (hout : ∀ l ≤ r, AnalyticAt ℝ (out l) 0)
    (inputReadings : ∀ j : Fin d, j.val ≤ L →
      (fun t => mixedRow v w r e E H new j t - mixedRow v w r e E H old j t) =ᶠ[𝓝[>] 0]
      (fun t => t^m * (t^((L-j.val)*(P-e))*input j.val t)))
    (lowerReadings : ∀ j : Fin d, L < j.val → mixedRow v w r e E H old j =ᶠ[𝓝[>] 0]
      (fun t => t^n * (t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (directReading : nextOutput v w r e E H old =ᶠ[𝓝[>] 0] fun t => t^n*out r t) :
    ∃ (corr : Fin d → ℝ → ℝ) (T : ℝ → ℝ) (C : ℝ),
      (∀ i, AnalyticAt ℝ (corr i) 0) ∧ (∀ j : Fin d, mixedRow v w r e E H corr j =ᶠ[𝓝 0]
        (fun t => if j.val ≤ L then 0 else mixedRow v w r e E H new j t)) ∧
      AnalyticAt ℝ T 0 ∧ 0 < C ∧
      ((fun t => nextOutput v w r e E H new t - nextOutput v w r e E H corr t)
        =ᶠ[𝓝[>] 0] fun t => t^(min m n)*T t) ∧
      T 0 = (if m ≤ n then C*input L 0 else 0) + (if n ≤ m then out r 0 else 0) := by
  obtain ⟨corr,T,C,ha,hrows,hT,hC,read,coeff⟩ := descendant_comparison_pinned shape he hP v w hv hw
    m n E hE H old new hH h₀ ho hn input out hin hout inputReadings lowerReadings directReading
  exact ⟨corr,T,C,ha,hrows,hT,hC.1,read,coeff⟩

end
end MixedLoewner.RamifiedTrace
