import MixedLoewner.LowRankModes
import MixedLoewner.LowRankPositive
import MixedLoewner.CutoffM5

/-! # Rank-sensitive fitted responses and the two-column comparison

The correction is constructed by convergent mixed-trace inversion at
`E ≥ d+r`. The coefficient is evaluated on the actual fitted amplitudes,
including cancellation when the two input weights tie. This is the M5
calculation used by the retained part of the truncated decomposition.
-/
open Filter Set MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section
open private linear_row from MixedLoewner.TraceSuperposition

/-- Only the derivative orders present in the retained mixed rows are
required to identify an existing fit with a shifted one. -/
theorem identify_shifted_fit_lowRank {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (actualRows : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
        (fun t => t^m * mixedRow v w r e (E+(m:ℝ)/e) H V j t)) :
    (∀ i, U i =ᶠ[𝓝 0] fun t => t^m * V i t) ∧
      nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m * nextOutput v w r e (E+(m:ℝ)/e) H V t := by
  have hs (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  exact identify_shifted_fit_bounded hr he v w hv hw m E hE hs H U V hH h₀ hU hV actualRows

theorem mixed_trace_superposition_lowRank {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ A B : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (A i) 0 ∧ AnalyticAt ℝ (B i) 0) ∧
      (∀ j, mixedRow v w r e E H A j =ᶠ[𝓝 0]
        (fun t => if j.val < d-r then mixedRow v w r e E H U j t else 0)) ∧
      (∀ j, mixedRow v w r e E H B j =ᶠ[𝓝 0]
        (fun t => if j.val < d-r then 0 else mixedRow v w r e E H U j t)) ∧
      (∀ i, U i =ᶠ[𝓝 0] fun t => A i t + B i t) ∧
      (fun t => nextOutput v w r e E H U t - nextOutput v w r e E H B t) =ᶠ[𝓝 0]
        nextOutput v w r e E H A := by
  let F := mixedRow v w r e E H U
  have hF (j : Fin d) : AnalyticAt ℝ (F j) 0 := by
    dsimp [F,mixedRow]
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (normalizedIterate_analytic (hH i) (hU i) _ _ _)
  let Idata := fun (j : Fin d) (t : ℝ) => if j.val < d-r then F j t else 0
  let Odata := fun (j : Fin d) (t : ℝ) => if j.val < d-r then 0 else F j t
  have hI (j : Fin d) : AnalyticAt ℝ (Idata j) 0 := by
    unfold Idata
    split_ifs <;> first | exact hF j | exact analyticAt_const
  have hO (j : Fin d) : AnalyticAt ℝ (Odata j) 0 := by
    unfold Odata
    split_ifs <;> first | exact hF j | exact analyticAt_const
  have ho (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have horder (j : Fin d) : (mixedOrder d r j : ℝ) ≤ E := (Nat.cast_le.mpr (ho j)).trans hE
  obtain ⟨A,ha,ra⟩ := analytic_mixed_trace hr.le he v w hv hw _ (d+r) ho E horder H Idata hH h₀ hI
  obtain ⟨B,hb,rb⟩ := analytic_mixed_trace hr.le he v w hv hw _ (d+r) ho E horder H Odata hH h₀ hO
  have same := analytic_trace_unique hr.le he v w hv hw _ E horder H U (fun i t => A i t+B i t)
    hH h₀ hU (fun i => (ha i).add (hb i)) (fun j => by
      have hl := linear_row (characteristicMatrix v w r j) (mixedOrder d r j) e E H A B hH ha hb
      filter_upwards [hl,ra j,rb j] with t ht hai hbi
      simp only [ht,hai,hbi,Idata,Odata]
      split_ifs <;> simp [F,mixedRow])
  refine ⟨A,B,fun i => ⟨ha i,hb i⟩,ra,rb,same,?_⟩
  have hl := linear_row (fun i => w i*v i^r) (d+r) e E H A B hH ha hb
  filter_upwards [hl,eventually_all.mpr fun i => normalizedIterate_congr (H := H i) (same i) e E (d+r)] with t ht heq
  simp only [nextOutput,heq]
  simp_rw [show ∀ (i : Fin d) (x : ℝ), w i*x*v i^r = (w i*v i^r)*x by intros; ring]
  exact sub_eq_iff_eq_add.mpr ht


theorem fitted_recentered_input_pinned_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (input : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      (nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m*R t) ∧
      R 0 = inputMultiplier_lowRank shape v w hv hw (E+(m:ℝ)/e)
        (hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) * input L 0 := by
  have hE' := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  obtain ⟨V,C,hV,hC,row,hR,coeff⟩ := recentered_input_response_lowRank shape he hP v w hv hw
    (E+(m:ℝ)/e) hE' H hH h₀ input hin
  have hmeas (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
      (fun t => t^m*mixedRow v w r e (E+(m:ℝ)/e) H V j t) := by
    filter_upwards [measured j, nhdsWithin_le_nhds (row j)] with t ht hr
    change _ = t^m * (∑ i, _)
    rw [ht,hr]
  obtain ⟨_,hrows⟩ := identify_shifted_fit_lowRank (by omega) he v w hv hw m E hE H U V hH h₀ hU hV hmeas
  let dat := fun (j : Fin d) (t : ℝ) => if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0
  have face (j : Fin d) : dat j 0 = if j.val = L then input L 0 else 0 := by
    by_cases ht : j.val = L
    · simp [dat,ht]
    by_cases hj : j.val ≤ L
    · have hexp := mul_ne_zero (Nat.sub_pos_of_lt (lt_of_le_of_ne hj ht)).ne' (Nat.sub_pos_of_lt hP).ne'
      simp [dat,ht,hj,hexp]
    · simp [dat,hj,ht]
  let spec := PureMode.pureIndicialMode_lowRank shape v w hv hw (E+(m:ℝ)/e) 0 hE'
  obtain ⟨hm,hd,orth,_⟩ := spec.choose_spec
  exact ⟨_,hR,hrows,nextOutput_of_top_data_exact_lowRank shape v w hv hw spec.choose hm hd orth e _ _ hE' H V dat h₀ row face⟩

theorem fitted_recentered_input_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (input : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      (nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m*R t) ∧
      ∃ C : ℝ, 0 < C ∧ R 0 = C*input L 0 := by
  obtain ⟨R,hR,read,coeff⟩ := fitted_recentered_input_pinned_lowRank shape he hP v w hv hw m E hE H U hH h₀ hU input hin measured
  exact ⟨R,hR,read,_,inputMultiplier_lowRank_pos ..,coeff⟩

/-- Companion-side M5 for an existing correction fit in the range where
the comparison base is admissible. -/
theorem fitted_recentered_output_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (out : ℕ → ℝ → ℝ) (hout : ∀ l ≤ r, AnalyticAt ℝ (out l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then 0 else t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = out r 0 ∧
      (fun t => t^m*out r t - nextOutput v w r e E H U t) =ᶠ[𝓝 0] fun t => t^m*R t := by
  have hE' := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  obtain ⟨V,hV,row,hR,coeff⟩ := recentered_output_response_lowRank shape he hP v w hv hw
    (E+(m:ℝ)/e) hE' H hH h₀ out hout
  have hmeas (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
      (fun t => t^m*mixedRow v w r e (E+(m:ℝ)/e) H V j t) := by
    filter_upwards [measured j, nhdsWithin_le_nhds (row j)] with t ht hr
    change _ = t^m * (∑ i, _)
    rw [ht,hr]
  obtain ⟨_,hrows⟩ := identify_shifted_fit_lowRank (by omega) he v w hv hw m E hE H U V hH h₀ hU hV hmeas
  refine ⟨_,hR,coeff,?_⟩
  filter_upwards [hrows] with t ht
  rw [ht]
  ring


theorem descendant_comparison_pinned_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H old new : Fin d → ℝ → ℝ)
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
      AnalyticAt ℝ T 0 ∧ (0 < C ∧ ∀ heig : ((d+r:ℕ):ℝ) ≤ E+(m:ℝ)/e,
        C = inputMultiplier_lowRank shape v w hv hw (E+(m:ℝ)/e) heig) ∧
      ((fun t => nextOutput v w r e E H new t - nextOutput v w r e E H corr t)
        =ᶠ[𝓝[>] 0] fun t => t^(min m n)*T t) ∧
      T 0 = (if m ≤ n then C*input L 0 else 0) + (if n ≤ m then out r 0 else 0) := by
  have hl (j : Fin d) : j.val < d-r ↔ j.val ≤ L := by omega
  obtain ⟨A,B,hab,ra,rb,_,sumOld⟩ := mixed_trace_superposition_lowRank (r := r) (by omega) he v w hv hw E hE H old hH h₀ ho
  obtain ⟨A',B',hab',ra',rb',_,sumNew⟩ := mixed_trace_superposition_lowRank (r := r) (by omega) he v w hv hw E hE H new hH h₀ hn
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
  obtain ⟨R,hR,rVal,rc⟩ := fitted_recentered_input_pinned_lowRank shape he hP v w hv hw m E hE H D hH h₀ hD input hin di
  have heig := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  let C := inputMultiplier_lowRank shape v w hv hw (E+(m:ℝ)/e) heig
  have hC : 0 < C := inputMultiplier_lowRank_pos .. 
  have oo (j : Fin d) : mixedRow v w r e E H B j =ᶠ[𝓝[>] 0] fun t =>
      t^n * (if j.val ≤ L then 0 else t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t) := by
    by_cases hj : j.val ≤ L
    · simpa only [hl j,if_pos hj,mul_zero] using (rb j).filter_mono nhdsWithin_le_nhds
    · simpa only [hl j,if_neg hj] using ((rb j).filter_mono nhdsWithin_le_nhds).trans
        (by simpa only [hl j,if_neg hj] using lowerReadings j (lt_of_not_ge hj))
  obtain ⟨S,hS,sc,sVal⟩ := fitted_recentered_output_lowRank shape he hP v w hv hw n E hE H B hH h₀ (fun i => (hab i).2)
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

theorem descendant_comparison_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H old new : Fin d → ℝ → ℝ)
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
  obtain ⟨corr,T,C,ha,hrows,hT,hC,read,coeff⟩ := descendant_comparison_pinned_lowRank shape he hP v w hv hw
    m n E hE H old new hH h₀ ho hn input out hin hout inputReadings lowerReadings directReading
  exact ⟨corr,T,C,ha,hrows,hT,hC.1,read,coeff⟩


theorem cutoff_next_of_correction_lowRank {d L r e : ℕ} (shape : L+r+1=d) (he : 0<e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H U corr K : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0=1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hc : ∀ i, AnalyticAt ℝ (corr i) 0) (hK : ∀ i, AnalyticAt ℝ (K i) 0)
    (correct : ∀ j : Fin d, mixedRow v w r e E H corr j =ᶠ[𝓝 0] fun t =>
      if j.val ≤ L then 0 else mixedRow v w r e E H U j t)
    (inputs : ∀ j<d-r, inputTrace v j e E H K =ᶠ[𝓝 0] inputTrace v j e E H U)
    (outputs : ∀ j<r, nextOutput v w j e E H K =ᶠ[𝓝 0] fun _ => 0) :
    nextOutput v w r e E H K =ᶠ[𝓝 0] fun t => nextOutput v w r e E H U t - nextOutput v w r e E H corr t := by
  let D := fun i t => U i t-corr i t
  have hD (i) : AnalyticAt ℝ (D i) 0 := (hU i).sub (hc i)
  have eqr (j : Fin d) : mixedRow v w r e E H D j =ᶠ[𝓝 0] mixedRow v w r e E H K j := by
    have sub : mixedRow v w r e E H D j =ᶠ[𝓝 0] fun t => mixedRow v w r e E H U j t - mixedRow v w r e E H corr j t :=
      sub_row _ e _ E H U corr hH hU hc
    by_cases hj : j.val ≤ L
    · have jl : j.val < d-r := by omega
      filter_upwards [sub,correct j,inputs _ jl] with t h hcorr hinput
      rw [h,hcorr,if_pos hj,sub_zero,row_input _ _ _ _ _ j jl,row_input _ _ _ _ _ j jl,hinput]
    · have jl : d-r ≤ j.val := by omega
      have hlt := j.isLt
      have ja : j.val-(d-r)<r := by omega
      filter_upwards [sub,correct j,outputs _ ja] with t h hcorr hout
      rw [h,hcorr,if_neg hj,sub_self,row_output _ _ _ _ _ j jl,hout]
  have ho (j : Fin d) : mixedOrder d r j ≤ d+r := by have hj := j.isLt; unfold mixedOrder; split <;> omega
  have matchD := analytic_trace_unique (r:=r) (by omega) he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (ho j)).trans hE) H D K hH h₀ hD hK eqr
  have nextD : nextOutput v w r e E H K =ᶠ[𝓝 0] nextOutput v w r e E H D := by
    filter_upwards [eventually_all.mpr (fun i => normalizedIterate_congr (H:=H i) (matchD i).symm e E (d+r))] with t ht
    simp [nextOutput,ht]
  exact nextD.trans (sub_output v w r e E H U corr hH hU hc)

/-- Apply the actual two-column comparison to a specified cutoff of the
descendant kernel.  All ties, including zero tied coefficient, are retained.
No unknown physical correction remains on the left-hand side. -/
theorem cutoff_m5_response_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) (H old U K : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0=1)
    (ho : ∀ i, AnalyticAt ℝ (old i) 0) (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hK : ∀ i, AnalyticAt ℝ (K i) 0)
    (inputs : ∀ j<d-r, inputTrace v j e E H K =ᶠ[𝓝 0] inputTrace v j e E H U)
    (outputs : ∀ j<r, nextOutput v w j e E H K =ᶠ[𝓝 0] fun _ => 0)
    (input out : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (hout : ∀ l ≤ r, AnalyticAt ℝ (out l) 0)
    (inputReadings : ∀ j : Fin d, j.val ≤ L →
      (fun t => mixedRow v w r e E H U j t - mixedRow v w r e E H old j t) =ᶠ[𝓝[>] 0]
        (fun t => t^m*(t^((L-j.val)*(P-e))*input j.val t)))
    (lowerReadings : ∀ j : Fin d, L < j.val → mixedRow v w r e E H old j =ᶠ[𝓝[>] 0]
      (fun t => t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (directReading : nextOutput v w r e E H old =ᶠ[𝓝[>] 0] fun t => t^n*out r t) :
    ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧ (nextOutput v w r e E H K =ᶠ[𝓝 0] fun t => t^(min m n)*T t) ∧
      T 0 = (if m ≤ n then inputMultiplier_lowRank shape v w hv hw (E+(m:ℝ)/e)
                  (hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))*input L 0 else 0) +
             (if n ≤ m then out r 0 else 0) := by
  obtain ⟨corr,T,C,hc,eqr,hT,hC,fac,c0⟩ := descendant_comparison_pinned_lowRank shape he hP v w hv hw m n E hE H old U hH h₀
    ho hU input out hin hout inputReadings lowerReadings directReading
  have selected := cutoff_next_of_correction_lowRank shape he v w hv hw E hE H U corr K hH h₀ hU hc hK eqr inputs outputs
  have ha : AnalyticAt ℝ (nextOutput v w r e E H K) 0 := by
    unfold nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hK i) _ _ _)).mul analyticAt_const
  refine ⟨T,hT,analytic_germ_of_right ha ((analyticAt_id.pow _).mul hT)
    ((selected.filter_mono nhdsWithin_le_nhds).trans fac),?_⟩
  rw [c0,hC.2 (hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))]

end
end MixedLoewner.RamifiedTrace
