import MixedLoewner.MeasuredPhysicalMode

/-! # Identifying M5's correction with the actual cutoff projection -/
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Subtracting the complementary-data-only correction from a previously
fitted solution is exactly its cutoff projection. This removes the auxiliary
kernel from the M5 coefficient and identifies the actual pure rank. -/
theorem cutoff_next_of_correction {d L r e : ℕ} (shape : L+r+1=d) (he : 0<e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U corr K : Fin d → ℝ → ℝ)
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
  have ho (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by have hj := j.isLt; unfold mixedOrder; split <;> omega
  have matchD := analytic_trace_unique (r:=r) (by omega) he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (ho j)).trans hE) H D K hH h₀ hD hK eqr
  have nextD : nextOutput v w r e E H K =ᶠ[𝓝 0] nextOutput v w r e E H D := by
    filter_upwards [eventually_all.mpr (fun i => normalizedIterate_congr (H:=H i) (matchD i).symm e E (d+r))] with t ht
    simp [nextOutput,ht]
  exact nextD.trans (sub_output v w r e E H U corr hH hU hc)

/-- Apply the actual two-column comparison to a specified cutoff of the
descendant kernel.  All ties, including zero tied coefficient, are retained.
No unknown physical correction remains on the left-hand side. -/
theorem cutoff_m5_response {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m n : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H old U K : Fin d → ℝ → ℝ)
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
      T 0 = (if m ≤ n then inputMultiplier shape v w hv hw (E+(m:ℝ)/e)
                  (hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))*input L 0 else 0) +
             (if n ≤ m then out r 0 else 0) := by
  obtain ⟨corr,T,C,hc,eqr,hT,hC,fac,c0⟩ := descendant_comparison_pinned shape he hP v w hv hw m n E hE H old U hH h₀
    ho hU input out hin hout inputReadings lowerReadings directReading
  have selected := cutoff_next_of_correction shape he v w hv hw E hE H U corr K hH h₀ hU hc hK eqr inputs outputs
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
