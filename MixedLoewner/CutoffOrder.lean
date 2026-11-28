import MixedLoewner.RankCutoff

/-! # Lifting the measured order of a pure rank to every wave amplitude -/
open Filter
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- If the sole measured nonzero row of a pure mode is divisible by t^m,
then every wave amplitude is divisible by the same power.  The quotients
form a full shifted solution; their lower complementary rows vanish and
their top complementary row is the quotient of the measured row. -/
theorem pure_mode_of_measured_row {d e m : ℕ} (r : Fin d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H D : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hD : ∀ i, AnalyticAt ℝ (D i) 0) (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (row : ∀ j : Fin d, mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val = d-1 then t^m*C t else 0) :
    ∃ V : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (V i) 0) ∧
      (∀ i, D i =ᶠ[𝓝 0] fun t => t^m * V i t) ∧
      (∀ l<d-(r.val+1), inputTrace v l e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ a<r.val, nextOutput v w a e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] fun _ => 0) ∧
      (nextOutput v w r.val e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] C) := by
  let E' := E+(m:ℝ)/e
  let data := fun (j : Fin d) (t : ℝ) => if j.val = d-1 then C t else 0
  have hf (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact hC
    · exact analyticAt_const
  have hr := r.isLt
  have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have hE' : ((2*d-1:ℕ):ℝ) ≤ E' :=
    hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  obtain ⟨V,hV,sol⟩ := analytic_mixed_trace (r := r.val+1) (by omega) he v w hv hw _ (2*d-1) horder E'
    (fun j => (Nat.cast_le.mpr (horder j)).trans hE') H data hH h₀ hf
  have eqr (j : Fin d) : mixedRow v w (r.val+1) e E' H V j =ᶠ[𝓝 0] data j := sol j
  have fact := identify_shifted_fit (r:=r.val+1) (by omega) he v w hv hw m E hE H D V hH h₀ hD hV
    (by
      intro j
      filter_upwards [row j,nhdsWithin_le_nhds (eqr j)] with t h hs
      change mixedRow v w (r.val+1) e E H D j t = t^m * mixedRow v w (r.val+1) e E' H V j t
      rw [h,hs]
      by_cases hj : j.val = d-1 <;> simp [data,hj])
  have output (a : ℕ) (ha : a ≤ r.val) : nextOutput v w a e E' H V =ᶠ[𝓝 0]
      fun t => if a = r.val then C t else 0 := by
    let j : Fin d := ⟨d-(r.val+1)+a,by omega⟩
    have hj : d-(r.val+1) ≤ j.val := by dsimp [j]; omega
    have hj' : j.val-(d-(r.val+1)) = a := by dsimp [j]; omega
    have hlast : j.val = d-1 ↔ a = r.val := by dsimp [j]; omega
    simpa only [row_output _ _ _ _ _ j hj,hj',data,hlast] using eqr j
  have input (l : ℕ) (hl : l<d-(r.val+1)) :
      inputTrace v l e E' H V =ᶠ[𝓝 0] fun _ => 0 := by
    let j : Fin d := ⟨l,by omega⟩
    have hj : j.val<d-(r.val+1) := hl
    have hn : j.val ≠ d-1 := by dsimp [j]; omega
    simpa only [row_input _ _ _ _ _ j hj,data,if_neg hn] using eqr j
  exact ⟨V,hV,fact.1,input,fun a h => by simpa [h.ne] using output a h.le,by simpa using output _ le_rfl⟩

end
end MixedLoewner.RamifiedTrace
