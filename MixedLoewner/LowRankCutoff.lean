import MixedLoewner.RankCutoff

/-! # A finite retained family of characteristic cutoffs

The final cutoff at R is deliberately retained as a residual. Its first R
output traces vanish, but its amplitudes need not vanish. The normalization
E >= d+R is valid for every R <= n-d when E >= n.
-/
open Filter MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- The convergent projected kernels at exactly the retained ranks 0,...,R.
The first equals the original kernel as a germ; the final one is the
residual with all its prescribed low output traces zero. -/
theorem truncated_cutoff_family {d e R : ℕ} (hR : R < d) (he : 0 < e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((d+R:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ K : Fin (R+1) → Fin d → ℝ → ℝ, (∀ r i, AnalyticAt ℝ (K r i) 0) ∧
      (∀ r l, l < d-r.val → inputTrace v l e E H (K r) =ᶠ[𝓝 0] inputTrace v l e E H U) ∧
      (∀ r a, a < r.val → nextOutput v w a e E H (K r) =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) := by
  let data := fun (r : Fin (R+1)) (j : Fin d) (t : ℝ) =>
    if j.val < d-r.val then mixedRow v w r.val e E H U j t else 0
  have hf (r : Fin (R+1)) (j : Fin d) : AnalyticAt ℝ (data r j) 0 := by
    unfold data
    split_ifs
    · exact mixedRow_analytic v w _ _ _ _ _ hH hU _
    · exact analyticAt_const
  have ho (r : Fin (R+1)) (j : Fin d) : mixedOrder d r j ≤ d+R := by
    have hj := j.isLt
    have hr := r.isLt
    unfold mixedOrder
    split <;> omega
  choose K hK solve using fun (r : Fin (R+1)) => analytic_mixed_trace (r := r.val)
    (by have := r.isLt; omega) he v w hv hw _ (d+R) (ho r) E
    (fun j => (Nat.cast_le.mpr (ho r j)).trans hE) H (data r) hH h₀ (hf r)
  have eqrows (r : Fin (R+1)) (j : Fin d) : mixedRow v w r.val e E H (K r) j =ᶠ[𝓝 0] data r j := solve r j
  have input (r : Fin (R+1)) (l : ℕ) (hl : l < d-r.val) :
      inputTrace v l e E H (K r) =ᶠ[𝓝 0] inputTrace v l e E H U := by
    let j : Fin d := ⟨l,by omega⟩
    simpa only [data,if_pos (show j.val < d-r.val from hl),row_input _ _ _ _ _ j hl] using (eqrows r j)
  have output (r : Fin (R+1)) (a : ℕ) (ha : a < r.val) :
      nextOutput v w a e E H (K r) =ᶠ[𝓝 0] fun _ => 0 := by
    have hh := r.isLt
    let j : Fin d := ⟨d-r.val+a,by omega⟩
    have hj : d-r.val ≤ j.val := by dsimp [j]; omega
    have val : j.val-(d-r.val)=a := by dsimp [j]; omega
    simpa only [data,if_neg (not_lt.mpr hj),row_output _ _ _ _ _ j hj,val] using eqrows r j
  refine ⟨K,hK,input,output,?_⟩
  · apply analytic_trace_unique (r := 0) (Nat.zero_le _) he v w hv hw _ E
      (fun j => (Nat.cast_le.mpr (ho 0 j)).trans hE) H (K 0) U hH h₀ (hK 0) hU
    intro j
    have hj : j.val < d-(0 : Fin (R+1)).val := by simp
    simpa only [data,if_pos hj] using eqrows 0 j

end
end MixedLoewner.RamifiedTrace
