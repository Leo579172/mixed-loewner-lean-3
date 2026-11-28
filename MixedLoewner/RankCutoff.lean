import MixedLoewner.DescendantComparison
import MixedLoewner.PhysicalModeMonomial

/-! # Cutoff projections and the trace which determines each pure rank -/
open Filter MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

def inputTrace {d : ℕ} (v : Fin d → ℝ) (l e : ℕ) (E : ℝ) (H U : Fin d → ℝ → ℝ) (t : ℝ) :=
  ∑ i, v i^l*barycentric v i * normalizedIterate e E (H i) (U i) l t

theorem row_input {d r e : ℕ} (v w : Fin d → ℝ) (E : ℝ) (H U : Fin d → ℝ → ℝ)
    (j : Fin d) (hj : j.val < d-r) :
    mixedRow v w r e E H U j = inputTrace v j.val e E H U := by
  funext t
  simp only [mixedRow,characteristicMatrix,mixedOrder,inputTrace,if_pos hj]

theorem row_output {d r e : ℕ} (v w : Fin d → ℝ) (E : ℝ) (H U : Fin d → ℝ → ℝ)
    (j : Fin d) (hj : d-r ≤ j.val) :
    mixedRow v w r e E H U j = nextOutput v w (j.val-(d-r)) e E H U := by
  funext t
  simp only [mixedRow,characteristicMatrix,mixedOrder,nextOutput,if_neg (not_lt.mpr hj)]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Unique projected kernel at each cutoff, simultaneously including the two
endpoints. Its low input traces agree with the original kernel and its low
complementary traces vanish. -/
theorem cutoff_family {d e : ℕ} (he : 0 < e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ K : Fin (d+1) → Fin d → ℝ → ℝ, (∀ r i, AnalyticAt ℝ (K r i) 0) ∧
      (∀ r l, l < d-r.val → inputTrace v l e E H (K r) =ᶠ[𝓝 0] inputTrace v l e E H U) ∧
      (∀ r a, a < r.val → nextOutput v w a e E H (K r) =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧ (∀ i, K (Fin.last d) i =ᶠ[𝓝 0] fun _ => 0) := by
  let data := fun (r : Fin (d+1)) (j : Fin d) (t : ℝ) =>
    if j.val < d-r.val then mixedRow v w r.val e E H U j t else 0
  have hf (r : Fin (d+1)) (j : Fin d) : AnalyticAt ℝ (data r j) 0 := by
    unfold data
    split_ifs
    · exact mixedRow_analytic v w _ _ _ _ _ hH hU _
    · exact analyticAt_const
  have ho (r : Fin (d+1)) (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  choose K hK solve using fun (r : Fin (d+1)) => analytic_mixed_trace (r := r.val)
    (Nat.le_of_lt_succ r.isLt) he v w hv hw _ (2*d-1) (ho r) E
    (fun j => (Nat.cast_le.mpr (ho r j)).trans hE) H (data r) hH h₀ (hf r)
  have eqrows (r : Fin (d+1)) (j : Fin d) : mixedRow v w r.val e E H (K r) j =ᶠ[𝓝 0] data r j := solve r j
  have input (r : Fin (d+1)) (l : ℕ) (hl : l < d-r.val) :
      inputTrace v l e E H (K r) =ᶠ[𝓝 0] inputTrace v l e E H U := by
    let j : Fin d := ⟨l,by omega⟩
    simpa only [data,if_pos (show j.val < d-r.val from hl),row_input _ _ _ _ _ j hl] using (eqrows r j)
  have output (r : Fin (d+1)) (a : ℕ) (ha : a < r.val) :
      nextOutput v w a e E H (K r) =ᶠ[𝓝 0] fun _ => 0 := by
    have hh := r.isLt
    let j : Fin d := ⟨d-r.val+a,by omega⟩
    have hj : d-r.val ≤ j.val := by dsimp [j]; omega
    have val : j.val-(d-r.val)=a := by dsimp [j]; omega
    simpa only [data,if_neg (not_lt.mpr hj),row_output _ _ _ _ _ j hj,val] using eqrows r j
  refine ⟨K,hK,input,output,?_,?_⟩
  · apply analytic_trace_unique (r := 0) (Nat.zero_le _) he v w hv hw _ E
      (fun j => (Nat.cast_le.mpr (ho 0 j)).trans hE) H (K 0) U hH h₀ (hK 0) hU
    intro j
    have hj : j.val < d-(0 : Fin (d+1)).val := by simp
    simpa only [data,if_pos hj] using eqrows 0 j
  · apply analytic_trace_unique (r := d) le_rfl he v w hv hw _ E
      (fun j => (Nat.cast_le.mpr (ho (Fin.last d) j)).trans hE) H (K (Fin.last d))
      (fun _ _ => 0) hH h₀ (hK _) (fun _ => analyticAt_const)
    intro j
    have eq' := eqrows (Fin.last d) j
    have hz (i : Fin d) (s : ℕ) : normalizedIterate e E (H i) (fun _ => 0) s = fun _ => 0 := by
      induction s with
      | zero => rfl
      | succ s ih => funext t; simp [normalizedIterate,ih]
    simpa only [data,Fin.val_last,Nat.sub_self,Nat.not_lt_zero,if_false,
      hz,mul_zero,Finset.sum_const_zero] using eq'

/-- The difference of neighboring cutoff projections is a rank-r mode. At
rank r+1 its *only* possibly nonzero Cauchy datum is the surviving rth
complementary trace, including the last possible rank r=d−1. -/
theorem cutoff_difference_rows {d e : ℕ} {r : Fin d} (v w : Fin d → ℝ) (E : ℝ)
    (H U A B : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0)
    (hA : ∀ i, AnalyticAt ℝ (A i) 0) (hB : ∀ i, AnalyticAt ℝ (B i) 0)
    (inA : ∀ l<d-r.val, inputTrace v l e E H A =ᶠ[𝓝 0] inputTrace v l e E H U)
    (inB : ∀ l<d-(r.val+1), inputTrace v l e E H B =ᶠ[𝓝 0] inputTrace v l e E H U)
    (outA : ∀ a<r.val, nextOutput v w a e E H A =ᶠ[𝓝 0] fun _ => 0)
    (outB : ∀ a<r.val+1, nextOutput v w a e E H B =ᶠ[𝓝 0] fun _ => 0)
    (j : Fin d) :
    mixedRow v w (r.val+1) e E H (fun i t => A i t-B i t) j =ᶠ[𝓝 0]
      fun t => if j.val = d-1 then nextOutput v w r.val e E H A t else 0 := by
  have hr := r.isLt
  have sub : mixedRow v w (r.val+1) e E H (fun i t => A i t-B i t) j =ᶠ[𝓝 0]
      fun t => mixedRow v w (r.val+1) e E H A j t - mixedRow v w (r.val+1) e E H B j t :=
    sub_row _ e _ E H A B hH hA hB
  apply sub.trans
  by_cases hj : j.val < d-(r.val+1)
  · have hn : j.val ≠ d-1 := by omega
    rw [row_input _ _ _ _ _ j hj,row_input _ _ _ _ _ j hj]
    filter_upwards [inA _ (by omega : j.val < d-r.val),inB _ hj] with t a b
    simp [a,b,hn]
  · have hlt := j.isLt
    let a := j.val-(d-(r.val+1))
    have ha : a < r.val+1 := by dsimp [a]; omega
    rw [row_output _ _ _ _ _ j (le_of_not_gt hj),row_output _ _ _ _ _ j (le_of_not_gt hj)]
    by_cases hlast : j.val = d-1
    · have heq : a = r.val := by dsimp [a]; omega
      filter_upwards [outB _ ha] with t h
      change nextOutput v w a e E H A t - nextOutput v w a e E H B t = _
      rw [h,sub_zero,if_pos hlast,heq]
    · have alt : a < r.val := by dsimp [a]; omega
      filter_upwards [outA _ alt,outB _ ha] with t h1 h2
      change nextOutput v w a e E H A t - nextOutput v w a e E H B t = _
      rw [h1,h2,sub_self,if_neg hlast]

end
end MixedLoewner.RamifiedTrace
