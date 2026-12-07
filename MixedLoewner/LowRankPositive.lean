import MixedLoewner.RecenteredResponse

/-! Rank-sensitive positive response and convergent recentered inversion.
The normalization hypothesis is E >= d+r, not E >= 2*d-1.
This supports every retained rank r <= n-d at normalization E >= n.
No statement in this file asserts the still separate residual transport or
constructs the all-degree branch bound. -/

namespace MixedLoewner.PureMode
open Polynomial MixedLoewner.Interpolation MixedLoewner.Moments
open scoped BigOperators
noncomputable section
theorem pureData_unique_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (E datum : ℝ) (hE : ((d+r : ℕ) : ℝ) ≤ E)
    {u u' : Fin d → ℝ} (H : PureData v weights u L r E datum)
    (H' : PureData v weights u' L r E datum) : u = u' := by
  have hkernel : ∀ i, (u i-u' i) = 0 := by
    apply mixedRowsKernel (r := r) v weights (fun i => u i-u' i) hv hw
    · intro l hl
      have hl' : l ≤ L := by omega
      have hn : 0 < fallingFactor E l := fallingFactor_pos (le_trans (Nat.cast_le.mpr (by omega)) hE)
      have hr := (H.1 l hl').trans (H'.1 l hl').symm
      have hz : inputRow v u l = inputRow v u' l := mul_left_cancel₀ hn.ne' hr
      simpa [inputRow, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hz
    · intro a ha
      have hn : 0 < fallingFactor E (d+a) := fallingFactor_pos (le_trans (Nat.cast_le.mpr (by omega)) hE)
      have hr := (H.2 a ha).trans (H'.2 a ha).symm
      have hz : outputRow v weights u a = outputRow v weights u' a := mul_left_cancel₀ hn.ne' hr
      simpa [outputRow, mul_sub, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hz
  funext i
  exact sub_eq_zero.mp (hkernel i)

/-- The exact (M2) coefficient for *any* vector satisfying the indicial
equations. The proved uniqueness identifies the vector before evaluation.
This is a polynomial, not a Puiseux-convergence, assertion. -/
theorem firstOutputCoefficient_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = r) (orth : OrthogonalBelow v weights p)
    (E datum : ℝ) (hE : ((d+r : ℕ) : ℝ) ≤ E)
    (u : Fin d → ℝ) (Hs : PureData v weights u L r E datum) :
    fallingFactor E (d+r) * outputRow v weights u r =
     weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hL : (L : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
  have hcanon := solutionVector_pureData shape v weights hv p hm hd orth E datum hL
  rw [pureData_unique_lowRank shape v weights hv hw E datum hE Hs hcanon]
  unfold solutionVector
  rw [outputRow_scale v weights (fun i => p.eval (v i)), eval_outputRow]
  have hmom := monic_moment_eq_squared_norm v weights p hm orth
  rw [hd] at hmom
  rw [hmom, show d+r = L+(2*r+1) by omega, fallingFactor_add]
  have hnz := (fallingFactor_pos hL).ne'
  field_simp
  ring

/-- Existence and uniqueness of the pure indicial vector, together with
its exact positive multiplier. Only the node, weight, degree and exponent
conditions of the manuscript are inputs. -/
theorem pureIndicialMode_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (E datum : ℝ) (hE : ((d+r : ℕ) : ℝ) ≤ E) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = r ∧ OrthogonalBelow v weights p ∧
      0 < weightedPair v weights p p * fallingFactor (E-L) (2*r+1) ∧
      (∃! u : Fin d → ℝ, PureData v weights u L r E datum) ∧
      ∀ u, PureData v weights u L r E datum →
        fallingFactor E (d+r) * outputRow v weights u r =
          weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hr : r < Fintype.card (Fin d) := by simpa using (show r < d by omega)
  obtain ⟨p, hm, hd, ho⟩ := exists_monic_orthogonal v weights hv hw r hr.le
  refine ⟨p, hm, hd, ho, ?_, ?_, ?_⟩
  · have hsum : ((L+(2*r+1) : ℕ) : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
    rw [Nat.cast_add] at hsum
    have hes : ((2*r+1 : ℕ) : ℝ) ≤ E - ↑L := by
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      exact hsum
    exact mul_pos (squared_norm_pos v weights hv hw p hm.ne_zero (hd ▸ hr))
      (fallingFactor_pos hes)
  · have hL : (L : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
    have hc := solutionVector_pureData shape v weights hv p hm hd ho E datum hL
    exact ⟨_, hc, fun _ h => pureData_unique_lowRank shape v weights hv hw E datum hE h hc⟩
  · exact firstOutputCoefficient_lowRank shape v weights hv hw p hm hd ho E datum hE

end
end MixedLoewner.PureMode

namespace MixedLoewner.RamifiedTrace
open Filter Set MixedLoewner.Interpolation MixedLoewner.Moments
open scoped Topology BigOperators
noncomputable section

/-- The finite retained rank cap puts the effective normalization in the
positive response domain. -/
theorem retained_rank_threshold {d n r : ℕ} (hdn : d ≤ n) (hr : r ≤ n-d)
    {E : ℝ} (hE : (n:ℝ) ≤ E) : ((d+r:ℕ):ℝ) ≤ E := by
  exact (Nat.cast_le.mpr (show d+r ≤ n by omega)).trans hE

/-- Positive multiplier with only the rank-sensitive exponent threshold. -/
def inputMultiplier_lowRank {d L r : ℕ} (shape : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) : ℝ :=
  let p := (PureMode.pureIndicialMode_lowRank shape v w hv hw E 0 hE).choose
  weightedPair v w p p * fallingFactor (E-L) (2*r+1)

theorem inputMultiplier_lowRank_pos {d L r : ℕ} (shape : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E) :
    0 < inputMultiplier_lowRank shape v w hv hw E hE :=
  (PureMode.pureIndicialMode_lowRank shape v w hv hw E 0 hE).choose_spec.2.2.2.1

/-- In the old domain the new multiplier is exactly the existing one;
only the admissible range has changed. -/
theorem inputMultiplier_lowRank_eq {d L r : ℕ} (shape : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ)
    (hE : ((d+r:ℕ):ℝ) ≤ E) (hOld : ((2*d-1:ℕ):ℝ) ≤ E) :
    inputMultiplier_lowRank shape v w hv hw E hE = inputMultiplier shape v w hv hw E hOld := by
  let p₁ := (PureMode.pureIndicialMode_lowRank shape v w hv hw E 0 hE).choose
  let p₂ := (PureMode.pureIndicialMode shape v w hv hw E 0 hOld).choose
  have h₁ := (PureMode.pureIndicialMode_lowRank shape v w hv hw E 0 hE).choose_spec
  have h₂ := (PureMode.pureIndicialMode shape v w hv hw E 0 hOld).choose_spec
  obtain ⟨p,hp,unique⟩ := existsUnique_monic_orthogonal v w hv hw r
    (by simpa using (show r ≤ d by omega))
  have eq₁ : p₁=p := unique p₁ ⟨h₁.1,h₁.2.1,h₁.2.2.1⟩
  have eq₂ : p₂=p := unique p₂ ⟨h₂.1,h₂.2.1,h₂.2.2.1⟩
  change weightedPair v w p₁ p₁ * fallingFactor (E-L) (2*r+1) =
    weightedPair v w p₂ p₂ * fallingFactor (E-L) (2*r+1)
  rw [eq₁,eq₂]

theorem analytic_pure_trace_exact_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree = r) (hp : OrthogonalBelow v weights p)
    (e : ℕ) (E datum : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (hin : ∀ l ≤ L, (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i)
      = if l = L then datum else 0)
    (hout : ∀ a < r, (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) = 0) :
    (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+r) 0 * v i^r)
      = weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hi (l : ℕ) : (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i) =
      fallingFactor E l * PureMode.inputRow v (fun i => U i 0) l := by
    simp only [PureMode.inputRow, Finset.mul_sum, normalizedIterate_zero e E _ _ (h₀ _)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ho (a : ℕ) : (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) =
      fallingFactor E (d+a) * PureMode.outputRow v weights (fun i => U i 0) a := by
    simp only [PureMode.outputRow, Finset.mul_sum, normalizedIterate_zero e E _ _ (h₀ _)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (ho r).trans (PureMode.firstOutputCoefficient_lowRank shape v weights hv hw p hm hd hp E datum hE _
    ⟨fun l hl => (hi l).symm.trans (hin l hl), fun a ha => (ho a).symm.trans (hout a ha)⟩)

/-- Given pure normalized data for one mode, the next actual normalized output
has exactly the M2 coefficient. The hypotheses refer only to values of the
normalized input and output traces at the origin, so higher corrections are allowed. -/
theorem analytic_pure_trace_coefficient_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (e : ℕ) (E datum : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (hin : ∀ l ≤ L, (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i)
      = if l = L then datum else 0)
    (hout : ∀ a < r, (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) = 0) :
    ∃ C : ℝ, 0 < C ∧ (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+r) 0 * v i^r)
      = C*datum := by
  obtain ⟨p,hm,hd,ho,hpos,_,_⟩ := PureMode.pureIndicialMode_lowRank shape v weights hv hw E datum hE
  exact ⟨_, hpos, analytic_pure_trace_exact_lowRank shape v weights hv hw p hm hd ho e E datum hE H U h₀ hin hout⟩

theorem nextOutput_of_top_data_exact_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree = r) (hp : OrthogonalBelow v w p)
    (e : ℕ) (E datum : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H U F : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (row : ∀ j, (fun t => ∑ i, characteristicMatrix v w r j i *
      normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0] F j)
    (top : ∀ j : Fin d, F j 0 = if j.val = L then datum else 0) :
    nextOutput v w r e E H U 0 = weightedPair v w p p * fallingFactor (E-L) (2*r+1) * datum := by
  apply analytic_pure_trace_exact_lowRank shape v w hv hw p hm hd hp e E datum hE H U h₀
  · intro l hl
    let j : Fin d := ⟨l,by omega⟩
    have hj : j.val < d-r := by dsimp [j]; omega
    have hh := (row j).eq_of_nhds
    rw [top j] at hh
    calc
      _ = ∑ i, characteristicMatrix v w r j i *
          normalizedIterate e E (H i) (U i) (mixedOrder d r j) 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [characteristicMatrix,mixedOrder,if_pos hj]
        ring
      _ = _ := hh
  · intro a ha
    let j : Fin d := ⟨d-r+a,by omega⟩
    have hj : ¬ j.val < d-r := by dsimp [j]; omega
    have hindex : j.val-(d-r) = a := by dsimp [j]; omega
    have hne : j.val ≠ L := by dsimp [j]; omega
    have hh := (row j).eq_of_nhds
    rw [top j,if_neg hne] at hh
    calc
      _ = ∑ i, characteristicMatrix v w r j i *
          normalizedIterate e E (H i) (U i) (mixedOrder d r j) 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [characteristicMatrix,mixedOrder,if_neg hj,hindex]
        ring
      _ = _ := hh

theorem nextOutput_of_top_data_lowRank {d L r : ℕ} (shape : L+r+1=d)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (e : ℕ) (E datum : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H U F : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (row : ∀ j, (fun t => ∑ i, characteristicMatrix v w r j i *
      normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0] F j)
    (top : ∀ j : Fin d, F j 0 = if j.val = L then datum else 0) :
    ∃ C : ℝ, 0 < C ∧ nextOutput v w r e E H U 0 = C*datum := by
  obtain ⟨p,hm,hd,ho,hpos,_,_⟩ := PureMode.pureIndicialMode_lowRank shape v w hv hw E datum hE
  exact ⟨_, hpos, nextOutput_of_top_data_exact_lowRank shape v w hv hw p hm hd ho e E datum hE H U F h₀ row top⟩

/-- Input rows arising from recentering have the extra powers
`(L-l)(P-e)` below the highest row. Their analytic leading response therefore
depends only on the translated value of the highest angular derivative.
This theorem constructs the amplitudes; their existence is not an assumption. -/
theorem recentered_input_response_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (input : ℕ → ℝ → ℝ) (hin : ∀ j ≤ L, AnalyticAt ℝ (input j) 0) :
    ∃ (U : Fin d → ℝ → ℝ) (C : ℝ), (∀ i, AnalyticAt ℝ (U i) 0) ∧ 0 < C ∧
      (∀ j : Fin d, (fun t => ∑ i, characteristicMatrix v w r j i *
        normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0]
        (fun t => if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0)) ∧
      AnalyticAt ℝ (nextOutput v w r e E H U) 0 ∧
      nextOutput v w r e E H U 0 = C*input L 0 := by
  let F := fun (j : Fin d) (t : ℝ) => if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0
  have hF (j : Fin d) : AnalyticAt ℝ (F j) 0 := by
    by_cases hj : j.val ≤ L
    · simpa only [F,if_pos hj] using (analyticAt_id.pow ((L-j.val)*(P-e))).mul (hin j.val hj)
    · simp only [F,if_neg hj]; exact analyticAt_const
  have top (j : Fin d) : F j 0 = if j.val = L then input L 0 else 0 := by
    by_cases ht : j.val = L
    · simp [F,ht]
    by_cases hj : j.val ≤ L
    · have hexp : (L-j.val)*(P-e) ≠ 0 := mul_ne_zero (Nat.sub_pos_of_lt (lt_of_le_of_ne hj ht)).ne'
          (Nat.sub_pos_of_lt hP).ne'
      simp [F,ht,hj,hexp]
    · simp [F,hj,ht]
  have hs (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  obtain ⟨U,hu,row⟩ := analytic_mixed_trace (r := r) (by omega) he v w hv hw
    (fun j => mixedOrder d r j) (d+r) hs E (fun i => (Nat.cast_le.mpr (hs i)).trans hE)
    H F hH h₀ hF
  obtain ⟨C,hC,coeff⟩ := nextOutput_of_top_data_lowRank shape v w hv hw e E (input L 0) hE H U F h₀ row top
  refine ⟨U,C,hu,hC,row,?_,coeff⟩
  unfold nextOutput
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hu i) _ _ _)).mul analyticAt_const

/-- For the old companion columns the extra weights are
`(r-a)(P-e)>0`. Subtracting the resulting mixed response therefore preserves
the leading coefficient of the directly translated output. -/
theorem recentered_output_response_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((d+r:ℕ):ℝ) ≤ E)
    (H : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (out : ℕ → ℝ → ℝ) (hout : ∀ a ≤ r, AnalyticAt ℝ (out a) 0) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0) ∧
      (∀ j : Fin d, (fun t => ∑ i, characteristicMatrix v w r j i *
        normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0]
        (fun t => if j.val ≤ L then 0 else
          t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)) ∧
      AnalyticAt ℝ (fun t => out r t - nextOutput v w r e E H U t) 0 ∧
      out r 0 - nextOutput v w r e E H U 0 = out r 0 := by
  let F (j : Fin d) (t : ℝ) := if j.val ≤ L then 0 else
    t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t
  have hF (j : Fin d) : AnalyticAt ℝ (F j) 0 := by
    by_cases hj : j.val ≤ L
    · simp only [F,if_pos hj]; exact analyticAt_const
    · have hlt := j.isLt
      simp only [F,if_neg hj]
      exact (analyticAt_id.pow _).mul (hout _ (by omega))
  have top (j : Fin d) : F j 0 = if j.val = L then (0:ℝ) else 0 := by
    by_cases hj : j.val ≤ L
    · simp [F,hj]
    · have hlt := j.isLt
      have hexp : (r-(j.val-(L+1)))*(P-e) ≠ 0 :=
        mul_ne_zero (by omega) (Nat.sub_pos_of_lt hP).ne'
      simp [F,hj,hexp]
  have hs (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  obtain ⟨U,hu,row⟩ := analytic_mixed_trace (r := r) (by omega) he v w hv hw
    (fun j => mixedOrder d r j) (d+r) hs E (fun i => (Nat.cast_le.mpr (hs i)).trans hE)
    H F hH h₀ hF
  obtain ⟨C,_,coeff⟩ := nextOutput_of_top_data_lowRank shape v w hv hw e E 0 hE H U F h₀ row top
  refine ⟨U,hu,row,(hout r le_rfl).sub ?_,by rw [coeff, mul_zero, sub_zero]⟩
  unfold nextOutput
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hu i) _ _ _)).mul analyticAt_const


end
end MixedLoewner.RamifiedTrace
