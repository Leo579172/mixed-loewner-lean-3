import MixedLoewner.MovingKernel
import MixedLoewner.AnalyticTraceUniqueness
import MixedLoewner.AngularRecenter

/-! # Leading analytic response to the recentered input columns -/
open Filter Set MixedLoewner.Interpolation MixedLoewner.Moments
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- The complementary row first omitted from the rank-r Cauchy data. -/
def nextOutput {d : ℕ} (v w : Fin d → ℝ) (r e : ℕ) (E : ℝ)
    (H U : Fin d → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * normalizedIterate e E (H i) (U i) (d+r) t * v i^r

/-- Positive input multiplier at a fixed weight. The orthogonal polynomial
is selected using a zero test datum. Hence this number depends only on
the characteristic nodes, weights, rank and exponent, and is the same at
all moving centers and for all measured profiles. -/
def inputMultiplier {d L r : ℕ} (shape : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) : ℝ :=
  let p := (PureMode.pureIndicialMode shape v w hv hw E 0 hE).choose
  weightedPair v w p p * fallingFactor (E-L) (2*r+1)

theorem inputMultiplier_pos {d L r : ℕ} (shape : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) :
    0 < inputMultiplier shape v w hv hw E hE :=
  (PureMode.pureIndicialMode shape v w hv hw E 0 hE).choose_spec.2.2.2.1

/-- Actual normalized row data with one potentially nonzero central value
determine the first complementary coefficient, including the case of a
vanishing top coefficient. -/
theorem nextOutput_of_top_data_exact {d L r : ℕ} (shape : L+r+1=d)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree = r) (hp : OrthogonalBelow v w p)
    (e : ℕ) (E datum : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
    (H U F : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (row : ∀ j, (fun t => ∑ i, characteristicMatrix v w r j i *
      normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0] F j)
    (top : ∀ j : Fin d, F j 0 = if j.val = L then datum else 0) :
    nextOutput v w r e E H U 0 = weightedPair v w p p * fallingFactor (E-L) (2*r+1) * datum := by
  apply analytic_pure_trace_exact shape v w hv hw p hm hd hp e E datum hE H U h₀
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

theorem nextOutput_of_top_data {d L r : ℕ} (shape : L+r+1=d)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (e : ℕ) (E datum : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
    (H U F : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (row : ∀ j, (fun t => ∑ i, characteristicMatrix v w r j i *
      normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0] F j)
    (top : ∀ j : Fin d, F j 0 = if j.val = L then datum else 0) :
    ∃ C : ℝ, 0 < C ∧ nextOutput v w r e E H U 0 = C*datum := by
  obtain ⟨p,hm,hd,ho,hpos,_,_⟩ := PureMode.pureIndicialMode shape v w hv hw E datum hE
  exact ⟨_, hpos, nextOutput_of_top_data_exact shape v w hv hw p hm hd ho e E datum hE H U F h₀ row top⟩

/-- Input rows arising from recentering have the extra powers
`(L-l)(P-e)` below the highest row. Their analytic leading response therefore
depends only on the translated value of the highest angular derivative.
This theorem constructs the amplitudes; their existence is not an assumption. -/
theorem recentered_input_response {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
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
  have hs (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  obtain ⟨U,hu,row⟩ := analytic_mixed_trace (r := r) (by omega) he v w hv hw
    (fun j => mixedOrder d r j) (2*d-1) hs E (fun i => (Nat.cast_le.mpr (hs i)).trans hE)
    H F hH h₀ hF
  obtain ⟨C,hC,coeff⟩ := nextOutput_of_top_data shape v w hv hw e E (input L 0) hE H U F h₀ row top
  refine ⟨U,C,hu,hC,row,?_,coeff⟩
  unfold nextOutput
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hu i) _ _ _)).mul analyticAt_const

/-- For the old companion columns the extra weights are
`(r-a)(P-e)>0`. Subtracting the resulting mixed response therefore preserves
the leading coefficient of the directly translated output. -/
theorem recentered_output_response {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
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
  have hs (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  obtain ⟨U,hu,row⟩ := analytic_mixed_trace (r := r) (by omega) he v w hv hw
    (fun j => mixedOrder d r j) (2*d-1) hs E (fun i => (Nat.cast_le.mpr (hs i)).trans hE)
    H F hH h₀ hF
  obtain ⟨C,_,coeff⟩ := nextOutput_of_top_data shape v w hv hw e E 0 hE H U F h₀ row top
  refine ⟨U,hu,row,(hout r le_rfl).sub ?_,by rw [coeff, mul_zero, sub_zero]⟩
  unfold nextOutput
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hu i) _ _ _)).mul analyticAt_const

/-- If the coarse target lies below the normalized inversion domain by a
strictly positive grid distance `shift`, the actual trace data are inverted
at their valid normalization. Measured at the earlier target, the whole
correction acquires the extra factor `t^shift`; no lower-row vanishing
condition is required in this case. -/
theorem recentered_output_below_domain {d r e : ℕ} (hr : r < d)
    (he : 0 < e) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (shift : ℕ) (hs : 0 < shift)
    (H F : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hF : ∀ i, AnalyticAt ℝ (F i) 0) (Q : ℝ → ℝ) (hQ : AnalyticAt ℝ Q 0) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0) ∧
      (∀ j : Fin d, (fun t => ∑ i, characteristicMatrix v w r j i *
        normalizedIterate e E (H i) (U i) (mixedOrder d r j) t) =ᶠ[𝓝 0] F j) ∧
      AnalyticAt ℝ (fun t => Q t - t^shift*nextOutput v w r e E H U t) 0 ∧
      Q 0 - (0:ℝ)^shift*nextOutput v w r e E H U 0 = Q 0 := by
  have ho (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  obtain ⟨U,hu,row⟩ := analytic_mixed_trace hr.le he v w hv hw (fun j => mixedOrder d r j)
    (2*d-1) ho E (fun i => (Nat.cast_le.mpr (ho i)).trans hE) H F hH h₀ hF
  refine ⟨U,hu,row,hQ.sub ((analyticAt_id.pow shift).mul ?_),by simp [zero_pow hs.ne']⟩
  unfold nextOutput
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hu i) _ _ _)).mul analyticAt_const

end
end MixedLoewner.RamifiedTrace
