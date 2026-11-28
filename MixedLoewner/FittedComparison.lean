import MixedLoewner.KernelAtNewCenter

/-! # Identifying fitted trace responses across ramified base weights -/
open Filter Set MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem analytic_germ_of_right {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : f =ᶠ[𝓝[>] 0] g) : f =ᶠ[𝓝 0] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  exact h.frequently.filter_mono (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))

theorem mixedRow_analytic {d : ℕ} (v w : Fin d → ℝ) (r e : ℕ) (E : ℝ)
    (H U : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (j : Fin d) : AnalyticAt ℝ (mixedRow v w r e E H U j) 0 := by
  unfold mixedRow
  apply Finset.analyticAt_sum
  intro i _
  exact analyticAt_const.mul (normalizedIterate_analytic (hH i) (hU i) _ _ _)

private theorem shift_row {d : ℕ} (c : Fin d → ℝ) (e s m : ℕ) (E : ℝ) (H V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0) :
    (fun t => ∑ i, c i*normalizedIterate e E (H i) (fun x => x^m*V i x) s t) =ᶠ[𝓝 0]
    (fun t => t^m * ∑ i, c i*normalizedIterate e (E+(m:ℝ)/e) (H i) (V i) s t) := by
  filter_upwards [eventually_all.mpr fun i => normalizedIterate_shift (hV i) (hH i) e E m s] with t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht i]
  ring

/-- If the measured mixed rows of a lower-weight fit agree on the positive ray
with the rows of a higher-weight solution, then both are the very same analytic
amplitudes after restoring the common power. Their next actual output agrees
with that weight and coefficient. -/
theorem identify_shifted_fit {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (actualRows : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
        (fun t => t^m * mixedRow v w r e (E+(m:ℝ)/e) H V j t)) :
    (∀ i, U i =ᶠ[𝓝 0] fun t => t^m * V i t) ∧
      nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m * nextOutput v w r e (E+(m:ℝ)/e) H V t := by
  let W := fun i t => t^m * V i t
  have hW (i : Fin d) : AnalyticAt ℝ (W i) 0 := (analyticAt_id.pow m).mul (hV i)
  have hs (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have ha (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝 0] mixedRow v w r e E H W j := by
    have col := (shift_row (characteristicMatrix v w r j) e (mixedOrder d r j) m E H V hH hV).symm
    exact analytic_germ_of_right (mixedRow_analytic v w r e E H U hH hU j)
      (mixedRow_analytic v w r e E H W hH hW j) ((actualRows j).trans (col.filter_mono nhdsWithin_le_nhds))
  have amplitude := analytic_trace_unique hr he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (hs j)).trans hE) H U W hH h₀ hU hW ha
  refine ⟨amplitude,?_⟩
  have hnext := shift_row (fun i => w i*v i^r) e (d+r) m E H V hH hV
  filter_upwards [hnext,eventually_all.mpr fun i => normalizedIterate_congr (H := H i) (amplitude i) e E (d+r)] with t ht hcols
  simp only [nextOutput,hcols]
  simp_rw [show ∀ (i : Fin d) (x : ℝ), w i*x*v i^r = (w i*v i^r)*x by intros; ring]
  exact ht

/-- An actual rank-r fit at the original base whose measured input rows have
the recentered angular profiles has a next complementary output with the
corresponding leading sign after removing the common grid shift. -/
theorem fitted_recentered_input_pinned {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (input : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      (nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m*R t) ∧
      R 0 = inputMultiplier shape v w hv hw (E+(m:ℝ)/e)
        (hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) * input L 0 := by
  have hE' := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  obtain ⟨V,C,hV,hC,row,hR,coeff⟩ := recentered_input_response shape he hP v w hv hw
    (E+(m:ℝ)/e) hE' H hH h₀ input hin
  have hmeas (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
      (fun t => t^m*mixedRow v w r e (E+(m:ℝ)/e) H V j t) := by
    filter_upwards [measured j, nhdsWithin_le_nhds (row j)] with t ht hr
    change _ = t^m * (∑ i, _)
    rw [ht,hr]
  obtain ⟨_,hrows⟩ := identify_shifted_fit (by omega) he v w hv hw m E hE H U V hH h₀ hU hV hmeas
  let dat := fun (j : Fin d) (t : ℝ) => if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0
  have face (j : Fin d) : dat j 0 = if j.val = L then input L 0 else 0 := by
    by_cases ht : j.val = L
    · simp [dat,ht]
    by_cases hj : j.val ≤ L
    · have hexp := mul_ne_zero (Nat.sub_pos_of_lt (lt_of_le_of_ne hj ht)).ne' (Nat.sub_pos_of_lt hP).ne'
      simp [dat,ht,hj,hexp]
    · simp [dat,hj,ht]
  let spec := PureMode.pureIndicialMode shape v w hv hw (E+(m:ℝ)/e) 0 hE'
  obtain ⟨hm,hd,orth,_⟩ := spec.choose_spec
  exact ⟨_,hR,hrows,nextOutput_of_top_data_exact shape v w hv hw spec.choose hm hd orth e _ _ hE' H V dat h₀ row face⟩

theorem fitted_recentered_input {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (input : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then t^((L-j.val)*(P-e))*input j.val t else 0))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      (nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m*R t) ∧
      ∃ C : ℝ, 0 < C ∧ R 0 = C*input L 0 := by
  obtain ⟨R,hR,read,coeff⟩ := fitted_recentered_input_pinned shape he hP v w hv hw m E hE H U hH h₀ hU input hin measured
  exact ⟨R,hR,read,_,inputMultiplier_pos ..,coeff⟩

/-- Companion-side M5 for an existing correction fit in the range where
the comparison base is admissible. -/
theorem fitted_recentered_output {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1) (hU : ∀ i, AnalyticAt ℝ (U i) 0)
    (out : ℕ → ℝ → ℝ) (hout : ∀ l ≤ r, AnalyticAt ℝ (out l) 0)
    (measured : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] (fun t =>
      t^m * (if j.val ≤ L then 0 else t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t))) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = out r 0 ∧
      (fun t => t^m*out r t - nextOutput v w r e E H U t) =ᶠ[𝓝 0] fun t => t^m*R t := by
  have hE' := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  obtain ⟨V,hV,row,hR,coeff⟩ := recentered_output_response shape he hP v w hv hw
    (E+(m:ℝ)/e) hE' H hH h₀ out hout
  have hmeas (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
      (fun t => t^m*mixedRow v w r e (E+(m:ℝ)/e) H V j t) := by
    filter_upwards [measured j, nhdsWithin_le_nhds (row j)] with t ht hr
    change _ = t^m * (∑ i, _)
    rw [ht,hr]
  obtain ⟨_,hrows⟩ := identify_shifted_fit (by omega) he v w hv hw m E hE H U V hH h₀ hU hV hmeas
  refine ⟨_,hR,coeff,?_⟩
  filter_upwards [hrows] with t ht
  rw [ht]
  ring

end
end MixedLoewner.RamifiedTrace
