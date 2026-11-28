import MixedLoewner.RecenteredResponse

/-! # Uniqueness, superposition and change of normalization for fitted traces -/
open Filter MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- A normalized mixed trace row. -/
def mixedRow {d : ℕ} (v w : Fin d → ℝ) (r e : ℕ) (E : ℝ) (H U : Fin d → ℝ → ℝ)
    (j : Fin d) (t : ℝ) : ℝ :=
  ∑ i, characteristicMatrix v w r j i * normalizedIterate e E (H i) (U i) (mixedOrder d r j) t

theorem normalizedIterate_congr {U V H : ℝ → ℝ} (h : U =ᶠ[𝓝 0] V)
    (e : ℕ) (E : ℝ) (s : ℕ) :
    normalizedIterate e E H U s =ᶠ[𝓝 0] normalizedIterate e E H V s := by
  induction s with
  | zero => exact h
  | succ s ih =>
    filter_upwards [ih,ih.deriv] with t hv hd
    simp [normalizedIterate,hv,hd]

theorem normalizedIterate_add {U V H : ℝ → ℝ} (hu : AnalyticAt ℝ U 0)
    (hv : AnalyticAt ℝ V 0) (hh : AnalyticAt ℝ H 0) (e : ℕ) (E : ℝ) (s : ℕ) :
    normalizedIterate e E H (fun t => U t+V t) s =ᶠ[𝓝 0]
      fun t => normalizedIterate e E H U s t + normalizedIterate e E H V s t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let A := normalizedIterate e E H U s
    let B := normalizedIterate e E H V s
    have ha : AnalyticAt ℝ A 0 := normalizedIterate_analytic hh hu _ _ _
    have hb : AnalyticAt ℝ B 0 := normalizedIterate_analytic hh hv _ _ _
    filter_upwards [ih, ih.deriv, ha.eventually_analyticAt, hb.eventually_analyticAt] with t hval hd hat hbt
    change deriv _ t = deriv (fun t => A t+B t) t at hd
    rw [(HasDerivAt.add hat.differentiableAt.hasDerivAt hbt.differentiableAt.hasDerivAt).deriv] at hd
    simp only [normalizedIterate,hval,hd,A,B]
    ring

/-- Raising the ramified base exponent is equivalent to restoring the missing
monomial to the normalized amplitude. This commutes with all derivative orders. -/
theorem normalizedIterate_shift {U H : ℝ → ℝ} (hu : AnalyticAt ℝ U 0)
    (hh : AnalyticAt ℝ H 0) (e : ℕ) (E : ℝ) (m s : ℕ) :
    normalizedIterate e E H (fun t => t^m*U t) s =ᶠ[𝓝 0]
      fun t => t^m * normalizedIterate e (E+(m:ℝ)/e) H U s t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let V := normalizedIterate e (E+(m:ℝ)/e) H U s
    have hV : AnalyticAt ℝ V 0 := normalizedIterate_analytic hh hu _ _ _
    filter_upwards [ih,ih.deriv,hV.eventually_analyticAt] with t hv hd hAt
    change deriv _ t = deriv (fun t => t^m * V t) t at hd
    rw [((hasDerivAt_pow m t).mul hAt.differentiableAt.hasDerivAt).deriv] at hd
    have pow_identity : t*((m:ℝ)*t^(m-1)) = (m:ℝ)*t^m := by
      cases m with
      | zero => simp
      | succ m => simp [pow_succ]; ring
    simp only [normalizedIterate,hv,hd]
    change H t * ((E-s)*(t^m*V t) + (e:ℝ)⁻¹ * (t*((m:ℝ)*t^(m-1)*V t+t^m*deriv V t))) = _
    rw [mul_add t ((_ : ℝ)*_*(V t)) _, ← mul_assoc t _ (V t), pow_identity]
    change _ = t^m*(H t*((E+(m:ℝ)/e-s)*V t+(e:ℝ)⁻¹*(t*deriv V t)))
    ring

private theorem linear_row {d : ℕ} (K : Fin d → ℝ) (s e : ℕ) (E : ℝ)
    (H U V : Fin d → ℝ → ℝ) (hh : ∀ i, AnalyticAt ℝ (H i) 0)
    (hu : ∀ i, AnalyticAt ℝ (U i) 0) (hv : ∀ i, AnalyticAt ℝ (V i) 0) :
    (fun t => ∑ i, K i*normalizedIterate e E (H i) (fun t => U i t+V i t) s t) =ᶠ[𝓝 0]
    (fun t => (∑ i, K i*normalizedIterate e E (H i) (U i) s t) +
      (∑ i, K i*normalizedIterate e E (H i) (V i) s t)) := by
  filter_upwards [eventually_all.mpr fun i => normalizedIterate_add (hu i) (hv i) (hh i) e E s] with t ht
  simp only [ht,mul_add,Finset.sum_add_distrib]

/-- The next complementary trace is a sum of two linear responses: one driven
solely by the prescribed vertical input rows, and one driven solely by the
lower complementary rows. Subtracting the second from the actual trace is
exactly the first, as an equality of analytic germs. -/
theorem mixed_trace_superposition {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (E : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E) (H U : Fin d → ℝ → ℝ)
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
  have ho (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have horder (j : Fin d) : (mixedOrder d r j : ℝ) ≤ E := (Nat.cast_le.mpr (ho j)).trans hE
  obtain ⟨A,ha,ra⟩ := analytic_mixed_trace hr.le he v w hv hw _ (2*d-1) ho E horder H Idata hH h₀ hI
  obtain ⟨B,hb,rb⟩ := analytic_mixed_trace hr.le he v w hv hw _ (2*d-1) ho E horder H Odata hH h₀ hO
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

end
end MixedLoewner.RamifiedTrace
