import MixedLoewner.AngularChainEvaluation
import MixedLoewner.AngularGauge

/-! Ordinary derivatives of a function after a coordinate and amplitude
change. The triangular coefficient matrix has diagonal g·(τ′)^j. -/
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

/-- Coefficient of the i-th old derivative in D^m(g(F∘τ)). -/
def changeJet (g τ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => g
  | 0, _+1 => 0
  | m+1, 0 => deriv (changeJet g τ m 0)
  | m+1, i+1 => deriv (changeJet g τ m (i+1)) + deriv τ * changeJet g τ m i

theorem changeJet_above (g τ : ℝ → ℝ) (m i : ℕ) (h : m < i) : changeJet g τ m i = 0 := by
  induction m generalizing i with
  | zero => cases i <;> simp_all [changeJet]
  | succ m ih => cases i with
    | zero => omega
    | succ i => simp [changeJet,ih i (by omega),ih (i+1) (by omega)]

theorem changeJet_diag (g τ : ℝ → ℝ) (m : ℕ) (x : ℝ) : changeJet g τ m m x = g x * deriv τ x ^ m := by
  induction m with
  | zero => simp [changeJet]
  | succ m ih => simp only [changeJet,changeJet_above _ _ m (m+1) (by omega),deriv_zero,zero_add,
      Pi.mul_apply,ih,pow_succ]; ring

private theorem changeJet_regular {g τ : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (ht : AnalyticAt ℝ τ x) (m i : ℕ) : AnalyticAt ℝ (changeJet g τ m i) x := by
  induction m generalizing i with
  | zero => cases i <;> first | exact hg | exact analyticAt_const
  | succ m ih => cases i with
    | zero => exact (ih 0).deriv
    | succ i => exact (ih (i+1)).deriv.add (ht.deriv.mul (ih i))

private theorem changeJet_sum (g τ : ℝ → ℝ) (m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ range (m+2), changeJet g τ (m+1) i t * v i =
      (∑ i ∈ range (m+1), deriv (changeJet g τ m i) t * v i) +
      ∑ i ∈ range (m+1), changeJet g τ m i t * (v (i+1) * deriv τ t) := by
  let d (i : ℕ) := deriv (changeJet g τ m i) t
  let b (i : ℕ) := if i=0 then 0 else deriv τ t * changeJet g τ m (i-1) t
  have h (i : ℕ) : changeJet g τ (m+1) i t = d i + b i := by cases i <;> simp [d,b,changeJet]
  simp_rw [h,add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ]; simp [d,changeJet_above g τ m (m+1) (by omega)]
  · rw [Finset.sum_range_succ']; simp [b,mul_assoc,mul_comm,mul_left_comm]

/-- The exact triangular jet substitution on arbitrary real analytic germs. -/
theorem iterated_coordinate_product {g τ f : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (ht : AnalyticAt ℝ τ x) (hf : AnalyticAt ℝ f (τ x)) (m : ℕ) :
    iteratedDeriv m (fun z => g z*f (τ z)) x =
      ∑ i ∈ range (m+1), changeJet g τ m i x * iteratedDeriv i f (τ x) := by
  induction m generalizing x with
  | zero => simp [changeJet]
  | succ m ih =>
    have he : iteratedDeriv m (fun z => g z*f (τ z)) =ᶠ[𝓝 x] fun z =>
        ∑ i ∈ range (m+1), changeJet g τ m i z * iteratedDeriv i f (τ z) := by
      filter_upwards [hg.eventually_analyticAt,ht.eventually_analyticAt,ht.continuousAt.tendsto.eventually hf.eventually_analyticAt]
        with y hy hx hf'; exact ih hy hx hf'
    have hif (i : ℕ) : AnalyticAt ℝ (iteratedDeriv i f) (τ x) := by
      rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv i
    have hd := (HasDerivAt.sum (u:=range (m+1)) fun i _ =>
      (changeJet_regular hg ht m i).differentiableAt.hasDerivAt.mul
        ((hif i).differentiableAt.hasDerivAt.comp x ht.differentiableAt.hasDerivAt)).deriv
    rw [iteratedDeriv_succ,he.deriv_eq,changeJet_sum]
    change deriv (fun z => ∑ i ∈ range (m+1), changeJet g τ m i z * iteratedDeriv i f (τ z)) x = _
    convert hd.trans (Finset.sum_add_distrib ..) using 1
    simp only [Function.comp_apply,iteratedDeriv_succ]

/-- The full high jet of a function of exact leading monomial degree j,
under a coordinate change. Used to test differential operators by monomials. -/
theorem changeJet_test {g τ f : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (ht : AnalyticAt ℝ τ x) (hf : AnalyticAt ℝ f (τ x)) {j : ℕ}
    (htest : ∀ i, iteratedDeriv i f (τ x) = if i=j then 1 else 0) (m : ℕ) :
    iteratedDeriv m (fun z => g z*f (τ z)) x = changeJet g τ m j x := by
  rw [iterated_coordinate_product hg ht hf]
  simp_rw [htest,mul_ite,mul_one,mul_zero]
  by_cases h : j ≤ m
  · simp [Finset.mem_range,show j < m+1 by omega]
  · simp [Finset.mem_range,show ¬j<m+1 by omega,changeJet_above g τ m j (by omega)]

end MixedLoewner.AngularSubresultant
