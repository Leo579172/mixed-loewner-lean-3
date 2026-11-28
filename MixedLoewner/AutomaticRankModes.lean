import MixedLoewner.MeasuredPhysicalMode
import MixedLoewner.RankFace

/-! # Every actual mixed fit splits into zero or signed rank modes -/
open Filter MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Starting only with an analytic characteristic kernel on a moving
center, build a telescoping family from its input amplitudes to zero.
Every difference either vanishes or has an actual nonzero rank-monomial
leading term on every strictly finer scale. The radial shift and the signed
coefficient are obtained by taking the order of one measured analytic row. -/
theorem automatic_rank_modes {d e k : ℕ} (he : 0 < e) (hk : e*(2*d-1) ≤ k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (U : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ K : Fin (d+1) → Fin d → ℝ → ℝ, (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
      (∀ R j, j<d-R.val → inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U) ∧
      (∀ R j, j<R.val → nextOutput v w j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧
      (∀ i, K (Fin.last d) i =ᶠ[𝓝 0] fun _ => 0) ∧
      ∀ r : Fin d, let D := fun i t => K r.castSucc i t - K r.succ i t
        (∀ i, D i =ᶠ[𝓝 0] fun _ => 0) ∨
        ∃ (m : ℕ) (c : ℝ) (φ : Fin d → ℝ → ℝ), c ≠ 0 ∧ (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (φ i) x) ∧
          (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*D i t) ∧
          ∀ δ : ℕ, 0 < δ → ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a) = a^r.val*c ∧
            Carries (centerHeight B e) e (e+δ) (k+m-e*d+δ*r.val) a (characteristicY v w (kernel v φ)) G := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((2*d-1:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0 = 1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨K,hK,inputs,outputs,first,last⟩ := cutoff_family he v w hv hw E hE H U hH h₀ hU
  refine ⟨K,hK,inputs,outputs,first,last,fun r => ?_⟩
  let D := fun i t => K r.castSucc i t - K r.succ i t
  let T := nextOutput v w r.val e E H (K r.castSucc)
  have hT : AnalyticAt ℝ T 0 := by
    unfold T nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hK _ i) _ _ _)).mul analyticAt_const
  have hD (i) : AnalyticAt ℝ (D i) 0 := (hK _ i).sub (hK _ i)
  have row (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝 0] fun t => if j.val = d-1 then T t else 0 :=
    cutoff_difference_rows (r:=r) v w E H U (K r.castSucc) (K r.succ) hH (hK _) (hK _)
      (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  by_cases hz : ∀ᶠ t in 𝓝 0, T t = 0
  · left
    have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ 2*d-1 := by
      have hj := j.isLt
      unfold mixedOrder
      split <;> omega
    have hr := r.isLt
    apply analytic_trace_unique (r:=r.val+1) (by omega) he v w hv hw _ E
      (fun j => (Nat.cast_le.mpr (horder j)).trans hE) H D (fun _ _ => 0) hH h₀ hD (fun _ => analyticAt_const)
    intro j
    have zer (i : Fin d) (n : ℕ) : normalizedIterate e E (H i) (fun _ => 0) n = fun _ => 0 := by
      induction n with
      | zero => rfl
      | succ n ih => funext t; simp [normalizedIterate,ih]
    filter_upwards [row j,hz] with t ht hzero
    change mixedRow v w (r.val+1) e E H D j t = _
    rw [ht,hzero]
    simp [zer]
  · right
    obtain ⟨m,C,hC,cne,fac⟩ := hT.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have read (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝[>] 0]
        fun t => if j.val = d-1 then t^m*C t else 0 := by
      filter_upwards [nhdsWithin_le_nhds (row j),nhdsWithin_le_nhds fac] with t h ht
      simp only [h,ht,sub_zero,smul_eq_mul]
    obtain ⟨φ,regular,pull,charts⟩ := measured_physical_mode r he hk v w hv hw hB D hD C hC read
    exact ⟨m,C 0/(r.val.factorial:ℝ),φ,div_ne_zero cne (by exact_mod_cast Nat.factorial_ne_zero r.val),regular,pull,charts⟩

end
end MixedLoewner.RamifiedTrace
