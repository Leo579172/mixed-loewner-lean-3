import MixedLoewner.AngularComparison
import MixedLoewner.AngularBottom

/-! # The multiplicity bound from a periodic positive differential chain

Level j has differential order j; the input is level zero. Starting with
the true zero set of the input, the derivative recurrence forces precisely
the initial string of order drops used in the homogeneous winding estimate. -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

/-- Real functions in ascending order of differentiation. Each adjacent pair
has a holomorphic representative on a neighbourhood of the real period. -/
structure PeriodicDifferentialChain (n : ℕ) where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  pair : ∀ j, j ≤ n → PeriodPair (F (j+1)) (F j)
  seam₀ : ∀ j ≤ n+1, F j 0 ≠ 0
  seam₁ : ∀ j ≤ n+1, F j (2*π) ≠ 0
  regularA : ∀ j ≤ n, AnalyticOnNhd ℝ (a j) (Icc 0 (2*π))
  regularR : ∀ j < n, AnalyticOnNhd ℝ (r j) (Icc 0 (2*π))
  positive : ∀ j < n, ∀ t ∈ Icc 0 (2*π), 0 < r j t
  bottom : ∀ t ∈ Ioo 0 (2*π), F 1 =ᶠ[𝓝 t] deriv (F 0) + a 0 * F 0
  comparison : ∀ j < n, ∀ t ∈ Ioo 0 (2*π), F (j+2) =ᶠ[𝓝 t]
    deriv (F (j+1)) + a (j+1)*F (j+1) - r j*F j

namespace PeriodicDifferentialChain
variable {n : ℕ} (C : PeriodicDifferentialChain n)

private theorem germ (j : ℕ) (hj : j ≤ n+1) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    Nonempty (ScalarJet (C.F j) t) := by
  apply local_jet_on_period _ ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,C.seam₁ j hj⟩ t ht
  cases j with
  | zero => exact (C.pair 0 (Nat.zero_le _)).real_analytic.2
  | succ j => exact (C.pair j (by omega)).real_analytic.1

def order (j : ℕ) (x : ℝ) := (scalarData (C.F j) x).1

private theorem forced_order {t : ℝ} (hx : t ∈ Ioo 0 (2*π)) (hz : C.F 0 t=0)
    (j : ℕ) (hj : j ≤ n+1) (jm : j ≤ C.order 0 t) :
    C.order j t = C.order 0 t-j := by
  have hi := Ioo_subset_Icc_self hx
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp
    | 1 =>
      obtain ⟨g⟩ := C.germ 0 (by omega) hi
      obtain ⟨f,he,_⟩ := bottom_scalarJet g hz (C.regularA 0 (by omega) t hi) (C.bottom t hx)
      simp only [order,g.data,f.data] at *
      omega
    | j+2 =>
      obtain ⟨h⟩ := C.germ j (by omega) hi
      obtain ⟨g⟩ := C.germ (j+1) (by omega) hi
      obtain ⟨f⟩ := C.germ (j+2) hj hi
      have hg := ih (j+1) (by omega) (by omega) (by omega)
      have hh := ih j (by omega) (by omega) (by omega)
      have og : C.order (j+1) t = g.order := congrArg Prod.fst g.data
      have oh : C.order j t = h.order := congrArg Prod.fst h.data
      have of' : C.order (j+2) t = f.order := congrArg Prod.fst f.data
      have gc : C.F (j+1) t = 0 := by
        by_contra hn
        have ee := g.order_zero.mpr hn
        omega
      have dom := dominant_scalarJet f g h gc (C.regularA _ (by omega) t hi)
        (C.regularR _ (by omega) t hi) (C.comparison _ (by omega) t hx) (by omega)
      omega

/-- The contribution at an input zero of multiplicity m after j comparisons. -/
def credit (j m : ℕ) : ℤ := 2-(m:ℤ)+2*(min j (m-1):ℕ)

private theorem credit_succ (j m : ℕ) :
    credit (j+1) m = credit j m + (if j+1 < m then (2:ℤ) else 0) := by
  unfold credit; split_ifs <;> omega

/-- Actual winding bound for the top pair. The input zero set and the forced
comparison stages are constructed; no winding decomposition, supplied list of
Taylor sites, or mandatory-step counting inequality appears in the hypotheses. -/
theorem winding_bound {k : ℤ} (hw : (C.pair n le_rfl).Winds k) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ C.F 0 t=0) ∧
      ∑ t ∈ X, credit n (C.order 0 t) ≤ 2*k := by
  classical
  have lastN (j : ℕ) (hj : j ≤ n+1) : ∃ t ∈ Icc 0 (2*π), C.F j t ≠ 0 :=
    ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,C.seam₁ _ hj⟩
  have ew (j : ℕ) (hj : j ≤ n) := (C.pair j hj).exists_winding (C.seam₀ _ (by omega)) (C.seam₁ _ (by omega))
  let K (j : ℕ) := if h : j ≤ n then (ew j h).choose else 0
  have hk (j : ℕ) (hj : j ≤ n) : (C.pair j hj).Winds (K j) := by simpa only [K,dif_pos hj] using (ew j hj).choose_spec
  obtain ⟨X,hX,base⟩ := (C.pair 0 (by omega)).upper_sum (hk 0 (by omega)) (C.seam₀ _ (by omega))
    (C.seam₁ _ (by omega)) (lastN _ (by omega))
  have start (t : ℝ) (ht : t ∈ X) :
      upperContribution (C.F 1) (C.F 0) t = credit 0 (C.order 0 t) := by
    have hx := (hX t).mp ht
    obtain ⟨g⟩ := C.germ 0 (by omega) (Ioo_subset_Icc_self hx.1)
    have eq := bottom_upperContribution g hx.2 (C.regularA 0 (by omega) _ (Ioo_subset_Icc_self hx.1)) (C.bottom _ hx.1)
    simpa [credit,order,g.data] using eq
  rw [Finset.sum_congr rfl start] at base
  have inductionBound (j : ℕ) (hj : j ≤ n) : (∑ t ∈ X, credit j (C.order 0 t)) ≤ 2*K j := by
    induction j with
    | zero => exact base.ge
    | succ j ih =>
      have ih' := ih (by omega)
      obtain ⟨T,hT,hnum⟩ := positive_winding_comparison (C.pair (j+1) hj) (C.pair j (by omega))
        (hk _ hj) (hk _ (by omega)) (C.seam₀ _ (by omega)) (C.seam₁ _ (by omega)) (lastN _ (by omega))
        (lastN _ (by omega)) (C.regularA _ hj) (C.regularR _ (by omega)) (C.positive _ (by omega))
        (C.comparison _ (by omega))
      let U := X.filter (fun t => j+1 < C.order 0 t)
      have sub : U ⊆ T := by
        intro x hxu
        obtain ⟨hm,high⟩ := Finset.mem_filter.mp hxu
        obtain ⟨hi,hz⟩ := (hX x).mp hm
        have og := C.forced_order hi hz (j+1) (by omega) high.le
        have oh := C.forced_order hi hz j (by omega) (by omega)
        obtain ⟨g⟩ := C.germ (j+1) (by omega) (Ioo_subset_Icc_self hi)
        have eqg : C.order (j+1) x = g.order := congrArg Prod.fst g.data
        apply (hT x).mpr
        refine ⟨hi,?_,?_⟩
        · by_contra hn; have := g.order_zero.mpr hn; omega
        · change C.order (j+1) x ≤ C.order j x; omega
      have hn : (U.card:ℤ) ≤ (T.card:ℤ) := by exact_mod_cast Finset.card_le_card sub
      have inc : ∑ t ∈ X, (if j+1 < C.order 0 t then (2:ℤ) else 0) = (U.card:ℤ)*2 := by
        rw [← Finset.sum_filter]; simp [U]
      simp_rw [credit_succ,Finset.sum_add_distrib,inc]
      omega
  refine ⟨X,hX,?_⟩
  obtain ⟨s,h,h'⟩ := ((hk n le_rfl).and hw).exists
  obtain ⟨v,cv,pv,iv⟩ := h
  obtain ⟨u,cu,pu,iu⟩ := h'
  have e := (Lift.increment_unique two_pi_pos.le (⟨cv,pv⟩ : Lift _ v 0 _) (⟨cu,pu⟩ : Lift _ u 0 _))
  rw [iv,iu] at e
  have kn : K n=k := by exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' e
  exact kn ▸ inductionBound n le_rfl

end PeriodicDifferentialChain
end MixedLoewner.Crossings
