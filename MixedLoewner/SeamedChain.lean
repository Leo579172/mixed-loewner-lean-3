import MixedLoewner.AngularChainWinding
import MixedLoewner.AngularAllComparisons

/-! # Periodic differential chains allowing identically zero profiles -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

structure SeamedChain (n : ℕ) where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  pair : ∀ j, j ≤ n → PeriodPair (F (j+1)) (F j)
  seam : ∀ j ≤ n+1, F j=0 ∨ (F j 0 ≠ 0 ∧ F j (2*π) ≠ 0)
  input : F 0 0 ≠ 0
  regularA : ∀ j ≤ n, AnalyticOnNhd ℝ (a j) (Icc 0 (2*π))
  regularR : ∀ j < n, AnalyticOnNhd ℝ (r j) (Icc 0 (2*π))
  positive : ∀ j < n, ∀ t ∈ Icc 0 (2*π), 0 < r j t
  bottom : ∀ t ∈ Ioo 0 (2*π), F 1 =ᶠ[𝓝 t] deriv (F 0) + a 0 * F 0
  comparison : ∀ j < n, ∀ t ∈ Ioo 0 (2*π), F (j+2) =ᶠ[𝓝 t]
    deriv (F (j+1)) + a (j+1)*F (j+1) - r j*F j

namespace SeamedChain
variable {n : ℕ} (C : SeamedChain n)

def order (j : ℕ) (x : ℝ) := (scalarData (C.F j) x).1

private theorem active (i : ℕ) (hi : i ≤ n+1) :
    C.F i=0 ∨ ∃ t ∈ Icc 0 (2*π), C.F i t≠0 :=
  (C.seam i hi).imp_right (fun h => ⟨0,left_mem_Icc.mpr two_pi_pos.le,h.1⟩)

private theorem endpoints (i : ℕ) (hi : i ≤ n+1) (hn : C.F i≠0) : C.F i 0≠0 ∧ C.F i (2*π)≠0 :=
  (C.seam i hi).resolve_left hn

private theorem input_nonzero : C.F 0 ≠ 0 := fun e => C.input (by rw [e]; rfl)

private theorem forced_jet {t : ℝ} (hx : t ∈ Ioo 0 (2*π)) (hz : C.F 0 t=0)
    (j : ℕ) (hj : j ≤ n+1) (jm : j ≤ C.order 0 t) :
    ∃ b : ScalarJet (C.F j) t, b.order=C.order 0 t-j := by
  have seg := Ioo_subset_Icc_self hx
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      obtain ⟨g⟩ := local_jet_on_period (C.pair 0 (by omega)).real_analytic.2
        ⟨0,left_mem_Icc.mpr two_pi_pos.le,C.input⟩ t seg
      exact ⟨g,by simp [order,g.data]⟩
    | 1 =>
      obtain ⟨g,og⟩ := ih 0 (by omega) (by omega) (by omega)
      obtain ⟨f,ef,_⟩ := bottom_scalarJet g hz (C.regularA 0 (by omega) t seg) (C.bottom t hx)
      exact ⟨f,by omega⟩
    | j+2 =>
      obtain ⟨h,oh⟩ := ih j (by omega) (by omega) (by omega)
      obtain ⟨g,og⟩ := ih (j+1) (by omega) (by omega) (by omega)
      have gz : C.F (j+1) t=0 := by
        by_contra hn; have := g.order_zero.mpr hn; omega
      obtain ⟨f,ef,_⟩ := exists_dominant_scalarJet g h gz (C.regularA _ (by omega) t seg)
        (C.regularR _ (by omega) t seg) (C.comparison _ (by omega) t hx) (by omega)
      exact ⟨f,by omega⟩

private theorem forced_order {t : ℝ} (hx : t ∈ Ioo 0 (2*π)) (hz : C.F 0 t=0)
    (j : ℕ) (hj : j ≤ n+1) (jm : j ≤ C.order 0 t) :
    C.order j t=C.order 0 t-j := by
  obtain ⟨b,eb⟩ := C.forced_jet hx hz j hj jm
  simpa [order,b.data] using eb

/-- Two successive zero profiles would propagate backwards to the nonzero input. -/
private theorem adjacent (i : ℕ) (hi : i ≤ n) (g : C.F i=0) : C.F (i+1)≠0 := by
  induction i with
  | zero => exact (C.input_nonzero g).elim
  | succ j ih =>
    intro f
    apply ih (by omega) _ g
    by_contra hn
    have end₀ := (C.endpoints j (by omega) hn).1
    have con := (C.pair j (by omega)).real_analytic.2 0 (left_mem_Icc.mpr two_pi_pos.le)
    have near := con.continuousAt.eventually_ne end₀
    have nearpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (2*π) :=
      Ioo_mem_nhdsGT two_pi_pos
    obtain ⟨t,ht,nt⟩ := (nearpos.and (near.filter_mono nhdsWithin_le_nhds)).exists
    have e := (C.comparison j (by omega) t ht).self_of_nhds
    simp only [f,g,deriv_zero,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.zero_apply,
      mul_zero,zero_add,zero_sub,zero_eq_neg,mul_eq_zero] at e
    exact e.elim (C.positive j (by omega) t (Ioo_subset_Icc_self ht)).ne' nt

private theorem pair_exists_winding (i : ℕ) (hi : i ≤ n) : ∃ k, (C.pair i hi).Winds k := by
  by_cases hz : C.F i=0
  · have h := C.endpoints (i+1) (by omega) (C.adjacent i hi hz)
    apply exists_displaced_winding (C.pair i hi).regular _ _ (C.pair i hi).closed
    · intro e; exact h.1 (by simp [←(C.pair i hi).realPart,e])
    · intro e; exact h.2 (by rw [←(C.pair i hi).realPart,e]; rfl)
  · have h := C.endpoints i (by omega) hz
    exact (C.pair i hi).exists_winding h.1 h.2

theorem top_exists_winding : ∃ k, (C.pair n le_rfl).Winds k := C.pair_exists_winding n le_rfl

/-- The winding credit for every true real input zero, with arbitrary
identically zero intermediate profiles. -/
theorem winding_bound {k : ℤ} (hw : (C.pair n le_rfl).Winds k) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ C.F 0 t=0) ∧
      ∑ t ∈ X, PeriodicDifferentialChain.credit n (C.order 0 t) ≤ 2*k := by
  classical
  let K (i : ℕ) := if hi : i ≤ n then (C.pair_exists_winding i hi).choose else 0
  have hk (i : ℕ) (hi : i ≤ n) : (C.pair i hi).Winds (K i) := by
    simpa only [K,dif_pos hi] using (C.pair_exists_winding i hi).choose_spec
  have si := C.endpoints 0 (by omega) C.input_nonzero
  obtain ⟨X,mX,base⟩ := bottom_winding_sum (C.pair 0 (by omega)) (hk 0 (by omega))
    si.1 si.2 (C.active 1 (by omega)) (C.regularA 0 (by omega)) C.bottom
  have inductionBound (i : ℕ) (hi : i ≤ n) :
      ∑ t ∈ X, PeriodicDifferentialChain.credit i (C.order 0 t) ≤ 2*K i := by
    induction i with
    | zero => simpa [PeriodicDifferentialChain.credit,order] using base.ge
    | succ i ih =>
      have prior := ih (by omega)
      let U := X.filter (fun t => i+1 < C.order 0 t)
      have inc := all_winding_comparison (C.pair (i+1) hi) (C.pair i (by omega))
        (hk _ hi) (hk _ (by omega)) (C.seam _ (by omega)) (C.seam _ (by omega))
        (C.seam _ (by omega)) (fun g => ⟨C.adjacent _ hi g,fun e => C.adjacent i (by omega) e g⟩)
        (C.regularA _ hi) (C.regularR _ (by omega)) (C.positive _ (by omega)) (C.comparison _ (by omega)) U (by
          intro t ht
          obtain ⟨mem,high⟩ := Finset.mem_filter.mp ht
          obtain ⟨seg,z⟩ := (mX t).mp mem
          obtain ⟨g,og⟩ := C.forced_jet seg z (i+1) (by omega) high.le
          obtain ⟨h,oh⟩ := C.forced_jet seg z i (by omega) (by omega)
          refine ⟨seg,?_,g,h,by omega⟩
          by_contra ng; have := g.order_zero.mpr ng; omega)
      have changeCredit (m : ℕ) :
          PeriodicDifferentialChain.credit (i+1) m = PeriodicDifferentialChain.credit i m +
          (if i+1 < m then (2:ℤ) else 0) := by
        unfold PeriodicDifferentialChain.credit; split_ifs <;> omega
      have sumU : ∑ t ∈ X, (if i+1<C.order 0 t then (2:ℤ) else 0)=(U.card:ℤ)*2 := by
        rw [←Finset.sum_filter]; simp [U]
      simp_rw [changeCredit,Finset.sum_add_distrib,sumU]
      omega
  refine ⟨X,mX,?_⟩
  obtain ⟨s,⟨v,cv,pv,iv⟩,⟨u,cu,pu,iu⟩⟩ := ((hk n le_rfl).and hw).exists
  have eq := Lift.increment_unique two_pi_pos.le (⟨cv,pv⟩ : Lift _ v 0 _) (⟨cu,pu⟩ : Lift _ u 0 _)
  rw [iv,iu] at eq
  have kn : K n=k := by exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' eq
  exact kn ▸ inductionBound n le_rfl

end SeamedChain
end MixedLoewner.Crossings
