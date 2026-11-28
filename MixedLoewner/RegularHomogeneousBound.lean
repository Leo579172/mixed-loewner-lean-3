import MixedLoewner.PhysicalRegularWinding
import MixedLoewner.SeamedChainAssembly
import MixedLoewner.EffectiveDegree

/-! # The strengthened mixed bound for homogeneous inputs

For a true real homogeneous Taylor diagonal, nonvanishing of its mixed
derivative on the circle bounds each angular input multiplicity by the
operator order. Summing these multiplicities in any sufficiently small
generic shift gives the strengthened lower bound for the actual local index. -/
noncomputable section
open Complex Filter Set Real
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic Crossings

private theorem applyRow_zero (n : ℕ) (row : Row) : applyRow n row 0 = 0 := by
  have hd (j : ℕ) : iteratedDeriv j (0:ℝ→ℝ)=0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ,ih]; ext; exact deriv_const _ _
  funext t; simp [applyRow,hd]

theorem positive_homogeneous_local_index (m : ℕ) (H : ℂ→ℂ) (hH : PositiveHomogeneous m H)
    {k : ℤ} (hk : circleWinding H 1 k) : HasLocalIndex H k := by
  obtain ⟨a,ca,pa,ea⟩ := hk
  refine ⟨1,zero_lt_one,fun r hr _=>⟨a,ca,fun t ht=>?_,ea⟩⟩
  have ep : circleMap 0 r t = (r:ℂ)*circleMap 0 1 t := by simp [circleMap_zero]
  obtain ⟨ne,ph⟩ := pa t ht
  rw [ep,hH r hr]
  refine ⟨mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) ne,?_⟩
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
  exact congrArg ((r:ℂ)^m * ·) ph

/-- Twice the true local index plus twice the order of the mixed operator
is at least the number of real input directions counted with multiplicity.
Opposite directions are counted separately as points of the angular circle. -/
theorem regular_homogeneous_multiplicity_bound (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (hn : ∀t, mixed (b::bs) (inputDiagonal P) (angle t) ≠ 0) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (inputDiagonal P)) k ∧
      -((b::bs).length:ℤ) ≤ k ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ,
      (∀t, t∈X ↔ t∈Ioo 0 (2*π) ∧ angularInput P (t+s)=0) ∧
      (∑ t∈X, ((scalarData (angularInput P) (t+s)).1:ℤ)) ≤ 2*(k+(b::bs).length) := by
  classical
  let l := b::bs
  let H := mixed l (inputDiagonal P)
  let f := angularInput P
  obtain ⟨T,hT⟩ := physical_periodic_profiles b bs hb m hm P
  have top (t : ℝ) : T.F 0 t≠0 ∨ T.F 1 t≠0 := by
    by_contra! h
    have e := (hT t).2
    rw [h.1,h.2] at e
    have hz : mixed l (inputDiagonal P) (angle t)/angularPrincipal l (angle t)≠0 :=
      div_ne_zero (hn t) (angularPrincipal_ne _ hb _)
    exact hz (by simpa using e)
  have fn : f≠0 := by
    intro e
    change angularInput P=0 at e
    have e₀ := T.first.trans ((congrArg (applyRow _ _) e).trans (applyRow_zero _ _))
    have e₁ := T.second.trans ((congrArg (applyRow _ _) e).trans (applyRow_zero _ _))
    exact (top 0).elim (fun h=>h (congrFun e₀ 0)) (fun h=>h (congrFun e₁ 0))
  have hc := T.shifted_winding_bound_of_input fn
  have hw := physical_winding_from_chain b bs hb m hm f T H (fun t=>(hT t).2) hn
  have hhom := mixed_homogeneous l m (inputDiagonal_analytic P) (inputDiagonal_homogeneous P)
  have each : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (k : ℤ) (X : Finset ℝ), HasLocalIndex H k ∧
      (∀t, t∈X ↔ t∈Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      (∑ t∈X, ((scalarData f (t+s)).1:ℤ)) ≤ 2*(k+l.length) := by
    filter_upwards [hc,hw] with s hs ws
    obtain ⟨B,j,X,w,hX,bb⟩ := hs
    refine ⟨j-l.length,X,positive_homogeneous_local_index m H hhom (ws B j w),hX,?_⟩
    have bound (t : ℝ) : (scalarData f (t+s)).1 ≤ bs.length+1 :=
      input_order_le T.toGlobalChainFunctions _ (top (t+s))
    have imp : (∑ t∈X, ((scalarData f (t+s)).1:ℤ)) ≤ ∑ t∈X, PeriodicDifferentialChain.credit bs.length (scalarData f (t+s)).1 := by
      apply Finset.sum_le_sum
      intro t ht
      have := bound t
      unfold PeriodicDifferentialChain.credit
      omega
    simpa only [sub_add_cancel] using imp.trans bb
  obtain ⟨s,k,X,hk,_,e⟩ := each.exists
  have nonnegative : (0:ℤ) ≤ ∑ t∈X, ((scalarData f (t+s)).1:ℤ) :=
    Finset.sum_nonneg (fun _ _=>by positivity)
  refine ⟨k,hk,by change -(l.length:ℤ)≤k; omega,?_⟩
  filter_upwards [each] with s hs
  obtain ⟨j,Y,hj,hY,hby⟩ := hs
  exact ⟨Y,hY,localIndex_unique hj hk ▸ hby⟩

/-- The ordinary index lower bound for a homogeneous polynomial at an
isolated zero of its actual mixed field. -/
theorem isolated_homogeneous_mixed_bound (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (hi : IsolatedZero (mixed (b::bs) (inputDiagonal P))) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (inputDiagonal P)) k ∧ -((b::bs).length:ℤ) ≤ k := by
  obtain ⟨_,R,hR,hn⟩ := hi
  have hr := half_pos hR
  have hhom := mixed_homogeneous (b::bs) m (inputDiagonal_analytic P) (inputDiagonal_homogeneous P)
  have regular (t : ℝ) : mixed (b::bs) (inputDiagonal P) (angle t) ≠ 0 := by
    intro e
    have rr : ‖((R/2:ℝ):ℂ)*angle t‖=R/2 := by simp [norm_mul,angle_norm,abs_of_pos hr,abs_of_pos hR]
    have h := hn (((R/2:ℝ):ℂ)*angle t) (by rw [rr]; exact hr) (by rw [rr]; exact half_lt_self hR)
    rw [hhom (R/2) hr,e,mul_zero] at h
    exact h rfl
  obtain ⟨k,hk,lb,_⟩ := regular_homogeneous_multiplicity_bound b bs hb m hm P regular
  exact ⟨k,hk,lb⟩

/-- A homogeneous input has its entire Taylor series supported at its single degree. -/
private theorem diagonal_single_series {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) :
    ∃ p : FormalMultilinearSeries ℝ ℂ ℝ, p M = P ∧ (∀ n, n≠M → p n=0) ∧
      HasFPowerSeriesAt (fun z => P (fun _=>z)) p 0 := by
  let p : FormalMultilinearSeries ℝ ℂ ℝ := fun n=>if h : n=M then h.symm ▸ P else 0
  have top : p M=P := by simp [p]
  have other (n : ℕ) (hn : n≠M) : p n=0 := by simp [p,hn]
  refine ⟨p,top,other,⊤,?_,ENNReal.zero_lt_top,?_⟩
  · exact (p.radius_eq_top_of_eventually_eq_zero
       (eventually_atTop.mpr ⟨M+1,fun n hn=>other n (by omega)⟩)).symm.le
  · intro z _
    have hs : HasSum (fun n => p n (fun _=>z)) (p M (fun _=>z)) :=
      hasSum_single M (fun n hn=>by rw [other n hn]; rfl)
    simpa only [top,zero_add] using hs

/-- The ordinary mixed Loewner bound for every real homogeneous input
degree and every nonempty admissible list of factors. -/
theorem homogeneous_mixed_bound (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (M : ℕ) (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hi : IsolatedZero (mixed (b::bs) (inputDiagonal P))) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (inputDiagonal P)) k ∧ -((b::bs).length:ℤ) ≤ k := by
  classical
  let d := (b::bs).length
  by_cases high : bs.length ≤ M-d ∧ d≤M
  · obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le high.2
    have eq : M = m+(b::bs).length := by omega
    clear he
    subst M
    exact isolated_homogeneous_mixed_bound b bs hb m (by dsimp [d] at high; omega) P hi
  · obtain ⟨p,hp,hother,hs⟩ := diagonal_single_series P
    obtain ⟨D,hD,_⟩ := exists_unique_effectiveDegree hs (b::bs) hi
    have he : D=M := by
      by_contra hn
      obtain ⟨w,hw⟩ := hD.1.2
      have hv : asComplex (fun z => p D (fun _=>z))=0 := by rw [hother D hn]; rfl
      have mixed_zero (l : List ℂ) : mixed l 0=0 := by
        induction l with
        | nil => rfl
        | cons b l ih => rw [mixed,ih]; ext; simp [factor,dz,dbar,Pi.zero_def]
      exact hw (by rw [hv,mixed_zero]; rfl)
    have hm : D≤2*(b::bs).length := by dsimp [d] at high; simp only [List.length_cons] at *; omega
    exact mixed_bound_of_effective_degree_le_two_order hs hD.1 hm hi

end MixedLoewner.SlopeOperator
