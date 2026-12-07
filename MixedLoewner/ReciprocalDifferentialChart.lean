import MixedLoewner.WeightedRolleScaling

/-! # Differential rows on the reciprocal scaling chart

The chart `ε=tx` provides an elementary no-escape substitute for the
fixed-disk/scaled-disk Rouché step in §14.4. Differentiation at fixed ε is
represented by `H ↦ m H + x H_x - t H_t`, so its leading coefficient stays
nonzero through every derivative up to the initial multiplicity.
-/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant
open MixedLoewner.RamifiedTrace

/-- The normalized derivative on the reciprocal chart. -/
def reciprocalStep (q : ℕ) (H : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  (q:ℝ)*H p+p.2*fderiv ℝ H p (0,1)-p.1*fderiv ℝ H p (1,0)

theorem reciprocalStep_analytic {H : ℝ×ℝ→ℝ} (hH : AnalyticAt ℝ H (0,0)) (q : ℕ) :
    AnalyticAt ℝ (reciprocalStep q H) (0,0) := by
  have h1 : AnalyticAt ℝ (fun p=>fderiv ℝ H p (0,1)) (0,0) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)).analyticAt _).comp hH.fderiv
  have h0 : AnalyticAt ℝ (fun p=>fderiv ℝ H p (1,0)) (0,0) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×ℝ)).analyticAt _).comp hH.fderiv
  exact ((analyticAt_const.mul hH).add (analyticAt_snd.mul h1)).sub (analyticAt_fst.mul h0)

theorem reciprocalStep_zero (q : ℕ) (H : ℝ×ℝ→ℝ) :
    reciprocalStep q H (0,0)=(q:ℝ)*H (0,0) := by simp [reciprocalStep]

private theorem linear_on_pair (L : ℝ×ℝ→L[ℝ]ℝ) (a b : ℝ) :
    L (a,b)=a*L (1,0)+b*L (0,1) := by
  have eq : (a,b)=a•((1,0):ℝ×ℝ)+b•(0,1) := by ext <;> simp
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- One exact physical differentiation on the punctured reciprocal chart. -/
theorem reciprocal_derivative_step {F H : ℝ×ℝ→ℝ}
    (hF : AnalyticAt ℝ F (0,0)) (hH : AnalyticAt ℝ H (0,0)) (q : ℕ)
    (shape : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      F (p.1*p.2,p.2)=p.2^(q+1)*H p) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      angularDerivative F 1 (p.1*p.2,p.2)=p.2^q*reciprocalStep (q+1) H p := by
  have cmap : ContinuousAt (fun p : ℝ×ℝ=>(p.1*p.2,p.2)) (0,0) := by fun_prop
  have ct : Tendsto (fun p : ℝ×ℝ=>(p.1*p.2,p.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by simpa using cmap.tendsto
  have neighborhoods := eventually_eventually_nhds.mpr shape
  filter_upwards [neighborhoods,hH.eventually_analyticAt,ct.eventually hF.eventually_analyticAt]
    with p hp hHp hFp
  intro hx
  have curve0 : ((p.1*p.2/p.2,p.2):ℝ×ℝ)=p := by ext <;> simp [hx]
  have curve : HasDerivAt (fun y : ℝ=>(p.1*p.2/y,y)) (-p.1/p.2,1) p.2 := by
    convert ((hasDerivAt_const p.2 (p.1*p.2)).div (hasDerivAt_id p.2) hx).prodMk
      (hasDerivAt_id p.2) using 1
    ext <;> simp
    field_simp
    ring
  have he : (fun y : ℝ=>F (p.1*p.2,y)) =ᶠ[𝓝 p.2]
      (fun y=>y^(q+1)*H (p.1*p.2/y,y)) := by
    have hh : ∀ᶠ y in 𝓝 p.2, p.1*p.2/y*y=p.1*p.2 := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact div_mul_cancel₀ _ hy
    have hn : Tendsto (fun y : ℝ=>(p.1*p.2/y,y)) (𝓝 p.2) (𝓝 p) := by simpa only [curve0] using curve.continuousAt.tendsto
    filter_upwards [hn.eventually hp,eventually_ne_nhds hx,hh] with y hy hnz heq
    simpa only [heq] using hy hnz
  have dH : HasDerivAt (fun y : ℝ=>H (p.1*p.2/y,y))
      (fderiv ℝ H p (-p.1/p.2,1)) p.2 := by
    have hHp' : HasFDerivAt H (fderiv ℝ H p) (p.1*p.2/p.2,p.2) := by
      simpa only [curve0] using hHp.differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f:=fun y : ℝ=>(p.1*p.2/y,y)) p.2 hHp' curve
  have d := ((hasDerivAt_id p.2).pow (q+1)).mul dH
  have df : deriv (fun y=>F (p.1*p.2,y)) p.2=
      ((q+1:ℕ):ℝ)*p.2^q*H p+p.2^(q+1)*fderiv ℝ H p (-p.1/p.2,1) := by
    rw [he.deriv_eq]
    simpa only [id_eq,Nat.add_sub_cancel,mul_one,curve0] using d.deriv
  rw [angularDerivative_slice hFp 1]
  simp only [iteratedDeriv_one]
  change deriv (fun y=>F (p.1*p.2,y)) p.2=_
  rw [df,linear_on_pair]
  unfold reciprocalStep
  rw [pow_succ]
  field_simp
  ring


/-- All normalized reciprocal-chart derivatives of an input of order m. -/
def reciprocalJet (m : ℕ) (H : ℝ×ℝ→ℝ) : ℕ→ℝ×ℝ→ℝ
  | 0 => H
  | j+1 => reciprocalStep (m-j) (reciprocalJet m H j)

theorem reciprocalJet_analytic {H : ℝ×ℝ→ℝ} (hH : AnalyticAt ℝ H (0,0)) (m j : ℕ) :
    AnalyticAt ℝ (reciprocalJet m H j) (0,0) := by
  induction j with
  | zero => exact hH
  | succ j ih => exact reciprocalStep_analytic ih (m-j)

theorem reciprocalJet_zero (m j : ℕ) (H : ℝ×ℝ→ℝ) :
    reciprocalJet m H j (0,0)=(m.descFactorial j:ℝ)*H (0,0) := by
  induction j with
  | zero => simp [reciprocalJet]
  | succ j ih =>
    rw [reciprocalJet,reciprocalStep_zero,ih,Nat.descFactorial_succ,Nat.cast_mul]
    ring

/-- The derivative recurrence is valid for the actual analytic family on
the punctured reciprocal chart, through order m. -/
theorem reciprocalJet_chart {F H : ℝ×ℝ→ℝ}
    (hF : AnalyticAt ℝ F (0,0)) (hH : AnalyticAt ℝ H (0,0)) (m j : ℕ) (hjm : j≤m)
    (shape : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      F (p.1*p.2,p.2)=p.2^m*H p) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      angularDerivative F j (p.1*p.2,p.2)=p.2^(m-j)*reciprocalJet m H j p := by
  induction j with
  | zero => simpa only [angularDerivative,reciprocalJet,Nat.sub_zero] using shape
  | succ j ih =>
    have hjm' : j≤m := by omega
    have hx : m-j=(m-(j+1))+1 := by omega
    have old := ih hjm'
    rw [hx] at old
    have next := reciprocal_derivative_step (angularDerivative_analytic hF j)
      (reciprocalJet_analytic hH m j) (m-(j+1)) old
    convert next using 1
    simp only [reciprocalJet,hx,angularDerivative]

/-- The whole differential row in reciprocal coordinates. -/
def reciprocalRowProfile (m k : ℕ) (A : Row) (H : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  ∑ j∈Finset.range (k+1), p.2^j*A j p.2*reciprocalJet m H (k-j) p

theorem reciprocalRowProfile_analytic (m k : ℕ) (A : Row) (H : ℝ×ℝ→ℝ)
    (hA : ∀ j≤k, AnalyticAt ℝ (A j) 0) (hH : AnalyticAt ℝ H (0,0)) :
    AnalyticAt ℝ (reciprocalRowProfile m k A H) (0,0) := by
  apply Finset.analyticAt_sum
  intro j hj
  have coef := (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).comp_of_eq
    (analyticAt_snd (p:=((0:ℝ),(0:ℝ)))) rfl
  exact ((analyticAt_snd.pow j).mul coef).mul (reciprocalJet_analytic hH m (k-j))

theorem reciprocalRowProfile_zero (m k : ℕ) (A : Row) (H : ℝ×ℝ→ℝ)
    (monic : A 0 0=1) :
    reciprocalRowProfile m k A H (0,0)=(m.descFactorial k:ℝ)*H (0,0) := by
  classical
  unfold reciprocalRowProfile
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero,one_mul,zero_mul,monic,Nat.sub_zero]
    exact reciprocalJet_zero m k H
  · intro j hj hj0
    rw [zero_pow hj0,zero_mul,zero_mul]
  · simp

/-- Exact reciprocal chart for the physical output of a differential row. -/
theorem reciprocalRowProfile_chart {F H : ℝ×ℝ→ℝ}
    (hF : AnalyticAt ℝ F (0,0)) (hH : AnalyticAt ℝ H (0,0)) (m k : ℕ) (hkm : k≤m)
    (A : Row) (shape : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      F (p.1*p.2,p.2)=p.2^m*H p) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), p.2≠0 →
      applyRow k A (fun x=>F (p.1*p.2,x)) p.2=
        p.2^(m-k)*reciprocalRowProfile m k A H p := by
  have cmap : Tendsto (fun p : ℝ×ℝ=>(p.1*p.2,p.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    have h : ContinuousAt (fun p : ℝ×ℝ=>(p.1*p.2,p.2)) (0,0) := by fun_prop
    simpa using h.tendsto
  have traces := (Filter.eventually_all_finset (Finset.range (k+1))).mpr
    (fun j hj=>reciprocalJet_chart hF hH m (k-j) (by omega) shape)
  filter_upwards [traces,cmap.eventually hF.eventually_analyticAt] with p hp hFp
  intro hx
  unfold applyRow reciprocalRowProfile
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [←angularDerivative_slice hFp (k-j),hp j hj hx]
  have exp : m-(k-j)=m-k+j := by omega
  rw [exp,pow_add]
  ring

end MixedLoewner.AngularSubresultant
