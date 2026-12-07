import MixedLoewner.HighMultiplicityLocalPatch
import MixedLoewner.LowMultiplicityLocalPatch
import MixedLoewner.LocalRollePatchTranslation
import MixedLoewner.MonicOutputMultiplicity

/-! # All local multiplicity cases in the weighted Rolle theorem

The actual low- and high-multiplicity constructions are translated to an
arbitrary center. The monic operator identifies the precise multiplicity
drop in the high case. In the low case, its parity-minimal output count is
bounded by the required truncated weight using the stated output cap.
-/
noncomputable section
open Set Metric
namespace MixedLoewner.AngularSubresultant
open Analytic Crossings

/-- At every center, the paper's two local constructions produce a genuine
smooth compactly supported replacement with the required weighted counts.
Both local scalar jets are the actual analytic factorizations of the
input and its differential output. -/
theorem weighted_rolle_local_patch (N k : ℕ) (hN : 0<N) (hk : 0<k)
    (A : Row) (monic : A 0=1) (bounded : Bounded A k)
    (regular : ∀t,RegularAt A t)
    (dimension : k≤Module.finrank ℝ (analyticKernel k A))
    (g : ℝ→ℝ) (hg : ∀t,AnalyticAt ℝ g t)
    (t : ℝ) (Jg : ScalarJet g t) (Jh : ScalarJet (applyRow k A g) t)
    (cap : (scalarData (applyRow k A g) t).1≤2*N-1)
    (R : ℝ) (hR : 0<R)
    (isolated : ∀x∈closedBall t R,x≠t → g x≠0 ∧ applyRow k A g x≠0) :
    ∃r:ℝ,0<r ∧ r<R ∧ ∃P:LocalRollePatch k A g t r,
      (P.inputZeros.card:ℤ)=tangentCredit (N+k) (scalarData g t).1 ∧
      (P.outputZeros.card:ℤ)≤tangentCredit N (scalarData (applyRow k A g) t).1 := by
  let At := translateRow t A
  let f := translateInput t g
  have monicAt : At 0 0=1 := by
    simp only [At,translateRow,zero_add,monic,Pi.one_apply]
  have regularAt : ∀x,RegularAt At x := fun x=>translateRow_regularAt (regular (x+t))
  have boundedAt : Bounded At k := translateRow_bounded bounded t
  have dimensionAt : k≤Module.finrank ℝ (analyticKernel k At) := by
    simpa only [At,analyticKernel_translate_finrank] using dimension
  have hf : ∀x,AnalyticAt ℝ f x := translateInput_analytic hg t
  have inputLow : ∀j<Jg.order,iteratedDeriv j f 0=0 := by
    intro j hj
    simpa only [f,translateInput_initial_jet] using Jg.iteratedDeriv_below j hj
  have inputTop : iteratedDeriv Jg.order f 0≠0 := by
    simpa only [f,translateInput_initial_jet] using Jg.iteratedDeriv_top_ne_zero
  have outputLow : ∀j<Jh.order,iteratedDeriv j (applyRow k At f) 0=0 := by
    intro j hj
    simpa only [At,f,translateRow_initial_output_jet] using Jh.iteratedDeriv_below j hj
  have outputTop : iteratedDeriv Jh.order (applyRow k At f) 0≠0 := by
    simpa only [At,f,translateRow_initial_output_jet] using Jh.iteratedDeriv_top_ne_zero
  have punctured : ∀x∈closedBall (0:ℝ) R,x≠0 → f x≠0 ∧ applyRow k At f x≠0 := by
    intro x hx hn
    have inside : x+t∈closedBall t R := by
      simpa only [mem_closedBall,Real.dist_eq,add_sub_cancel_right,sub_zero] using hx
    have ne : x+t≠t := by simpa using hn
    have h := isolated (x+t) inside ne
    simpa only [At,f,translateInput,applyRow_translate] using h
  have hcap : Jh.order≤2*N-1 := by simpa only [Jh.data] using cap
  suffices hlocal : ∃r:ℝ,0<r ∧ r<R ∧ ∃P:LocalRollePatch k At f 0 r,
      (P.inputZeros.card:ℤ)=tangentCredit (N+k) Jg.order ∧
      (P.outputZeros.card:ℤ)≤tangentCredit N Jh.order by
    obtain ⟨r,hr,hrR,P,hP,hQ⟩ := hlocal
    obtain ⟨Q,hQI,hQO⟩ := localRollePatch_translate t r P
    refine ⟨r,hr,hrR,Q,?_,?_⟩
    · simpa only [hQI,Jg.data] using hP
    · simpa only [hQO,Jh.data] using hQ
  by_cases hlow : Jg.order≤k
  · have credit : tangentCredit (N+k) Jg.order=(Jg.order:ℤ) := by
      unfold tangentCredit
      push_cast
      omega
    by_cases hzero : Jh.order=0
    · have nonzero : applyRow k At f 0≠0 := by
        simpa only [hzero,iteratedDeriv_zero] using outputTop
      obtain ⟨r,hr,hrR,P,hPI,hPO⟩ := low_multiplicity_local_patch_nonzero_output hlow
        monicAt regularAt boundedAt dimensionAt hf inputLow inputTop nonzero R hR punctured
      refine ⟨r,hr,hrR,P,?_,?_⟩
      · rw [hPI,credit]
      · simp [hPO,hzero,tangentCredit]
    · have hpositive : 0<Jh.order := Nat.pos_of_ne_zero hzero
      obtain ⟨r,hr,hrR,P,hPI,hPO⟩ := low_multiplicity_local_patch hlow
        monicAt regularAt boundedAt dimensionAt hf inputLow inputTop hpositive
        outputLow outputTop R hR punctured
      refine ⟨r,hr,hrR,P,?_,?_⟩
      · rw [hPI,credit]
      · rw [hPO]
        have modlt := Nat.mod_lt Jh.order (by decide : 0<2)
        unfold tangentCredit
        omega
  · have hhigh : k<Jg.order := Nat.lt_of_not_ge hlow
    have monic_t : A 0 t=1 := by rw [monic]; rfl
    have inputcap : Jg.order≤k+2*N-1 :=
      monic_input_order_cap monic_t (regular t) bounded (hg t) Jg hhigh.le hN cap
    have top : iteratedDeriv Jg.order f 0=Jg.unit t*(Jg.order.factorial:ℝ) := by
      simpa only [f,translateInput_initial_jet] using Jg.iteratedDeriv_top
    have outorder : Jh.order=Jg.order-k := by
      simpa only [Jh.data] using monic_output_order monic_t (regular t) bounded (hg t) Jg hhigh.le
    obtain ⟨r,hr,hrR,P,hPI,hPO⟩ := high_multiplicity_local_patch N k Jg.order hN hk
      hhigh inputcap At regularAt monicAt hf (Jg.unit t) Jg.nonzero inputLow top R hR punctured
    exact ⟨r,hr,hrR,P,hPI,by rw [hPO,outorder]⟩

end MixedLoewner.AngularSubresultant
