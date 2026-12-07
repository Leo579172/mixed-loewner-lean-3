import MixedLoewner.EffectiveTerminalWinding

/-! # Passing the half-period relative Rolle estimate to the winding sum

This module is finite-set bookkeeping: two half-open periods partition a
full turn, and translation preserves the weights at the actual zeros.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator AngularSubresultant Crossings

/-- A globally nonzero real analytic function has no other zeros sufficiently
close to a prescribed cut. -/
theorem analytic_avoid_zero {f : ℝ→ℝ} (hf : ∀t,AnalyticAt ℝ f t) (hn : f≠0)
    (a : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] a, f s≠0 := by
  have ha : AnalyticOnNhd ℝ f univ := fun t _=>hf t
  rcases (hf a).eventually_eq_zero_or_eventually_ne_zero with eq|ne
  · exact (hn (funext fun x=>ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ a) eq (mem_univ x))).elim
  · exact ne.filter_mono (nhdsWithin_mono _ (fun _ hx=>ne_of_gt hx))

theorem analytic_shifted_zero_set {f : ℝ→ℝ} (hf : ∀t,AnalyticAt ℝ f t)
    (pf : Function.Periodic f (2*π)) (s : ℝ) (hs : f s≠0) :
    ∃ X : Finset ℝ, ∀t,t∈X ↔ t∈Ioo 0 (2*π) ∧ f (t+s)=0 := by
  apply real_analytic_projection_zeros two_pi_pos.le
    (g:=fun t : ℝ=>(f (t+s):ℂ))
  · intro t _
    exact (Complex.ofRealCLM.analyticAt _).comp
      ((hf (t+s)).comp (f:=fun x : ℝ=>x+s) (analyticAt_id.fun_add analyticAt_const))
  · simpa only [ofReal_re,add_comm (2*π) s,pf s] using hs

/-- Two exact comparisons over half-open periods give the comparison for
shifted full-turn zero sums. No periodicity of the weights is needed. -/
theorem full_period_credit_of_half (f h : ℝ→ℝ) (vf vh : ℝ→ℤ)
    {T : ℝ} (hT : 0<T)
    (half : ∀a (S H : Finset ℝ),
      (∀t,t∈S ↔ t∈Ico a (a+T) ∧ f t=0) →
      (∀t,t∈H ↔ t∈Ico a (a+T) ∧ h t=0) →
      ∑t∈S,vf t ≤ ∑t∈H,vh t)
    (s : ℝ) (hsf : f s≠0) (hsh : h s≠0)
    (S H : Finset ℝ)
    (hS : ∀t,t∈S ↔ t∈Ioo 0 (2*T) ∧ f (t+s)=0)
    (hH : ∀t,t∈H ↔ t∈Ioo 0 (2*T) ∧ h (t+s)=0) :
    ∑t∈S,vf (t+s) ≤ ∑t∈H,vh (t+s) := by
  classical
  let X := S.image (·+s)
  let Y := H.image (·+s)
  have mX (t : ℝ) : t∈X ↔ t∈Ioo s (s+2*T) ∧ f t=0 := by
    simp only [X,Finset.mem_image,hS]
    constructor
    · rintro ⟨u,⟨⟨hu,hv⟩,hz⟩,rfl⟩
      exact ⟨⟨by linarith,by linarith⟩,hz⟩
    · rintro ⟨⟨hu,hv⟩,hz⟩
      exact ⟨t-s,⟨⟨by linarith,by linarith⟩,by simpa⟩,sub_add_cancel _ _⟩
  have mY (t : ℝ) : t∈Y ↔ t∈Ioo s (s+2*T) ∧ h t=0 := by
    simp only [Y,Finset.mem_image,hH]
    constructor
    · rintro ⟨u,⟨⟨hu,hv⟩,hz⟩,rfl⟩
      exact ⟨⟨by linarith,by linarith⟩,hz⟩
    · rintro ⟨⟨hu,hv⟩,hz⟩
      exact ⟨t-s,⟨⟨by linarith,by linarith⟩,by simpa⟩,sub_add_cancel _ _⟩
  have part (g : ℝ→ℝ) (Z : Finset ℝ) (ms : g s≠0)
      (mZ : ∀t,t∈Z ↔ t∈Ioo s (s+2*T) ∧ g t=0) :
      (∀t,t∈Z.filter (·<s+T) ↔ t∈Ico s (s+T) ∧ g t=0) ∧
      (∀t,t∈Z.filter (¬ ·<s+T) ↔ t∈Ico (s+T) (s+T+T) ∧ g t=0) := by
    constructor
    · intro t
      simp only [Finset.mem_filter,mZ,mem_Ioo,mem_Ico]
      constructor
      · rintro ⟨⟨⟨lo,_⟩,hz⟩,hi⟩
        exact ⟨⟨lo.le,hi⟩,hz⟩
      · rintro ⟨⟨lo,hi⟩,hz⟩
        have ne : t≠s := fun he=>ms (he ▸ hz)
        exact ⟨⟨⟨lt_of_le_of_ne lo ne.symm,by linarith⟩,hz⟩,hi⟩
    · intro t
      simp only [Finset.mem_filter,mZ,mem_Ioo,mem_Ico,not_lt]
      constructor
      · rintro ⟨⟨⟨_,hi⟩,hz⟩,lo⟩
        exact ⟨⟨lo,by linarith⟩,hz⟩
      · rintro ⟨⟨lo,hi⟩,hz⟩
        exact ⟨⟨⟨by linarith,by linarith⟩,hz⟩,lo⟩
  obtain ⟨mx0,mx1⟩ := part f X hsf mX
  obtain ⟨my0,my1⟩ := part h Y hsh mY
  have e0 := half s _ _ mx0 my0
  have e1 := half (s+T) _ _ mx1 my1
  have bound : ∑t∈X,vf t ≤ ∑t∈Y,vh t := by
    rw [←Finset.sum_filter_add_sum_filter_not X (·<s+T) vf,
      ←Finset.sum_filter_add_sum_filter_not Y (·<s+T) vh]
    exact add_le_add e0 e1
  change (∑t∈S.image (·+s),vf t) ≤ ∑t∈H.image (·+s),vh t at bound
  rw [Finset.sum_image (fun x _ y _ he=>add_right_cancel he),
    Finset.sum_image (fun x _ y _ he=>add_right_cancel he)] at bound
  exact bound

end MixedLoewner.Analytic
