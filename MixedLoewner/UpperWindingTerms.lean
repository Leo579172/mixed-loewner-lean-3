import MixedLoewner.AngularWindingTerms
import MixedLoewner.DisplacedWinding

/-! # Both signed boundary formulas, with a common real zero set -/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic MixedLoewner.HomogeneousBoundary

theorem angularWinding_const_mul {f : ℝ → ℂ} {k : ℤ} {c : ℂ} (hc : c ≠ 0)
    (h : angularWinding f k) : angularWinding (fun t => c*f t) k := by
  obtain ⟨v,cv,pv,last⟩ := h
  have h0 : Lift (fun _ : ℝ => c) (fun _ => c.arg) 0 (2*π) :=
    ⟨continuousOn_const,fun _ _ => ⟨hc,(norm_mul_exp_arg_mul_I _).symm⟩⟩
  have h1 := h0.mul (⟨cv,pv⟩ : Lift f v 0 (2*π))
  exact ⟨_,h1.cont,h1.phase,by simpa only [add_sub_add_left_eq_sub] using last⟩

def ScalarJet.neg {h x} (a : ScalarJet h x) : ScalarJet (fun t => -h t) x where
  order := a.order
  unit t := -(a.unit t)
  regular := a.regular.neg
  nonzero := neg_ne_zero.mpr a.nonzero
  expansion := a.expansion.mono (fun _ h => by rw [h,mul_neg])

private theorem negative_term {c : ℝ} (hc : c ≠ 0) (v l : ℕ) :
    bottomTerm v l (-c) = topTerm v l c := by
  rcases lt_or_gt_of_ne hc with h|h <;> by_cases ord : v < l <;> by_cases par : (v+l)%2=1 <;>
    simp [bottomTerm,topTerm,jump,h,not_lt_of_gt h,ord,par]

/-- Formula (I2) for F+iG. Rotating by −i turns the same zeros of G into
crossings of the imaginary axis with the opposite companion sign. -/
theorem displaced_winding_upper_terms {f : ℂ → ℂ}
    (hf : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ f (t:ℂ))
    (h0 : (f 0).im ≠ 0) (hb : (f ((2*π:ℝ):ℂ)).im ≠ 0)
    (hr : ∃ t ∈ Icc 0 (2*π), (f (t:ℂ)).re ≠ 0)
    {k : ℤ} (hw : ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ => f ⟨t,s⟩) k) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ (f (t:ℂ)).im = 0) ∧
      2*k = ∑ t ∈ X, upperContribution (fun y : ℝ => (f (y:ℂ)).re) (fun y : ℝ => (f (y:ℂ)).im) t := by
  let p (z : ℂ) := -I*f z
  have pre (z : ℂ) : (p z).re = (f z).im := by simp [p,Complex.mul_re]
  have pim (z : ℂ) : (p z).im = -(f z).re := by simp [p,Complex.mul_im]
  have wa : ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ => p ⟨t,s⟩) k :=
    hw.mono (fun _ h => angularWinding_const_mul (neg_ne_zero.mpr I_ne_zero) h)
  obtain ⟨X,hX,eq⟩ := displaced_winding_lower_terms (f:=p)
    (fun t ht => analyticAt_const.mul (hf t ht)) (pre 0 ▸ h0) (pre _ ▸ hb) (by
      obtain ⟨t,ht,n⟩ := hr; exact ⟨t,ht,by rw [pim]; exact neg_ne_zero.mpr n⟩) wa
  simp only [pre,pim] at hX eq
  refine ⟨X,hX,eq.trans (Finset.sum_congr rfl ?_)⟩
  intro x hx
  have seg := Ioo_subset_Icc_self ((hX x).mp hx).1
  have af (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : AnalyticAt ℝ (fun y : ℝ => f (y:ℂ)) t :=
    ((hf t ht).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  have hi : ∃ t ∈ Icc 0 (2*π), (f (t:ℂ)).im ≠ 0 := ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,hb⟩
  obtain ⟨a⟩ := local_jet_on_period (fun t ht => (Complex.reCLM.analyticAt _).comp (af t ht)) hr x seg
  obtain ⟨b⟩ := local_jet_on_period (fun t ht => (Complex.imCLM.analyticAt _).comp (af t ht)) hi x seg
  change ScalarJet (fun t : ℝ => (f (t:ℂ)).re) x at a
  change ScalarJet (fun t : ℝ => (f (t:ℂ)).im) x at b
  unfold lowerContribution upperContribution
  rw [a.neg.data,a.data,b.data]
  simpa only [ScalarJet.neg,mul_neg] using negative_term (mul_ne_zero b.nonzero a.nonzero) a.order b.order

end MixedLoewner.Crossings
