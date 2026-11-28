import MixedLoewner.AngularChainEvaluation
import MixedLoewner.AngularWindingTerms
import MixedLoewner.SlopeOperatorMinors

/-! The local Taylor comparison is the difference between the two actual
displaced winding contributions of a functional recurrence. -/
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open TaylorToeplitz HomogeneousBoundary AngularSubresultant

private theorem jet_power (t : ℝ) (n j : ℕ) :
    jet (fun x : ℝ => (x-t)^n) t j = if n=j then 1 else 0 := by
  let p : ℝ[X] := (X - C t)^n
  have he : (fun x : ℝ => (x-t)^n) = p.eval := by ext x; simp [p]
  rw [he,SlopeOperator.polynomial_jet,← Polynomial.taylor_coeff]
  have hp : Polynomial.taylor t p = X^n := by
    simp [p,Polynomial.taylor_apply,Polynomial.pow_comp,Polynomial.sub_comp]
  rw [hp,coeff_X_pow]; by_cases h : n=j <;> simp [h,eq_comm]

theorem ScalarJet.hasOrder_jet {F : ℝ → ℝ} {t : ℝ} (f : ScalarJet F t) :
    HasOrder (jet F t) f.order ∧ jet F t f.order = f.unit t := by
  have hp : AnalyticAt ℝ (fun x : ℝ => (x-t)^f.order) t := by fun_prop
  have hf : AnalyticAt ℝ F t := (hp.fun_mul f.regular).congr (Filter.EventuallyEq.symm f.expansion)
  have eq := jet_convolution hf hp f.regular f.expansion
  have low (m : ℕ) (hm : m < f.order) : jet F t m=0 := by
    rw [eq,convolution]
    apply Finset.sum_eq_zero
    intro i hi
    rw [jet_power,if_neg (by have := Finset.mem_range.mp hi; omega),zero_mul]
  have top : jet F t f.order = f.unit t := by
    rw [eq,convolution,Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, jet_power,if_pos rfl,one_mul]; simp [jet]
    · intro i hi hn
      rw [jet_power,if_neg (by have := Finset.mem_range.mp hi; omega),zero_mul]
    · simp
  exact ⟨⟨low,top ▸ f.nonzero⟩,top⟩

private theorem divide_order {u : ℕ → ℝ} {m : ℕ} (hu : HasOrder u m) {c : ℝ} (hc : c≠0) :
    HasOrder (fun j => u j / c) m := ⟨fun j hj => by simp [hu.1 j hj],div_ne_zero hu.2 hc⟩

private theorem divide_conv (v u : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    convolution v (fun i => u i/c) j = convolution v u j / c := by
  simp only [convolution,← mul_div_assoc,Finset.sum_div]

private theorem sign_normalize {g v : ℝ} (hg : g≠0) : 0<v/g ↔ 0<g*v := by
  constructor
  · intro h
    have hm := mul_pos h (sq_pos_of_ne_zero hg)
    have he : v/g*g^2 = g*v := by field_simp; ring
    rwa [he] at hm
  · intro h
    have hm := div_pos h (sq_pos_of_ne_zero hg)
    have he : g*v/g^2=v/g := by field_simp; ring
    rwa [he] at hm

/-- All the coordinates used by the formal Taylor comparison actually arise
by dividing the three ordinary function jets by the same leading coefficient. -/
def recurrenceSite {F G H a rho : ℝ → ℝ} {t : ℝ}
    (f : ScalarJet F t) (g : ScalarJet G t) (h : ScalarJet H t) (gz : G t=0)
    (hg : AnalyticAt ℝ G t) (hh : AnalyticAt ℝ H t)
    (ha : AnalyticAt ℝ a t) (hl : AnalyticAt ℝ rho t) (hpos : 0 < rho t)
    (rec : F =ᶠ[𝓝 t] deriv G + a*G - rho*H) : Site := by
  have ho : g.order ≠ 0 := by
    intro eq
    have hx := g.expansion.self_of_nhds; rw [eq,pow_zero,one_mul,gz] at hx
    exact g.nonzero hx.symm
  have es : g.order-1+1=g.order := by omega
  refine ⟨fun i => jet F t i/g.unit t,fun i => jet G t i/g.unit t,
    fun i => jet H t i/g.unit t,jet a t,jet rho t,g.order-1,h.order,f.order,
    divide_order f.hasOrder_jet.1 g.nonzero,?_,divide_order h.hasOrder_jet.1 g.nonzero,?_,?_,?_⟩
  · rw [es]; exact divide_order g.hasOrder_jet.1 g.nonzero
  · simp only [es,g.hasOrder_jet.2,div_self g.nonzero]
  · simpa [jet] using hpos
  · intro j
    dsimp only
    rw [functional_jet_recurrence hg hh ha hl rec,divide_conv,divide_conv]
    push_cast; ring

theorem recurrenceSite_gain {F G H a rho : ℝ → ℝ} {t : ℝ}
    (f : ScalarJet F t) (g : ScalarJet G t) (h : ScalarJet H t) (gz : G t=0)
    (hg : AnalyticAt ℝ G t) (hh : AnalyticAt ℝ H t)
    (ha : AnalyticAt ℝ a t) (hl : AnalyticAt ℝ rho t) (hpos : 0 < rho t)
    (rec : F =ᶠ[𝓝 t] deriv G + a*G - rho*H) :
    (recurrenceSite f g h gz hg hh ha hl hpos rec).gain =
      upperContribution F G t - lowerContribution G H t := by
  have ho : g.order ≠ 0 := by
    intro eq
    have hx := g.expansion.self_of_nhds; rw [eq,pow_zero,one_mul,gz] at hx
    exact g.nonzero hx.symm
  simp only [Site.gain,recurrenceSite,upperContribution,lowerContribution,f.data,g.data,h.data,
    show g.order-1+1=g.order by omega,f.hasOrder_jet.2,h.hasOrder_jet.2,
    topTerm,bottomTerm,jump,sign_normalize g.nonzero]

/-- Doubled winding gain of adjacent pairs at each zero of G. -/
theorem recurrence_gain_bound {F G H a rho : ℝ → ℝ} {t : ℝ}
    (f : ScalarJet F t) (g : ScalarJet G t) (h : ScalarJet H t) (gz : G t=0)
    (hg : AnalyticAt ℝ G t) (hh : AnalyticAt ℝ H t)
    (ha : AnalyticAt ℝ a t) (hl : AnalyticAt ℝ rho t) (hpos : 0 < rho t)
    (rec : F =ᶠ[𝓝 t] deriv G + a*G - rho*H) :
    (if g.order ≤ h.order then (2:ℤ) else 0) ≤ upperContribution F G t - lowerContribution G H t := by
  rw [← recurrenceSite_gain f g h gz hg hh ha hl hpos rec]
  have ho : g.order ≠ 0 := by
    intro eq
    have hx := g.expansion.self_of_nhds; rw [eq,pow_zero,one_mul,gz] at hx
    exact g.nonzero hx.symm
  simpa only [recurrenceSite,show g.order-1 < h.order ↔ g.order ≤ h.order by omega] using
    site_gain_bound (recurrenceSite f g h gz hg hh ha hl hpos rec)

end MixedLoewner.Crossings
