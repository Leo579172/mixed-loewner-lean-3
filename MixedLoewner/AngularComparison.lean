import MixedLoewner.UpperWindingTerms
import MixedLoewner.AngularSites

/-! # Positive differential comparison gives a gain in actual displaced winding -/
noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic

/-- A holomorphic representative of a pair of periodic real functions near
one period. Closure is only needed on sufficiently small upper parallels. -/
structure PeriodPair (F G : ℝ → ℝ) where
  field : ℂ → ℂ
  regular : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ field (t:ℂ)
  realPart : ∀ t : ℝ, (field (t:ℂ)).re = F t
  imagPart : ∀ t : ℝ, (field (t:ℂ)).im = G t
  closed : ∀ᶠ s : ℝ in 𝓝[>] 0, field ⟨2*π,s⟩ = field ⟨0,s⟩

def PeriodPair.Winds {F G} (p : PeriodPair F G) (k : ℤ) :=
  ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ => p.field ⟨t,s⟩) k

theorem PeriodPair.exists_winding {F G} (p : PeriodPair F G) (n₀ : G 0 ≠ 0) (n₁ : G (2*π) ≠ 0) :
    ∃ k, p.Winds k := by
  apply exists_displaced_winding p.regular _ _ p.closed
  · intro eq
    exact n₀ (by simp [←p.imagPart,eq])
  · intro eq
    exact n₁ (by rw [←p.imagPart,eq]; rfl)

theorem PeriodPair.real_analytic {F G} (p : PeriodPair F G) :
    AnalyticOnNhd ℝ F (Icc 0 (2*π)) ∧ AnalyticOnNhd ℝ G (Icc 0 (2*π)) := by
  have hc t ht : AnalyticAt ℝ (fun y : ℝ => p.field (y:ℂ)) t :=
    ((p.regular t ht).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  constructor
  · intro t ht
    simpa only [Function.comp_def,Complex.reCLM_apply,p.realPart] using
      (Complex.reCLM.analyticAt _).comp (hc t ht)
  · intro t ht
    simpa only [Function.comp_def,Complex.imCLM_apply,p.imagPart] using
      (Complex.imCLM.analyticAt _).comp (hc t ht)

theorem PeriodPair.upper_sum {F G} (p : PeriodPair F G) {k} (w : p.Winds k)
    (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0) (fn : ∃ t ∈ Icc 0 (2*π), F t ≠ 0) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t = 0) ∧
      2*k = ∑ t ∈ X, upperContribution F G t := by
  simpa only [p.realPart,p.imagPart] using displaced_winding_upper_terms p.regular
    (by simpa [←p.imagPart] using g₀) (by simpa only [p.imagPart] using g₁)
    (by simpa only [p.realPart] using fn) w

theorem PeriodPair.lower_sum {G H} (p : PeriodPair G H) {k} (w : p.Winds k)
    (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0) (hn : ∃ t ∈ Icc 0 (2*π), H t ≠ 0) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t = 0) ∧
      2*k = ∑ t ∈ X, lowerContribution G H t := by
  simpa only [p.realPart,p.imagPart] using displaced_winding_lower_terms p.regular
    (by simpa [←p.realPart] using g₀) (by simpa only [p.realPart] using g₁)
    (by simpa only [p.imagPart] using hn) w

/-- Each zero of G at which ord H ≥ ord G contributes at least one full
turn. The finite set in the conclusion is the actual filtered zero set. -/
theorem positive_winding_comparison {F G H a r : ℝ → ℝ} (p : PeriodPair F G) (q : PeriodPair G H)
    {j k : ℤ} (wp : p.Winds j) (wq : q.Winds k) (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0)
    (fn : ∃ t ∈ Icc 0 (2*π), F t ≠ 0) (hn : ∃ t ∈ Icc 0 (2*π), H t ≠ 0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π))) (hr : AnalyticOnNhd ℝ r (Icc 0 (2*π)))
    (pos : ∀ t ∈ Icc 0 (2*π), 0 < r t)
    (rec : ∀ t ∈ Ioo 0 (2*π), F =ᶠ[𝓝 t] deriv G + a*G - r*H) :
    ∃ T : Finset ℝ,
      (∀ t, t ∈ T ↔ t ∈ Ioo 0 (2*π) ∧ G t = 0 ∧ (scalarData G t).1 ≤ (scalarData H t).1) ∧
      (T.card:ℤ) ≤ j-k := by
  classical
  obtain ⟨X,memX,up⟩ := p.upper_sum wp g₀ g₁ fn
  obtain ⟨Y,memY,lo⟩ := q.lower_sum wq g₀ g₁ hn
  have xy : Y=X := Finset.ext (fun t => (memY t).trans (memX t).symm)
  subst Y
  let P (t : ℝ) := (scalarData G t).1 ≤ (scalarData H t).1
  refine ⟨X.filter P,fun t => by simp [memX,P,and_assoc],?_⟩
  have localBound (t : ℝ) (ht : t ∈ X) : (if P t then (2:ℤ) else 0) ≤
      upperContribution F G t - lowerContribution G H t := by
    have h := (memX t).mp ht
    have seg := Ioo_subset_Icc_self h.1
    obtain ⟨f⟩ := local_jet_on_period p.real_analytic.1 fn t seg
    obtain ⟨g⟩ := local_jet_on_period q.real_analytic.1 ⟨2*π,right_mem_Icc.mpr two_pi_pos.le,g₁⟩ t seg
    obtain ⟨h'⟩ := local_jet_on_period q.real_analytic.2 hn t seg
    simpa only [P,g.data,h'.data] using recurrence_gain_bound f g h' h.2
      (q.real_analytic.1 t seg) (q.real_analytic.2 t seg) (ha t seg) (hr t seg) (pos t seg) (rec t h.1)
  have total := Finset.sum_le_sum localBound
  rw [← Finset.sum_filter,Finset.sum_sub_distrib,←up,←lo] at total
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  change ((X.filter P).card : ℤ)*2 ≤ 2*j-2*k at total
  omega

end MixedLoewner.Crossings
