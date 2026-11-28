import MixedLoewner.PeriodicHolomorphic

/-! Positive analytic scaling of either real component preserves the
displaced winding, including when the two real components vanish together. -/
noncomputable section
open Set Filter Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.HomogeneousBoundary

private def scaleJet {G a : ℝ→ℝ} {t : ℝ} (g : ScalarJet G t)
    (ha : AnalyticAt ℝ a t) (hp : 0<a t) : ScalarJet (a*G) t where
  order := g.order
  unit := a*g.unit
  regular := ha.mul g.regular
  nonzero := mul_ne_zero hp.ne' g.nonzero
  expansion := by
    filter_upwards [g.expansion] with x hx
    simp only [Pi.mul_apply,hx]; ring

theorem upperContribution_scale {F G a b : ℝ→ℝ} {t : ℝ}
    (f : ScalarJet F t) (g : ScalarJet G t) (ha : AnalyticAt ℝ a t) (pa : 0<a t)
    (hb : AnalyticAt ℝ b t) (pb : 0<b t) :
    upperContribution (a*F) (b*G) t=upperContribution F G t := by
  rw [upperContribution,upperContribution,(scaleJet f ha pa).data,(scaleJet g hb pb).data,f.data,g.data]
  simp only [scaleJet,topTerm,jump,Pi.mul_apply]
  simp only [show b t*g.unit t*(a t*f.unit t) = b t*a t*(g.unit t*f.unit t) by ring,
    mul_pos_iff_of_pos_left (mul_pos pb pa)]

theorem PeriodPair.winding_scale {F G a b : ℝ→ℝ} (p : PeriodPair F G)
    (q : PeriodPair (a*F) (b*G)) {k : ℤ} (hw : p.Winds k)
    (g₀ : G 0 ≠ 0) (g₁ : G (2*π) ≠ 0) (fn : ∃ t ∈ Icc 0 (2*π), F t ≠ 0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π))) (hb : AnalyticOnNhd ℝ b (Icc 0 (2*π)))
    (pa : ∀ t∈Icc 0 (2*π), 0<a t) (pb : ∀ t∈Icc 0 (2*π), 0<b t) : q.Winds k := by
  classical
  have h₀ : (0:ℝ)∈Icc 0 (2*π) := left_mem_Icc.mpr two_pi_pos.le
  have h₁ : 2*π∈Icc (0:ℝ) (2*π) := right_mem_Icc.mpr two_pi_pos.le
  have z₀ : (b*G) 0≠0 := mul_ne_zero (pb _ h₀).ne' g₀
  have z₁ : (b*G) (2*π)≠0 := mul_ne_zero (pb _ h₁).ne' g₁
  obtain ⟨w,hw'⟩ := q.exists_winding z₀ z₁
  obtain ⟨X,mX,hX⟩ := p.upper_sum hw g₀ g₁ fn
  obtain ⟨Y,mY,hY⟩ := q.upper_sum hw' z₀ z₁ (by
    obtain ⟨x,hx,nx⟩ := fn; exact ⟨x,hx,mul_ne_zero (pa _ hx).ne' nx⟩)
  have same : Y=X := by
    ext x
    rw [mX,mY]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hx,(mul_eq_zero.mp hy).resolve_left (pb _ (Ioo_subset_Icc_self hx)).ne'⟩
    · rintro ⟨hx,hy⟩
      exact ⟨hx,by simp [hy]⟩
  rw [same] at hY
  have eh : (∑ t ∈ X, upperContribution (a*F) (b*G) t)=∑ t ∈ X, upperContribution F G t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hx := Ioo_subset_Icc_self ((mX t).1 ht).1
    obtain ⟨f⟩ := local_jet_on_period p.real_analytic.1 fn t hx
    obtain ⟨g⟩ := local_jet_on_period p.real_analytic.2 ⟨0,h₀,g₀⟩ t hx
    exact upperContribution_scale f g (ha t hx) (pa t hx) (hb t hx) (pb t hx)
  rw [eh,←hX] at hY
  exact (show w=k by omega) ▸ hw'

end MixedLoewner.Crossings
