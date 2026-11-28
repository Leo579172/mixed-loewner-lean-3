import MixedLoewner.PeriodicScaling
import MixedLoewner.PeriodPairGerms
import MixedLoewner.RealBoundaryWinding

/-! Positive imaginary-axis scaling preserves displaced winding even if
either component vanishes identically. -/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

private def multiplyJet {G a : ℝ→ℝ} {t : ℝ} (g : ScalarJet G t)
    (ha : AnalyticAt ℝ a t) (hp : 0<a t) : ScalarJet (a*G) t where
  order := g.order
  unit := a*g.unit
  regular := ha.mul g.regular
  nonzero := mul_ne_zero hp.ne' g.nonzero
  expansion := by filter_upwards [g.expansion] with x hx; simp only [Pi.mul_apply,hx]; ring

theorem PeriodPair.winding_scale_imag {F G a : ℝ→ℝ} (p : PeriodPair F G)
    (q : PeriodPair F (a*G)) {k : ℤ} (hw : p.Winds k)
    (sf : F=0 ∨ F 0≠0) (sg : G=0 ∨ G 0≠0 ∧ G (2*π)≠0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π))) (pa : ∀ t∈Icc 0 (2*π), 0<a t) : q.Winds k := by
  classical
  rcases sg with rz | ⟨g₀,g₁⟩
  · apply (q.winds_iff_field p.regular (fun _ _=>Eventually.of_forall fun x=>by
      rw [←p.realPart]
      have he := (Complex.re_add_im (p.field (x:ℂ))).symm
      simpa [p.imagPart,rz] using he) k).mpr hw
  have h₀ := left_mem_Icc.mpr two_pi_pos.le
  have h₁ := right_mem_Icc.mpr two_pi_pos.le
  have z₀ : (a*G) 0≠0 := mul_ne_zero (pa _ h₀).ne' g₀
  have z₁ : (a*G) (2*π)≠0 := mul_ne_zero (pa _ h₁).ne' g₁
  obtain ⟨w,hw'⟩ := q.exists_winding z₀ z₁
  suffices w=k by exact this ▸ hw'
  have sets {X Y : Finset ℝ}
      (mX : ∀ x, x∈X ↔ x∈Ioo 0 (2*π) ∧ G x=0)
      (mY : ∀ x, x∈Y ↔ x∈Ioo 0 (2*π) ∧ (a*G) x=0) : Y=X := by
    ext x
    rw [mX,mY]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,(mul_eq_zero.mp h).resolve_left (pa _ (Ioo_subset_Icc_self hx)).ne'⟩
    · rintro ⟨hx,h⟩; exact ⟨hx,by simp [h]⟩
  rcases sf with rfl|f₀
  · obtain ⟨X,mX,eX⟩ := p.imag_only hw g₀ g₁
    obtain ⟨Y,mY,eY⟩ := q.imag_only hw' z₀ z₁
    rw [sets mX mY] at eY
    have hsum (x : ℝ) (hx : x∈X) : (scalarData (a*G) x).1=(scalarData G x).1 := by
      have hi := Ioo_subset_Icc_self ((mX x).mp hx).1
      obtain ⟨g⟩ := local_jet_on_period p.real_analytic.2 ⟨0,h₀,g₀⟩ x hi
      rw [(multiplyJet g (ha x hi) (pa x hi)).data,g.data]; rfl
    have he := Finset.sum_congr rfl (fun x hx=> congrArg (fun j : ℕ=>(j:ℤ)) (hsum x hx))
    rw [he,←eX] at eY; omega
  · obtain ⟨X,mX,eX⟩ := p.upper_sum hw g₀ g₁ ⟨0,h₀,f₀⟩
    obtain ⟨Y,mY,eY⟩ := q.upper_sum hw' z₀ z₁ ⟨0,h₀,f₀⟩
    rw [sets mX mY] at eY
    have he : (∑ t∈X, upperContribution F (a*G) t)=∑ t∈X, upperContribution F G t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hx := Ioo_subset_Icc_self ((mX t).mp ht).1
      obtain ⟨f⟩ := local_jet_on_period p.real_analytic.1 ⟨0,h₀,f₀⟩ t hx
      obtain ⟨g⟩ := local_jet_on_period p.real_analytic.2 ⟨0,h₀,g₀⟩ t hx
      simpa only [one_mul] using upperContribution_scale (a:=(1:ℝ→ℝ)) f g analyticAt_const
        (by exact zero_lt_one) (ha _ hx) (pa _ hx)
    rw [he,←eX] at eY; omega

end MixedLoewner.Crossings
