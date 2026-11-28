import MixedLoewner.GradientBranchSign
import MixedLoewner.GradientTransfer

/-! Exact winding formula for the number of actual level-set intersections
on every sufficiently small circle of the original analytic potential. -/
noncomputable section
open Complex Real Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

private theorem rotate_winding {f : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (cont : ContinuousOn f (sphere (0:ℂ) r)) (nz : ∀ z ∈ sphere (0:ℂ) r, f z≠0)
    {k : ℤ} (hw : circleWinding f r k) (α : ℝ) :
    circleWinding (fun z => f (circleMap 0 1 α*z)) r k := by
  let rot (p : ℝ × ℂ) := circleMap 0 1 (p.1*α) * p.2
  have mem (s : ℝ) (z : ℂ) (hz : z ∈ sphere 0 r) : rot (s,z) ∈ sphere 0 r := by
    simpa [rot,mem_sphere,dist_zero_right,norm_mul,norm_circleMap_zero] using hz
  have cR : Continuous rot := ((continuous_circleMap 0 1).comp (continuous_fst.mul continuous_const)).mul continuous_snd
  let H (s : ℝ) (z : ℂ) := f (rot (s,z))
  have hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) :=
    cont.comp cR.continuousOn (fun p hp => mem p.1 p.2 hp.2)
  have hn (s : ℝ) (_ : s∈Icc (0:ℝ) 1) (z : ℂ) (hz : z∈sphere 0 r) : H s z≠0 := nz _ (mem s z hz)
  have h0 : H 0=f := by funext z; simp [H,rot,circleMap_zero]
  have h1 : H 1=fun z => f (circleMap 0 1 α*z) := by funext z; simp [H,rot]
  simpa [h1] using (circleWinding_iff_of_homotopy hr hc hn k).mp (h0 ▸ hw)

theorem circle_level_count {u : ℂ → ℝ} {r : ℝ} (hr : 0<r)
    (ha : AnalyticOnNhd ℝ u (sphere 0 r))
    (hs : ∀ z ∈ sphere 0 r, angularD u z=0 → 0<(u z-u 0)*radialD u z)
    {k : ℤ} (hw : circleWinding (dz (asComplex u)) r k) :
    ∃ X : Finset ℂ, (∀ z, z∈X ↔ z∈sphere 0 r ∧ u z=u 0) ∧
      (X.card:ℤ)=2*(k+1) ∧ ∀ z∈X, angularD u z≠0 := by
  classical
  let V (z : ℂ) : ℂ := ⟨u z-u 0,-angularD u z⟩
  let Z := circleMap (0:ℂ) r
  have mz (t : ℝ) : Z t∈sphere 0 r := circleMap_mem_sphere _ hr.le t
  have aw : circleWinding V r (1+k) := gradient_value_winding hr ha hs hw
  have av (z : ℂ) (hz : z∈sphere 0 r) : AnalyticAt ℝ V z :=
    analytic_pair ((ha _ hz).sub analyticAt_const) (analytic_apply (ha _ hz) (analyticAt_const.mul analyticAt_id)).neg
  have nv (z : ℂ) (hz : z∈sphere 0 r) : V z≠0 := by
    intro eq
    have e : u z-u 0=0 := congrArg Complex.re eq
    have g : angularD u z=0 := neg_eq_zero.mp (congrArg Complex.im eq)
    exact (ne_of_gt (hs z hz g)) (by rw [e,zero_mul])
  have seam : ∃ a : ℝ, u (Z a)≠u 0 := by
    by_contra! eq
    have E : (fun t => u (Z t))=fun _ => u 0 := funext eq
    have D := deriv_circle_value (r:=r) (t:=0) (ha _ (mz _)).differentiableAt
    change deriv (fun t => u (Z t)) 0 = angularD u (Z 0) at D
    rw [E,deriv_const] at D
    have H := hs _ (mz 0) D.symm
    simp [eq] at H
  obtain ⟨a,seam⟩ := seam
  let c := circleMap (0:ℂ) 1 a
  have cn : ‖c‖=1 := by simp [c,norm_circleMap_zero]
  have c0 : c≠0 := by intro e; simp [e] at cn
  let W (t : ℝ) := c*Z t
  have mw (t : ℝ) : W t∈sphere 0 r := by simpa [W,mem_sphere,dist_zero_right,norm_mul,cn] using mz t
  have W0 : W 0=Z a := by simp [W,c,Z,circleMap_zero]; ring
  have We : W (2*π)=W 0 := by exact congrArg (c*·) (periodic_circleMap 0 r).eq
  have cW (t : ℝ) : AnalyticAt ℝ W t := analyticAt_const.mul (analytic_circleMap r t)
  have hder (t : ℝ) : deriv (fun s : ℝ => u (W s)-u 0) t = angularD u (W t) := by
    have dc : HasDerivAt W (I*W t) t := by
      convert (hasDerivAt_circleMap (0:ℂ) r t).const_mul c using 1
      dsimp [W,Z]; ring
    exact (((ha _ (mw t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t dc).sub_const (u 0)).deriv
  have rot := rotate_winding hr (fun z hz => (av z hz).continuousAt.continuousWithinAt) nv aw a
  have seam0 : u (W 0)-u 0≠0 := sub_ne_zero.mpr (W0 ▸ seam)
  obtain ⟨J,hJ,hcard⟩ := winding_of_value_derivative (g:=fun t => V (W t))
    (h:=fun t => u (W t)-u 0) (fun t _ => (av _ (mw t)).comp (cW t)) (fun _ => rfl)
    (fun t _ => congrArg Neg.neg (hder t).symm) seam0 (by simpa only [We] using seam0) rot
  refine ⟨J.image W,?_,?_,?_⟩
  · intro z
    constructor
    · intro hit; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hit
      exact ⟨mw _,sub_eq_zero.mp ((hJ _).mp ht).2⟩
    · rintro ⟨sphere,uz⟩
      have mv : c⁻¹*z ∈ Metric.sphere 0 |r| := by
        simpa [mem_sphere,dist_zero_right,norm_mul,cn,abs_of_pos hr] using sphere
      rw [← image_circleMap_Ioc] at mv
      obtain ⟨t,ht,et⟩ := mv
      have ez : W t=z := by change c*circleMap 0 r t=z; rw [et,mul_inv_cancel_left₀ c0]
      have ht' : t < 2*π := lt_of_le_of_ne ht.2 (fun eq => by
        subst t; apply seam0; rw [← We,ez,uz,sub_self])
      exact Finset.mem_image.mpr ⟨t,(hJ _).mpr ⟨⟨ht.1,ht'⟩,by rw [ez,uz,sub_self]⟩,ez⟩
  · have inj : Set.InjOn W (↑J : Set ℝ) := by
      intro t ht s hs' e
      exact injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) hr.ne' (a:=0) (b:=2*π) (by simp)
        ⟨((hJ _).mp ht).1.1.le,((hJ _).mp ht).1.2⟩
        ⟨((hJ _).mp hs').1.1.le,((hJ _).mp hs').1.2⟩ (mul_left_cancel₀ c0 e)
    rw [Finset.card_image_of_injOn inj]; omega
  · intro z hz e
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have g := hs _ (mw t) e
    rw [((hJ _).mp ht).2,zero_mul] at g; exact lt_irrefl _ g

end MixedLoewner.Analytic.Gradient
