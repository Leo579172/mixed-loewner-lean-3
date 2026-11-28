import MixedLoewner.AngularSites
import MixedLoewner.HarmonicGermIndex

/-! # Winding of a real potential and its angular derivative -/
noncomputable section
open Set Real Complex Filter Metric
open scoped Topology BigOperators ComplexConjugate
namespace MixedLoewner.Analytic.Gradient
open MixedLoewner.Crossings

def radialD (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z z

def angularD (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z (I*z)

/-- Alignment of the radial derivative with the value at points critical
for the restriction of the potential to their circle. -/
def criticalSign (u : ℂ → ℝ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝[≠] 0, angularD u z = 0 → 0 < (u z-u 0)*radialD u z

theorem polar_gradient {u : ℂ → ℝ} {z : ℂ} (h : DifferentiableAt ℝ u z) :
    2*(z*dz (asComplex u) z) = (⟨radialD u z,-angularD u z⟩:ℂ) := by
  let L := fderiv ℝ u z
  have D : fderiv ℝ (asComplex u) z = ofRealCLM.comp L :=
    (ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have decomp (w : ℂ) : L w = w.re*L 1+w.im*L I := by
    have eq : w = w.re • (1:ℂ) + w.im • I := by simp [Complex.real_smul,Complex.re_add_im]
    calc
      L w = L (w.re • (1:ℂ) + w.im • I) := congrArg L eq
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  rw [dz,D,Complex.mk_eq_add_mul_I]
  change 2*(z*((↑(L 1)-I*↑(L I))/2)) = ↑(L z) + ↑(-L (I*z))*I
  rw [decomp z,decomp (I*z),Complex.I_mul_re,Complex.I_mul_im]
  push_cast
  conv_lhs => rw [←Complex.re_add_im z]
  linear_combination -(↑(L I) * ↑z.im : ℂ) * Complex.I_sq

theorem analytic_circleMap (r t : ℝ) : AnalyticAt ℝ (circleMap 0 r) t := by
  have h : AnalyticAt ℝ (fun θ : ℝ => (r:ℂ)*Complex.exp ((θ:ℂ)*I)) t :=
    analyticAt_const.mul ((analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp ((ofRealCLM.analyticAt _).mul analyticAt_const))
  rw [show circleMap (0:ℂ) r = (fun θ : ℝ => (r:ℂ)*Complex.exp ((θ:ℂ)*I)) from funext (circleMap_zero r)]
  exact h

theorem deriv_circle_value {u : ℂ → ℝ} {r t : ℝ} (hu : DifferentiableAt ℝ u (circleMap 0 r t)) :
    deriv (fun s => u (circleMap 0 r s)) t = angularD u (circleMap 0 r t) := by
  simpa only [angularD,mul_comm I] using (hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)).deriv

/-- If a projection is a potential and the companion is the negative of its
derivative, every real-axis zero contributes minus one to the crossing sum. -/
theorem winding_of_value_derivative {h : ℝ → ℝ} {g : ℝ → ℂ}
    (ha : AnalyticOnNhd ℝ g (Icc 0 (2*π)))
    (hre : ∀ t, (g t).re = h t)
    (him : ∀ t ∈ Icc 0 (2*π), (g t).im = -deriv h t)
    (h0 : h 0 ≠ 0) (hT : h (2*π) ≠ 0) {k : ℤ} (w : angularWinding g k) :
    ∃ X : Finset ℝ, (∀ x, x ∈ X ↔ x ∈ Ioo 0 (2*π) ∧ h x=0) ∧ (X.card:ℤ) = 2*k := by
  obtain ⟨X,hX⟩ := real_analytic_projection_zeros two_pi_pos.le ha (by rwa [hre])
  have W := winding_from_actual_crossings w ha.continuousOn (by rwa [hre]) (by rwa [hre]) X hX
  have aa : AnalyticOnNhd ℝ h (Icc 0 (2*π)) := by
    intro t ht; simpa only [Function.comp_def,Complex.reCLM_apply,hre] using (Complex.reCLM.analyticAt _).comp (ha t ht)
  have charge (x : ℝ) (hx : x ∈ X) : crossingCharge g x = -1 := by
    obtain ⟨inter,zero⟩ := (hX x).mp hx
    have inside := Ioo_subset_Icc_self inter
    have hn : (g x).im ≠ 0 := by
      intro hi
      obtain ⟨_,_,hw,_⟩ := w
      exact (hw x inside).1 (Complex.ext (by simpa using zero) (by simpa using hi))
    obtain ⟨a⟩ := local_jet_on_period aa ⟨0,left_mem_Icc.mpr two_pi_pos.le,h0⟩ x inside
    have ng : deriv h x ≠ 0 := by simpa [him x inside] using hn
    have jet1 : MixedLoewner.TaylorToeplitz.jet h x 1 = deriv h x := by simp [MixedLoewner.TaylorToeplitz.jet]
    have eq : a.order = 1 := by
      have nz : a.order ≠ 0 := fun e => (a.order_zero.mp e) ((hre x) ▸ zero)
      by_contra e
      exact ng (jet1 ▸ a.hasOrder_jet.1.1 1 (by omega))
    have lead : a.unit x = deriv h x := by simpa only [eq,jet1] using a.hasOrder_jet.2.symm
    let b := a.congr (funext hre).symm
    have cp := crossingCharge_of_jet (g:=g) b hn
    change crossingCharge g x = HomogeneousBoundary.jump 0 a.order (a.unit x * (g x).im) at cp
    rw [cp,eq,lead,him x inside]
    have ne : ¬ 0 < deriv h x * -deriv h x := by nlinarith [sq_pos_of_ne_zero ng]
    simp only [HomogeneousBoundary.jump,zero_add,Nat.mod_eq_of_lt (by decide : 1 < 2),if_true,if_neg ne]
  refine ⟨X,fun x => by simpa only [hre] using hX x,?_⟩
  rw [Finset.sum_congr rfl charge] at W
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] at W
  omega

end MixedLoewner.Analytic.Gradient
