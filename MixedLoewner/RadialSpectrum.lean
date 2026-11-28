import MixedLoewner.LeadingTerm
import MixedLoewner.LaurentWinding

/-! # Angular frequencies of mixed derivatives of a radial function -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.Analytic.Radial

def WeightOn (R : ℝ) (q : ℤ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < R → ∀ w : ℂ, ‖w‖ = 1 → f (w*z) = w^q*f z

private def mulMap (w : ℂ) : ℂ →L[ℝ] ℂ := (w • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

private theorem derivatives_rotate {R : ℝ} {q : ℤ} {f : ℂ → ℂ}
    (ha : ∀ z, ‖z‖ < R → AnalyticAt ℝ f z) (hf : WeightOn R q f) :
    WeightOn R (q-1) (dz f) ∧ WeightOn R (q+1) (dbar f) := by
  have rule (z : ℂ) (hz : ‖z‖ < R) (w : ℂ) (hw : ‖w‖ = 1) :
      w*dz f (w*z) = w^q*dz f z ∧ conj w*dbar f (w*z) = w^q*dbar f z := by
    have hn : ‖w*z‖ < R := by simpa [norm_mul,hw] using hz
    have hnear : (fun y => f (w*y)) =ᶠ[𝓝 z] fun y => w^q*f y :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono (fun y hy => hf y hy w hw)
    have hLeft := ((ha _ hn).differentiableAt.hasFDerivAt.comp z (mulMap w).hasFDerivAt).fderiv
    have hRight := ((mulMap (w^q)).hasFDerivAt.comp z (ha _ hz).differentiableAt.hasFDerivAt).fderiv
    have hinner (u : ℂ) : fderiv ℝ f (w*z) (w*u) = w^q * fderiv ℝ f z u := by
      have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hnear.fderiv_eq
      change fderiv ℝ (f ∘ HMul.hMul w) z u = fderiv ℝ ((mulMap (w^q)) ∘ f) z u at hh
      rw [hLeft,hRight] at hh
      exact hh
    have ax := hinner 1
    have ay := hinner I
    simp only [mul_one,fderiv_wirtinger,map_one,map_mul,conj_I,mul_neg,mul_one] at ax ay
    constructor
    · linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) ax / 2 - I * ay / 2
    · linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) ax / 2 + I * ay / 2
  have hunit (w : ℂ) (hw : ‖w‖=1) : w*conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  constructor
  · intro z hz w hw
    have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    apply mul_left_cancel₀ hne
    rw [(rule z hz w hw).1,zpow_sub₀ hne,zpow_one,div_eq_mul_inv]
    field_simp
  · intro z hz w hw
    have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    have hh := congrArg (fun x : ℂ => w*x) (rule z hz w hw).2
    simpa only [← mul_assoc,hunit w hw,one_mul,zpow_add₀ hne,zpow_one,mul_comm w (w^q)] using hh

private theorem wirtinger_analytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dz f) z ∧ AnalyticAt ℝ (dbar f) z := by
  have h (w : ℂ) := ((ContinuousLinearMap.apply ℝ ℂ w).analyticAt _).comp hf.fderiv
  have hi : AnalyticAt ℝ (fun x => I*fderiv ℝ f x I) z := analyticAt_const.mul (h I)
  exact ⟨((h 1).sub hi).div analyticAt_const (by norm_num), ((h 1).add hi).div analyticAt_const (by norm_num)⟩

private theorem mixed_add_at {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (bs : List ℂ) : mixed bs (fun t => f t+g t) z = mixed bs f z+mixed bs g z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have hh : mixed bs (fun t => f t+g t) =ᶠ[𝓝 z] fun t => mixed bs f t+mixed bs g t :=
      (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono (fun t ht => ih ht.1 ht.2)
    simp only [mixed,factor,dz,dbar,hh.fderiv_eq,
      fderiv_add (mixed_analyticAt hf bs).differentiableAt (mixed_analyticAt hg bs).differentiableAt,
      ContinuousLinearMap.add_apply]
    ring

private theorem mixed_append_last (bs : List ℂ) (b : ℂ) (f : ℂ → ℂ) :
    mixed (bs++[b]) f = mixed bs (factor b f) := by
  induction bs with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,mixed,ih]

/-- On the circle through z, a mode q subjected to d mixed derivatives has
frequencies q-d through q+d, with no assumption on the operator coefficients. -/
theorem circle_polynomial {R : ℝ} (bs : List ℂ) {q : ℤ} {f : ℂ → ℂ}
    (ha : ∀ z, ‖z‖ < R → AnalyticAt ℝ f z) (hf : WeightOn R q f)
    (z : ℂ) (hz : ‖z‖ < R) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2*bs.length ∧
      ∀ w : ℂ, ‖w‖=1 → w^bs.length * mixed bs f (w*z) = w^q * p.eval w := by
  induction bs using List.reverseRecOn generalizing q f with
  | nil =>
    refine ⟨C (f z),by simp,fun w hw => ?_⟩
    simpa using hf z hz w hw
  | append_singleton bs b ih =>
    let g := fun x => b*dbar f x
    have hd (x : ℂ) (hx : ‖x‖ < R) := wirtinger_analytic (ha x hx)
    have hg (x : ℂ) (hx : ‖x‖ < R) : AnalyticAt ℝ g x := analyticAt_const.mul (hd x hx).2
    obtain ⟨hm,hp⟩ := derivatives_rotate ha hf
    have hgMode : WeightOn R (q+1) g := by
      intro y hy w hw
      simp only [g,hp y hy w hw]
      ring
    obtain ⟨M,hM,vm⟩ := ih (fun x hx => (hd x hx).1) hm
    obtain ⟨P,hP,vp⟩ := ih hg hgMode
    refine ⟨M+X^2*P,?_,fun w hw => ?_⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simpa using hM.trans (show 2*bs.length ≤ 2*(bs.length+1) by omega)
      · have hp2 := (natDegree_mul_le (p := (X^2 : Polynomial ℂ)) (q := P)).trans
          (add_le_add_left hP (X^2 : Polynomial ℂ).natDegree)
        simpa [Nat.mul_add,Nat.add_comm] using hp2
    · have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
      have hzw : ‖w*z‖ < R := by simpa [norm_mul,hw] using hz
      rw [mixed_append_last]
      change w^(bs++[b]).length * mixed bs (fun t => dz f t + g t) (w*z) = _
      rw [mixed_add_at (hd _ hzw).1 (hg _ hzw)]
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,pow_succ,
        eval_add,eval_mul,eval_pow,eval_X]
      calc
        _ = w * ((w^bs.length*mixed bs (dz f) (w*z)) + (w^bs.length*mixed bs g (w*z))) := by ring
        _ = _ := by rw [vm w hw,vp w hw,zpow_sub₀ hne,zpow_add₀ hne,zpow_one]; field_simp; ring

end MixedLoewner.Analytic.Radial
