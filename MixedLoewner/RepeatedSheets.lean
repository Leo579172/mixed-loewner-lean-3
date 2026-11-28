import MixedLoewner.LeadingTerm

/-! # Repeated real sheets and isolated mixed outputs

Near an ordinary point of a real Puiseux branch, the input locally factors
as a power of a vanishing function times an analytic function. Each mixed
factor can consume at most one power. Thus a repeated real sheet of
multiplicity greater than the operator order cannot accumulate at an
isolated output zero. The local factors may vary with the point.
-/

noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.Analytic

private theorem factor_germ_at {x : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 x] g) (β : ℂ) :
    factor β f =ᶠ[𝓝 x] factor β g := by
  have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  filter_upwards [hd] with y hy
  simp only [factor, dz, dbar, hy]

theorem factor_mul_at {x : ℂ} {f g : ℂ → ℂ} (β : ℂ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    factor β (fun y => f y*g y) x = f x * factor β g x + g x * factor β f x := by
  simp only [factor,dz,dbar,fderiv_mul hf hg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem factor_pow_succ_at {x : ℂ} {f : ℂ → ℂ} (β : ℂ)
    (hf : DifferentiableAt ℝ f x) (n : ℕ) :
    factor β (fun y => f y^(n+1)) x = (n+1 : ℂ) * f x^n * factor β f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (fun y => f y ^ (n+1+1)) = (fun y => f y^(n+1)*f y) by funext y; rw [pow_succ _ (n+1)]]
    rw [factor_mul_at β (hf.pow (n+1)) hf, ih, pow_succ]
    push_cast
    ring

/-- Locally the output retains at least n powers after all d derivatives,
provided the input contains n+d powers. -/
theorem mixed_preserves_power {x : ℂ} (bs : List ℂ) (n : ℕ) {f φ v : ℂ → ℂ}
    (hφ : AnalyticAt ℝ φ x) (hv : AnalyticAt ℝ v x)
    (hf : f =ᶠ[𝓝 x] (fun y => φ y^(n+bs.length) * v y)) :
    ∃ w : ℂ → ℂ, AnalyticAt ℝ w x ∧
      mixed bs f =ᶠ[𝓝 x] (fun y => φ y^n * w y) := by
  induction bs generalizing n with
  | nil => exact ⟨v,hv,by simpa only [List.length_nil,Nat.add_zero,mixed] using hf⟩
  | cons β bs ih =>
    have he : n + (β :: bs).length = n+1+bs.length := by simp; omega
    rw [he] at hf
    obtain ⟨g,hg,heg⟩ := ih (n+1) hf
    let w (y : ℂ) := φ y * factor β g y + ((n+1 : ℂ) * g y) * factor β φ y
    have hdf : AnalyticAt ℝ (factor β φ) x := mixed_analyticAt hφ [β]
    have hdg : AnalyticAt ℝ (factor β g) x := mixed_analyticAt hg [β]
    refine ⟨w,(hφ.mul hdg).add ((analyticAt_const.mul hg).mul hdf),?_⟩
    apply (factor_germ_at heg β).trans
    filter_upwards [hφ.eventually_analyticAt, hg.eventually_analyticAt] with y hφy hgy
    rw [factor_mul_at (f := fun t => φ t^(n+1)) β (hφy.pow (n+1)).differentiableAt hgy.differentiableAt,
      factor_pow_succ_at β hφy.differentiableAt n, pow_succ]
    dsimp only [w]
    ring

/-- A sheet of multiplicity strictly above the order forces a zero of the actual
mixed operator at that point. This holds with arbitrary symbol parameters. -/
theorem mixed_zero_of_repeated_sheet {x : ℂ} (bs : List ℂ) {f φ v : ℂ → ℂ} {m : ℕ}
    (hm : bs.length < m) (hφ : AnalyticAt ℝ φ x) (hv : AnalyticAt ℝ v x)
    (hzero : φ x = 0) (hf : f =ᶠ[𝓝 x] (fun y => φ y^m * v y)) :
    mixed bs f x = 0 := by
  have he : m-bs.length+bs.length = m := by omega
  obtain ⟨w,_,hw⟩ := mixed_preserves_power (f := f) bs (m-bs.length) hφ hv (by simpa only [he] using hf)
  have hm' : m-bs.length ≠ 0 := by omega
  simpa only [hzero,zero_pow hm',zero_mul] using hw.eq_of_nhds

/-- Isolation rules out arbitrarily close points on high-multiplicity real sheets.
No analyticity of their defining equations at the center itself is assumed. -/
theorem no_accumulating_repeated_sheet {f : ℂ → ℂ} (bs : List ℂ)
    (hi : IsolatedZero (mixed bs f)) :
    ¬ (∀ r : ℝ, 0 < r → ∃ x : ℂ, 0 < ‖x‖ ∧ ‖x‖ < r ∧
      ∃ (m : ℕ) (φ v : ℂ → ℂ), bs.length < m ∧ AnalyticAt ℝ φ x ∧ AnalyticAt ℝ v x ∧
        φ x = 0 ∧ f =ᶠ[𝓝 x] (fun y => φ y^m * v y)) := by
  obtain ⟨_,r,hr,hn⟩ := hi
  intro h
  obtain ⟨x,hx,hxr,m,φ,v,hm,hφ,hv,hzero,hf⟩ := h r hr
  exact hn x hx hxr (mixed_zero_of_repeated_sheet bs hm hφ hv hzero hf)

end MixedLoewner.Analytic
