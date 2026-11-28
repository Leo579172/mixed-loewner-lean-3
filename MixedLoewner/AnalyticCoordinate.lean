import MixedLoewner.AnalyticZeroFactor

/-! # Vanishing orders in analytic coordinates

Under a ramified change of variable the multiplicities of the two germs
multiply when both orders are finite. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.Analytic

theorem analyticMultiplicity_comp_finite {f φ : ℂ → ℂ} {a : ℂ}
    (hφ : AnalyticAt ℂ φ a) (hf : AnalyticAt ℂ f (φ a)) (hnf : hf.order ≠ ⊤)
    (hnφ : (hφ.sub (analyticAt_const (v := φ a))).order ≠ ⊤) :
    analyticMultiplicity (f ∘ φ) a = analyticMultiplicity f (φ a) *
      analyticMultiplicity (fun w => φ w - φ a) a := by
  have hcent : AnalyticAt ℂ (fun w => φ w - φ a) a := hφ.sub analyticAt_const
  obtain ⟨g,hg,hg0,hfg⟩ := hf.order_ne_top_iff.mp hnf
  obtain ⟨v,hv,hv0,hcv⟩ := hcent.order_ne_top_iff.mp hnφ
  let n := hf.order.toNat
  let m := hcent.order.toNat
  have hfac : (hf.comp hφ).order = ((n*m : ℕ) : ℕ∞) := by
    apply (hf.comp hφ).order_eq_nat_iff.mpr
    refine ⟨fun w => (v w)^n * g (φ w), (hv.pow n).mul (hg.comp hφ),
      mul_ne_zero (pow_ne_zero n hv0) hg0, ?_⟩
    filter_upwards [hφ.continuousAt.tendsto hfg,hcv] with w he hvw
    change f (φ w) = (w-a)^(n*m) * (v w ^n * g (φ w))
    change f (φ w) = (φ w-φ a)^n * g (φ w) at he
    change φ w-φ a = (w-a)^m * v w at hvw
    rw [he,hvw,mul_pow,← pow_mul,Nat.mul_comm m n]
    ring
  rw [analyticMultiplicity_eq (hf.comp hφ),analyticMultiplicity_eq hf,analyticMultiplicity_eq hcent,hfac]
  rfl

end MixedLoewner.Analytic
