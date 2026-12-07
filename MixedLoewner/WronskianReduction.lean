import MixedLoewner.WronskianRowUniqueness
import MixedLoewner.SmoothRowApply

/-!
# The scalar Wronskian derivative identity

The identity in Proposition 14.1 is proved by actual differential-operator
factorization. The lower Wronskian is required to be nonzero only at the
evaluation point. Thus this theorem applies away from the distinguished ray;
the continuity extension and counting at that ray are handled separately.
-/

noncomputable section
open Matrix Finset Filter
open scoped BigOperators Topology ContDiff

namespace MixedLoewner.Analytic
open AngularSubresultant

/-- The two successive Wronskian operators have an actual monic first-order
left quotient wherever both kernel Wronskians are nonzero. -/
theorem wronskian_operator_factorization {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (φ v : ℝ → ℝ) {t : ℝ}
    (hψ : ∀ j, AnalyticAt ℝ (ψ j) t) (hφ : AnalyticAt ℝ φ t)
    (hv : ContDiff ℝ ∞ v)
    (hW : scalarWronskian ψ t ≠ 0)
    (hA : scalarWronskian (Fin.snoc ψ φ) t ≠ 0) :
    let Q := wronskianRow ψ
    let r := applyRow n Q φ
    applyRow (n+1) (wronskianRow (Fin.snoc ψ φ)) v t =
      deriv (applyRow n Q v) t - deriv r t / r t * applyRow n Q v t := by
  let Q := wronskianRow ψ
  let r := applyRow n Q φ
  let a (x : ℝ) := -deriv r x / r x
  let P := prolong Q + delay (scale a Q)
  have hQ : RegularAt Q t := wronskianRow_regular ψ hψ hW
  have hbQ : Bounded Q n := wronskianRow_bounded ψ
  have hr : r t ≠ 0 := by
    dsimp [r, Q]
    rw [wronskianRow_apply]
    exact div_ne_zero hA hW
  have hbP : Bounded P (n+1) := by
    intro j hj
    funext x
    cases j with
    | zero => omega
    | succ j =>
      simp [P, prolong, delay, scale, hbQ j (by omega), hbQ (j+1) (by omega)]
  have hP0 : P 0 t = 1 := by
    simpa [P, prolong, delay, Q] using wronskianRow_monic ψ t hW
  have heval (w : ℝ → ℝ) (hw : AnalyticAt ℝ w t) :
      applyRow (n+1) P w t = deriv (applyRow n Q w) t + a t * applyRow n Q w t := by
    rw [applyRow_add, applyRow_delay, applyRow_scale]
    change applyRow (n+1) (prolong Q) w t + _ = _
    rw [(applyRow_prolong n hQ hbQ hw).self_of_nhds]
    rfl
  have hPF (j : Fin (n+1)) :
      applyRow (n+1) P ((Fin.snoc ψ φ : Fin (n+1) → ℝ → ℝ) j) t = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      rw [heval φ hφ]
      change deriv r t + (-deriv r t / r t) * r t = 0
      field_simp
    · simp only [Fin.snoc_castSucc]
      rw [heval (ψ i) (hψ i)]
      have hz : applyRow n Q (ψ i) = 0 := wronskianRow_annihilates ψ i
      rw [hz]
      simp
  have hrow := row_eq_wronskianRow_at (Fin.snoc ψ φ) P t hA hP0 hbP hPF
  have heq : applyRow (n+1) P v t =
      applyRow (n+1) (wronskianRow (Fin.snoc ψ φ)) v t := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hrow j]
  change applyRow (n+1) (wronskianRow (Fin.snoc ψ φ)) v t =
    deriv (applyRow n Q v) t - deriv r t / r t * applyRow n Q v t
  rw [← heq, applyRow_add, applyRow_delay, applyRow_scale]
  change applyRow (n+1) (prolong Q) v t + a t * applyRow n Q v t = _
  rw [applyRow_prolong_smooth_at n hQ hbQ hv]
  simp [a, sub_eq_add_neg, neg_div, neg_mul]

/-- The scalar Wronskian identity used for cyclic Rolle. It holds for smooth
inputs, including the cutoff perturbations of the weighted theorem. -/
theorem wronskian_ratio_derivative {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (φ v : ℝ → ℝ) {t : ℝ}
    (hψ : ∀ j, AnalyticAt ℝ (ψ j) t) (hφ : AnalyticAt ℝ φ t)
    (hv : ContDiff ℝ ∞ v)
    (hW : scalarWronskian ψ t ≠ 0)
    (hA : scalarWronskian (Fin.snoc ψ φ) t ≠ 0) :
    deriv (fun x => scalarWronskian (Fin.snoc ψ v) x /
        scalarWronskian (Fin.snoc ψ φ) x) t =
      scalarWronskian ψ t / scalarWronskian (Fin.snoc ψ φ) t *
        applyRow (n+1) (wronskianRow (Fin.snoc ψ φ)) v t := by
  let Q := wronskianRow ψ
  let r := applyRow n Q φ
  let z := applyRow n Q v
  have hQ : RegularAt Q t := wronskianRow_regular ψ hψ hW
  have hr : DifferentiableAt ℝ r t := (applyRow_regular n hQ hφ).differentiableAt
  have hz : DifferentiableAt ℝ z t := applyRow_differentiableAt_smooth n hQ hv
  have hre : r t = scalarWronskian (Fin.snoc ψ φ) t / scalarWronskian ψ t :=
    wronskianRow_apply ψ φ t
  have hrn : r t ≠ 0 := hre ▸ div_ne_zero hA hW
  have hfull : AnalyticAt ℝ (scalarWronskian (Fin.snoc ψ φ)) t := by
    apply scalarWronskian_analytic
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hφ
    · simpa using hψ i
  have he : (fun x => scalarWronskian (Fin.snoc ψ v) x /
      scalarWronskian (Fin.snoc ψ φ) x) =ᶠ[𝓝 t] fun x => z x / r x := by
    filter_upwards [(scalarWronskian_analytic ψ hψ).continuousAt.eventually_ne hW,
      hfull.continuousAt.eventually_ne hA] with x hx hax
    dsimp [z, r, Q]
    rw [wronskianRow_apply, wronskianRow_apply]
    field_simp
  rw [he.deriv_eq, deriv_div hz hr hrn]
  have hfactor := wronskian_operator_factorization ψ φ v hψ hφ hv hW hA
  change applyRow (n+1) (wronskianRow (Fin.snoc ψ φ)) v t =
    deriv z t - deriv r t / r t * z t at hfactor
  rw [hfactor]
  have hscale : scalarWronskian ψ t / scalarWronskian (Fin.snoc ψ φ) t = (r t)⁻¹ := by
    rw [hre]
    field_simp
  rw [hscale]
  field_simp
  ring

end MixedLoewner.Analytic
