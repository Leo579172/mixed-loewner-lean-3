import MixedLoewner.KernelJetPerturbation
import MixedLoewner.AnalyticParityShift

/-! The low-multiplicity output perturbation in §14.4. The polynomial
`v = x^k/k!` has `Av(0)=1`; division by this positive analytic unit reduces
`A(g+ηv)` to the signed constant shift of an analytic function. Thus an
output zero of order `l` becomes exactly `l % 2` simple real zeros, while
all input jets below `k` remain fixed. -/
namespace MixedLoewner.AngularSubresultant
open Filter Set
open scoped Topology

/-- Actual local output resolution by a polynomial inhomogeneous perturbation.
The radius can be chosen arbitrarily small, and every sufficiently small
parameter of one fixed sign gives the exact finite simple root count. -/
theorem low_multiplicity_output_resolution {k l : ℕ} {A : Row}
    (monic : A 0 0 = 1) (regular : RegularAt A 0)
    {g : ℝ → ℝ} (hg : ∀ x, AnalyticAt ℝ g x)
    (hl : 0 < l)
    (low : ∀ j < l, iteratedDeriv j (applyRow k A g) 0 = 0)
    (top : iteratedDeriv l (applyRow k A g) 0 ≠ 0)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ r, 0 < r ∧ r < rmax ∧ ∃ E, 0 < E ∧
        ∀ ε, 0 < ε → ε < E →
          ∃ S : Finset ℝ, S.card = l % 2 ∧
            (∀ x ∈ S, x ∈ Ioo (-r / 2) (r / 2)) ∧
            (∀ x ∈ Icc (-r) r,
              applyRow k A (fun y => g y + (σ*ε)*polynomialParticular k y) x = 0 ↔
                x ∈ S) ∧
            (∀ x ∈ S,
              deriv (applyRow k A (fun y => g y + (σ*ε)*polynomialParticular k y)) x ≠ 0) ∧
            (∀ j < k, iteratedDeriv j
              (fun y => g y + (σ*ε)*polynomialParticular k y) 0 =
                iteratedDeriv j g 0) := by
  let w := applyRow k A (polynomialParticular k)
  let q := fun x => applyRow k A g x / w x
  obtain ⟨hq, normalization⟩ := polynomialParticular_output_normalization monic regular hg
  change AnalyticAt ℝ q 0 at hq
  change ∀ᶠ x in 𝓝 (0:ℝ), 0 < w x ∧ ∀ η : ℝ,
    applyRow k A (fun y => g y + η*polynomialParticular k y) x = w x*(q x+η)
      at normalization
  obtain ⟨hw, _, _⟩ := polynomialParticular_image_unit monic regular
  change AnalyticAt ℝ w 0 at hw
  obtain ⟨U, hU, U0, factor⟩ := polynomialParticular_output_factor monic regular hg low top
  change q =ᶠ[𝓝 0] fun x => x^l*U x at factor
  have localIdentity : ∀ᶠ x in 𝓝 (0:ℝ), ∀ η : ℝ,
      applyRow k A (fun y => g y + η*polynomialParticular k y) =ᶠ[𝓝 x]
        fun y => w y*(q y+η) := by
    filter_upwards [eventually_eventually_nhds.mpr normalization] with x hx η
    exact hx.mono (fun y hy => hy.2 η)
  obtain ⟨a, ha, hall⟩ := Metric.eventually_nhds_iff.mp
    (hw.eventually_analyticAt.and (hq.eventually_analyticAt.and
      (normalization.and localIdentity)))
  have capPositive : 0 < min rmax a := lt_min hrmax ha
  obtain ⟨σ, hσ, _, r, hr, hrcap, E, hE, shifts⟩ :=
    MixedLoewner.Analytic.analytic_parity_shift hl hU U0 factor _ capPositive
  have hrmax' : r < rmax := lt_of_lt_of_le hrcap (min_le_left _ _)
  have hra : r < a := lt_of_lt_of_le hrcap (min_le_right _ _)
  have facts (x : ℝ) (hx : x ∈ Icc (-r) r) :=
    hall (show dist x (0:ℝ) < a by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
  refine ⟨σ, hσ, r, hr, hrmax', E, hE, fun ε hε hεE => ?_⟩
  obtain ⟨S, hcard, inside, roots, simple⟩ := shifts ε hε hεE
  refine ⟨S, hcard, inside, ?_, ?_, ?_⟩
  · intro x hx
    have fx := facts x hx
    rw [fx.2.2.1.2 (σ*ε), mul_eq_zero]
    simpa only [ne_of_gt fx.2.2.1.1, false_or] using roots x hx
  · intro x hx
    have near := inside x hx
    have xm : x ∈ Icc (-r) r := ⟨by linarith [near.1], by linarith [near.2]⟩
    have fx := facts x xm
    have qs : deriv q x ≠ 0 := by
      simpa only [deriv_add_const] using simple x hx
    exact (unit_preserves_simple_zero fx.1.differentiableAt fx.2.1.differentiableAt
      (ne_of_gt fx.2.2.1.1) ((roots x xm).mpr hx) qs (fx.2.2.2 (σ*ε))).2
  · intro j hj
    exact polynomialParticular_preserves_lower_jets (hg 0) (σ*ε) j hj

/-- The remaining input jet changes by exactly the inhomogeneous parameter. -/
theorem polynomialParticular_top_jet {k : ℕ} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) (η : ℝ) :
    iteratedDeriv k (fun x => g x + η*polynomialParticular k x) 0 =
      iteratedDeriv k g 0 + η := by
  change iteratedDeriv k (g+(fun _=>η)*polynomialParticular k) 0=_
  rw [iteratedDeriv_add hg.contDiffAt (analyticAt_const.mul (polynomialParticular_analytic k 0)).contDiffAt]
  change iteratedDeriv k g 0+iteratedDeriv k (fun x=>η*polynomialParticular k x) 0=_
  rw [iteratedDeriv_const_mul (polynomialParticular_analytic k 0).contDiffAt,
    polynomialParticular_jet,if_pos rfl,mul_one]

end MixedLoewner.AngularSubresultant
