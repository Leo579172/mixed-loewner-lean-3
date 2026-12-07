import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! A small signed constant shift resolves a finite-order real analytic zero
into no zeros in even order, and one simple zero in odd order. -/
namespace MixedLoewner.Analytic
open Filter Set
open scoped Topology

private theorem positive_unit_shift {q u : ℝ → ℝ} {l : ℕ}
    (hl : 0 < l) (hu : AnalyticAt ℝ u 0) (hu0 : 0 < u 0)
    (factor : q =ᶠ[𝓝 0] fun x => x ^ l * u x)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ r, 0 < r ∧ r < rmax ∧ ∃ E, 0 < E ∧ ∀ ε, 0 < ε → ε < E →
      ∃ S : Finset ℝ, S.card = l % 2 ∧
        (∀ x ∈ S, x ∈ Ioo (-r / 2) (r / 2)) ∧
        (∀ x ∈ Icc (-r) r, q x + ε = 0 ↔ x ∈ S) ∧
        (∀ x ∈ S, deriv (fun y => q y + ε) x ≠ 0) := by
  classical
  have hq : AnalyticAt ℝ q 0 := ((analyticAt_id.pow l).mul hu).congr factor.symm
  let v : ℝ → ℝ := fun x => (l : ℝ) * u x + x * deriv u x
  have hv : ContinuousAt v 0 :=
    (continuousAt_const.mul hu.continuousAt).add (continuousAt_id.mul hu.deriv.continuousAt)
  have hv0 : 0 < v 0 := by
    dsimp [v]
    simpa using mul_pos (Nat.cast_pos.mpr hl) hu0
  have positive : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < u x ∧ 0 < v x :=
    (hu.continuousAt.eventually (Ioi_mem_nhds hu0)).and
      (hv.eventually (Ioi_mem_nhds hv0))
  have der : ∀ᶠ x in 𝓝 (0 : ℝ), deriv q x = x ^ (l - 1) * v x := by
    filter_upwards [factor.deriv, hu.eventually_analyticAt] with x hx hux
    rw [hx, ((hasDerivAt_pow l x).mul hux.differentiableAt.hasDerivAt).deriv]
    dsimp [v]
    have hp : x ^ l = x ^ (l - 1) * x := by
      rw [←pow_succ]
      congr 1
      omega
    rw [hp]
    ring
  obtain ⟨a, ha, hall⟩ := Metric.eventually_nhds_iff.mp
    (positive.and (factor.and (der.and hq.eventually_analyticAt)))
  let r := min a rmax / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : r < a := by dsimp [r]; have := min_le_left a rmax; linarith
  have hrr : r < rmax := by dsimp [r]; have := min_le_right a rmax; linarith
  have facts (x : ℝ) (hx : x ∈ Icc (-r) r) :
      (0 < u x ∧ 0 < v x) ∧ q x = x ^ l * u x ∧
      deriv q x = x ^ (l - 1) * v x ∧ AnalyticAt ℝ q x := by
    apply hall
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have qcont : ContinuousOn q (Icc (-r) r) :=
    fun x hx => (facts x hx).2.2.2.continuousAt.continuousWithinAt
  refine ⟨r, hr, hrr, ?_⟩
  by_cases heven : Even l
  · refine ⟨1, by norm_num, fun ε hε _ => ⟨∅, ?_, by simp, ?_, by simp⟩⟩
    · simpa using (Nat.even_iff.mp heven).symm
    · intro x hx
      have nonneg : 0 ≤ q x := by
        rw [(facts x hx).2.1]
        exact mul_nonneg (heven.pow_nonneg x) (facts x hx).1.1.le
      simp only [Finset.not_mem_empty, iff_false]
      linarith
  · have hodd : Odd l := Nat.not_even_iff_odd.mp heven
    have hevenpred : Even (l - 1) := by
      rw [Nat.even_sub (by omega)]
      simpa using heven
    have leftmem : -r / 2 ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have qleft : q (-r / 2) < 0 := by
      rw [(facts _ leftmem).2.1]
      exact mul_neg_of_neg_of_pos (hodd.pow_neg (by linarith)) (facts _ leftmem).1.1
    refine ⟨-q (-r / 2), by linarith, fun ε hε hεE => ?_⟩
    have zeroMem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    have qzero : q 0 = 0 := by rw [(facts 0 zeroMem).2.1]; simp [Nat.ne_of_gt hl]
    have qshiftcont : ContinuousOn (fun x => q x + ε) (Icc (-r / 2) 0) :=
      (qcont.mono (by intro x hx; constructor <;> linarith [hx.1, hx.2])).add continuousOn_const
    obtain ⟨z, hz, hzroot⟩ := intermediate_value_Icc (show -r / 2 ≤ 0 by linarith)
      qshiftcont (show (0 : ℝ) ∈ Icc (q (-r / 2) + ε) (q 0 + ε) by
        rw [qzero]; constructor <;> linarith)
    change q z + ε = 0 at hzroot
    have hzstrict : -r / 2 < z ∧ z < 0 := by
      constructor
      · by_contra h
        have heq : z = -r / 2 := le_antisymm (le_of_not_gt h) hz.1
        rw [heq] at hzroot
        linarith
      · by_contra h
        have heq : z = 0 := le_antisymm hz.2 (le_of_not_gt h)
        rw [heq, qzero] at hzroot
        linarith
    have mono : StrictMonoOn q (Icc (-r) 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (qcont.mono (by intro x hx; exact ⟨hx.1, hx.2.trans hr.le⟩))
      intro x hx
      rw [interior_Icc] at hx
      have hxmem : x ∈ Icc (-r) r := ⟨hx.1.le, by linarith [hx.2]⟩
      rw [(facts x hxmem).2.2.1]
      exact mul_pos (hevenpred.pow_pos (ne_of_lt hx.2)) (facts x hxmem).1.2
    refine ⟨{z}, ?_, ?_, ?_, ?_⟩
    · simpa using (Nat.odd_iff.mp hodd).symm
    · intro x hx
      have hxz : x = z := Finset.mem_singleton.mp hx
      subst x
      exact ⟨hzstrict.1, by linarith [hzstrict.2]⟩
    · intro x hx
      rw [Finset.mem_singleton]
      constructor
      · intro hxroot
        have hxneg : x < 0 := by
          by_contra hn
          have nonneg : 0 ≤ q x := by
            rw [(facts x hx).2.1]
            exact mul_nonneg (pow_nonneg (le_of_not_gt hn) _) (facts x hx).1.1.le
          linarith
        have equalq : q x = q z := by linarith
        exact mono.injOn ⟨hx.1, hxneg.le⟩ ⟨by linarith [hzstrict.1], hzstrict.2.le⟩ equalq
      · rintro rfl; exact hzroot
    · intro x hx
      have hxz : x = z := Finset.mem_singleton.mp hx
      subst x
      rw [((facts z ⟨by linarith [hzstrict.1], by linarith [hzstrict.2]⟩).2.2.2.differentiableAt.hasDerivAt.add_const ε).deriv,
        (facts z ⟨by linarith [hzstrict.1], by linarith [hzstrict.2]⟩).2.2.1]
      exact (mul_pos (hevenpred.pow_pos (ne_of_lt hzstrict.2))
        (facts z ⟨by linarith [hzstrict.1], by linarith [hzstrict.2]⟩).1.2).ne'

/-- A constant shift in the sign of the analytic unit replaces an order `l`
zero by exactly `l % 2` simple zeros. The resolving interval may be chosen
arbitrarily small, and every resulting zero lies in its middle half. -/
theorem analytic_parity_shift {q u : ℝ → ℝ} {l : ℕ}
    (hl : 0 < l) (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0)
    (factor : q =ᶠ[𝓝 0] fun x => x ^ l * u x)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * u 0 ∧
      ∃ r, 0 < r ∧ r < rmax ∧ ∃ E, 0 < E ∧ ∀ ε, 0 < ε → ε < E →
        ∃ S : Finset ℝ, S.card = l % 2 ∧
          (∀ x ∈ S, x ∈ Ioo (-r / 2) (r / 2)) ∧
          (∀ x ∈ Icc (-r) r, q x + σ * ε = 0 ↔ x ∈ S) ∧
          (∀ x ∈ S, deriv (fun y => q y + σ * ε) x ≠ 0) := by
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have factorNeg : (fun x => -q x) =ᶠ[𝓝 0] fun x => x ^ l * (-u x) := by
      filter_upwards [factor] with x hx
      rw [hx]
      ring
    obtain ⟨r, hr, hrr, E, hE, all⟩ := positive_unit_shift hl hu.neg (neg_pos.mpr hneg)
      factorNeg rmax hrmax
    refine ⟨-1, Or.inr rfl, by simpa using neg_pos.mpr hneg, r, hr, hrr, E, hE, ?_⟩
    intro ε hε hεE
    obtain ⟨S, hcard, inside, zeros, simple⟩ := all ε hε hεE
    refine ⟨S, hcard, inside, ?_, ?_⟩
    · intro x hx
      rw [←zeros x hx]
      constructor <;> intro h <;> linarith
    · intro x hx
      have hs := simple x hx
      simp only [deriv_add_const, deriv.neg] at hs ⊢
      exact neg_ne_zero.mp hs
  · obtain ⟨r, hr, hrr, E, hE, all⟩ := positive_unit_shift hl hu hpos factor rmax hrmax
    refine ⟨1, Or.inl rfl, by simpa using hpos, r, hr, hrr, E, hE, ?_⟩
    simpa only [one_mul] using all

end MixedLoewner.Analytic
