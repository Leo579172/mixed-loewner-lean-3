import MixedLoewner.LowRankCoefficient
import MixedLoewner.RetainedCutoffDomain

/-! # Drift exits remain in the retained trace domain

An actual nonzero angular derivative cannot lie below the physical rank's
normalization. At a higher drift rank the inherited derivative is the whole
leading coefficient because the input contribution occurs strictly later.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

/-- A nonzero old drift derivative forces the inherited column to have a
nonnegative weight at the new retained rank. -/
theorem old_drift_in_domain_lowRank {d R e δ n k : ℕ} (L : Fin d) (hLR : L.val≤R)
    (he : 0<e) (hδ : 0<δ) (hk : k<L.val)
    (v w : Fin d→ℝ) (hv : Function.Injective v) {a : ℝ} {b : ℝ→ℝ} (hb : AnalyticAt ℝ b 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(d+R))*V i (x^(e:ℝ)⁻¹))
    {Q : ℝ×ℝ→ℝ} (hQ : AnalyticAt ℝ Q (0,a))
    (prev : Carries (centerHeight b e) e (e+δ) (e*R+k*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (nz : iteratedDeriv L.val (fun x=>Q (0,x)) a≠0) : (L.val-k)*δ≤n := by
  by_contra! early
  let path := fun _ : ℝ => a
  let B := shiftedHeight b path δ
  have hB : AnalyticAt ℝ B 0 := shiftedHeight_analytic hb analyticAt_const δ
  have center (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  have within : e*R+k*δ+n < (e+δ)*L.val+(e*(d+R)-e*(d+L.val)) := by
    rw [MixedLoewner.PuiseuxSheets.MeasuredChart.retained_trace_domain hLR]
    have mul : L.val*δ=k*δ+(L.val-k)*δ := by
      conv_lhs => rw [show L.val=k+(L.val-k) by omega,Nat.add_mul]
    omega
  have reg := old_chart_regular he (by omega : e<e+δ) v w hb a φ V hV shape
    (analyticAt_const (v:=(0:ℝ)) (x:=(0:ℂ)))
  exact nz (below_domain_derivative_zero_lowRank L.isLt he
    (Nat.mul_le_mul_left e (Nat.add_le_add_left hLR d)) within v w hv hB
    (analyticAt_const (v:=a)) rfl (Eventually.of_forall center) V φ hV shape hQ prev
    (reg.mono fun _ hr ht => (hr ht).2.2.2))

/-- The inherited angular derivative is the complete corrected coefficient
at a strictly higher drift rank. -/
theorem correctedRankCoefficient_lowRank_at_drift {d R e δ h n k : ℕ}
    (L : Fin d) (hLR : L.val≤R) (hδ : 0<δ) (hk : k<L.val)
    (oldActive : n≤h+(k+1)*δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (g q : ℝ) :
    correctedRankCoefficient_lowRank R L hLR e δ h (n-(L.val-k)*δ) v w hv hw g q=q := by
  have lt : (k+1)*δ<(L.val+1)*δ := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hk) hδ
  have later : n-(L.val-k)*δ<h+(L.val+1)*δ := by omega
  simp [correctedRankCoefficient_lowRank,not_le.mpr later,later.le]

end MixedLoewner.RamifiedTrace
