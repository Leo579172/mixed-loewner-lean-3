import MixedLoewner.AngularTerminalKernel
import MixedLoewner.PeriodicChainFunctions

/-! # Quotient of the positive prefix by its terminal common factor

Proposition 13.2(iii) is an operator factorization: every analytic input
is sent through the same terminal differential operator, followed by a
complete positive quotient chain.  Periodicity is retained throughout.
-/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant
open private periodic_remainder pderiv from MixedLoewner.PeriodicChainFunctions

/-- The heads of both rows in a genuine prefix are monic. -/
theorem GlobalPositivePrefix.leading {s n : ℕ} {p q : Row}
    (chain : GlobalPositivePrefix s n p q) : p 0 = 1 ∧ q 0 = 1 := by
  induction chain with
  | terminal hp hq _ _ _ _ => exact ⟨hp,hq⟩
  | @step n p q u a r hu0 hu bu ha hr hpos he tail ih =>
    refine ⟨?_,ih.1⟩
    funext t
    simpa only [Pi.add_apply, Pi.sub_apply, delay_zero, Pi.zero_apply, add_zero,
      sub_zero, prolong, ih.1, Pi.one_apply] using congrFun (congrFun he 0) t

/-- The first-order monic operator D+a. -/
def firstOrderRow (a : ℝ → ℝ) : Row
  | 0 => 1
  | 1 => a
  | _+2 => 0

theorem applyRow_firstOrder (a f : ℝ → ℝ) :
    applyRow 1 (firstOrderRow a) f = deriv f + a*f := by
  funext t
  simp [applyRow,firstOrderRow,Finset.sum_range_succ,iteratedDeriv_succ]

theorem applyRow_identity (f : ℝ → ℝ) : applyRow 0 identityRow f = f := by
  funext t
  simp [applyRow,identityRow]

/-- Explicit operator factorization of a truncated prefix. -/
structure PrefixFactorization (s n : ℕ) (p q : Row) (period : ℝ) where
  terminal : Row
  higher : Row
  lower : Row
  terminalHead : terminal 0 = 1
  higherHead : higher 0 = 1
  lowerHead : lower 0 = 1
  terminalRegular : ∀ t, RegularAt terminal t
  higherRegular : ∀ t, RegularAt higher t
  lowerRegular : ∀ t, RegularAt lower t
  terminalBound : Bounded terminal s
  higherBound : Bounded higher (n+1)
  lowerBound : Bounded lower n
  terminalPeriodic : PeriodicRow terminal period
  higherPeriodic : PeriodicRow higher period
  lowerPeriodic : PeriodicRow lower period
  quotientChain : GlobalPositiveChain n higher lower
  commonKernel_eq : commonKernel (s+n) p q = analyticKernel s terminal
  higherAction : ∀ f : ℝ → ℝ, (∀ t, AnalyticAt ℝ f t) →
    applyRow (s+n+1) p f = applyRow (n+1) higher (applyRow s terminal f)
  lowerAction : ∀ f : ℝ → ℝ, (∀ t, AnalyticAt ℝ f t) →
    applyRow (s+n) q f = applyRow n lower (applyRow s terminal f)

/-- Construct the quotient operators by the very same backwards recurrence
as the retained prefix, beginning with Q_N=1 and Q_{N-1}=D+a_N. -/
theorem factor_positive_prefix {s n : ℕ} {p q : Row} {period : ℝ}
    (chain : GlobalPositivePrefix (s+1) n p q)
    (hp : PeriodicRow p period) (hq : PeriodicRow q period)
    (hd : s+1 ≤ Module.finrank ℝ (commonKernel (s+1+n) p q)) :
    Nonempty (PrefixFactorization (s+1) n p q period) := by
  induction chain with
  | @terminal p q hp0 hq0 rp rq bp bq =>
    obtain ⟨heq,_,hdiv⟩ := terminal_division_exact hp0 hq0 rp rq bp bq hd
    let a := quotient p q
    have ar : ∀ t, AnalyticAt ℝ a t := fun t => regular_quotient (rp t) (rq t)
    have ap : Function.Periodic a period := by
      intro t
      change p 1 (t+period)-prolong q 1 (t+period) = p 1 t-prolong q 1 t
      simp only [prolong,hp 1 t,hq 1 t,pderiv (hq 0) t]
    refine ⟨{
      terminal := q, higher := firstOrderRow a, lower := identityRow
      terminalHead := hq0, higherHead := rfl, lowerHead := rfl
      terminalRegular := rq
      higherRegular := ?_
      lowerRegular := ?_
      terminalBound := bq
      higherBound := ?_
      lowerBound := ?_
      terminalPeriodic := hq
      higherPeriodic := ?_
      lowerPeriodic := ?_
      quotientChain := GlobalPositiveChain.terminal rfl
      commonKernel_eq := heq
      higherAction := ?_
      lowerAction := ?_ }⟩
    · intro t j
      match j with
      | 0 => exact analyticAt_const
      | 1 => exact ar t
      | _+2 => exact analyticAt_const
    · intro t j
      cases j <;> exact analyticAt_const
    · intro j hj
      match j with
      | 0 => omega
      | 1 => omega
      | _+2 => rfl
    · intro j hj
      cases j with
      | zero => omega
      | succ j => rfl
    · intro j
      match j with
      | 0 => exact fun _ => rfl
      | 1 => exact ap
      | _+2 => exact fun _ => rfl
    · intro j
      cases j <;> exact fun _ => rfl
    · intro f hf
      rw [applyRow_firstOrder]
      conv_lhs => rw [hdiv]
      rw [applyRow_add,applyRow_delay,applyRow_scale]
      funext t
      exact congrArg (fun x => x + a t * applyRow (s+1) q f t)
        (applyRow_prolong (s+1) (rq t) bq (hf t)).self_of_nhds
    · intro f _
      exact (applyRow_identity (applyRow (s+1) q f)).symm
  | @step n p q u a r hu0 hu bu ha hr hpos he tail ih =>
    have heads := tail.leading
    obtain ⟨pa,pr,pu⟩ := periodic_remainder hp hq heads.1 hu0 hpos he
    have hK : commonKernel (s+1+(n+1)) p q = commonKernel (s+1+n) q u := by
      simpa only [Nat.add_assoc] using commonKernel_division tail.regular.1 tail.bounded.1
        (fun t => (hpos t).ne') he
    obtain ⟨D⟩ := ih hq pu (by rwa [←hK])
    let top := prolong D.higher + delay (scale a D.higher) - delay (delay (scale r D.lower))
    have topRegular (t : ℝ) : RegularAt top t := fun j =>
      ((regular_prolong (D.higherRegular t) j).add
        (regular_delay (fun k => (ha t).mul (D.higherRegular t k)) j)).sub
        (regular_delay (regular_delay (fun k => (hr t).mul (D.lowerRegular t k))) j)
    have topBound : Bounded top (n+2) := by
      intro j hj
      funext t
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ j => simp [top,prolong,delay,scale,D.higherBound (j+2) (by omega),
            D.higherBound (j+1) (by omega),D.lowerBound j (by omega)]
    have topPeriodic : PeriodicRow top period := by
      intro j t
      cases j with
      | zero => simpa [top,prolong,delay] using D.higherPeriodic 0 t
      | succ j =>
        cases j with
        | zero =>
          simp [top,prolong,delay,scale,D.higherPeriodic 1 t,D.higherPeriodic 0 t,pa t,
            pderiv (D.higherPeriodic 0) t]
        | succ j =>
          simp [top,prolong,delay,scale,D.higherPeriodic (j+2) t,D.higherPeriodic (j+1) t,
            D.lowerPeriodic j t,pa t,pr t,pderiv (D.higherPeriodic (j+1)) t]
    refine ⟨{
      terminal := D.terminal, higher := top, lower := D.higher
      terminalHead := D.terminalHead
      higherHead := ?_
      lowerHead := D.higherHead
      terminalRegular := D.terminalRegular
      higherRegular := topRegular
      lowerRegular := D.higherRegular
      terminalBound := D.terminalBound
      higherBound := topBound
      lowerBound := D.higherBound
      terminalPeriodic := D.terminalPeriodic
      higherPeriodic := topPeriodic
      lowerPeriodic := D.higherPeriodic
      quotientChain := GlobalPositiveChain.step D.lowerHead D.lowerRegular D.lowerBound ha hr hpos rfl D.quotientChain
      commonKernel_eq := hK.trans D.commonKernel_eq
      higherAction := ?_
      lowerAction := ?_ }⟩
    · funext t
      simp [top,prolong,delay,D.higherHead]
    · intro f hf
      let H := applyRow (s+1) D.terminal f
      have hH (t : ℝ) : AnalyticAt ℝ H t := applyRow_regular _ (D.terminalRegular t) (hf t)
      have original : applyRow (s+1+(n+1)+1) p f =
          deriv (applyRow (s+1+n+1) q f) + a * applyRow (s+1+n+1) q f -
            r * applyRow (s+1+n) u f := by
        funext t
        exact (apply_division_step (tail.regular.1 t) tail.bounded.1 (hf t)
          (fun j => Filter.EventuallyEq.of_eq (congrFun he j))).self_of_nhds
      rw [original,D.higherAction f hf,D.lowerAction f hf]
      funext t
      exact (apply_division_step (D.higherRegular t) D.higherBound (hH t)
        (fun _ => Filter.EventuallyEq.rfl)).self_of_nhds.symm
    · intro f hf
      simpa only [Nat.add_assoc] using D.higherAction f hf

end MixedLoewner.AngularSubresultant

namespace MixedLoewner.SlopeOperator
open AngularSubresultant

/-- The complete periodic quotient chain for the actual low-degree angular
mixed operator, with equality of the operator actions on every analytic input. -/
theorem physical_angular_quotient_chain (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length) :
    Nonempty (PrefixFactorization (bs.length-m) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) (2*Real.pi)) := by
  have chain := physical_truncated_global_angular_chain b bs hb m (by simp only [List.length_cons]; omega)
  have order : (b::bs).length-(m+1)=(bs.length-m-1)+1 := by simp only [List.length_cons]; omega
  rw [order] at chain
  have dim := physical_angular_common_kernel_dimension b bs hb m
  have low : bs.length-m-1+1 ≤ Module.finrank ℝ
      (commonKernel (bs.length-m-1+1+m)
        (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)) := by
    rw [show bs.length-m-1+1+m=bs.length by omega]
    simpa only [order] using dim
  have per := physical_angular_rows_periodic (b::bs) m
  have h := factor_positive_prefix chain per.1 per.2.1 low
  simpa only [show bs.length-m-1+1=bs.length-m by omega] using h

end MixedLoewner.SlopeOperator
