import MixedLoewner.AngularGlobalFunctions
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A global positive division chain with periodic initial operators has
periodic quotient coefficients, remainders, and evaluated profiles. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

abbrev PeriodicRow (p : Row) (T : ℝ) := ∀ i, Function.Periodic (p i) T

private theorem pderiv {f : ℝ→ℝ} {T : ℝ} (h : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  rw [←deriv_comp_add_const,show (fun y=>f (y+T))=f from funext h]

theorem applyRow_periodic (n : ℕ) {p : Row} {T : ℝ} {f : ℝ→ℝ}
    (hp : PeriodicRow p T) (hf : Function.Periodic f T) : Function.Periodic (applyRow n p f) T := by
  have hi (j : ℕ) : Function.Periodic (iteratedDeriv j f) T := by
    induction j with
    | zero => simpa using hf
    | succ j ih => rw [iteratedDeriv_succ]; exact pderiv ih
  intro x
  unfold applyRow
  exact Finset.sum_congr rfl (fun j _=>by rw [hp _ x,hi _ x])

private theorem periodic_remainder {p q s : Row} {a r : ℝ→ℝ} {T : ℝ}
    (hp : PeriodicRow p T) (hq : PeriodicRow q T) (q0 : q 0=1) (s0 : s 0=1)
    (hr : ∀ x, 0<r x) (h : p=prolong q+delay (scale a q)-delay (delay (scale r s))) :
    Function.Periodic a T ∧ Function.Periodic r T ∧ PeriodicRow s T := by
  have par : Function.Periodic a T := by
    have h₁ (x : ℝ) : p 1 x=q 1 x+a x := by
      simpa [prolong,delay,scale,q0] using congrFun (congrFun h 1) x
    intro x
    linarith [h₁ (x+T),h₁ x,hp 1 x,hq 1 x]
  have h₂ (j : ℕ) (x : ℝ) : p (j+2) x=q (j+2) x+deriv (q (j+1)) x+a x*q (j+1) x-r x*s j x := by
    exact congrFun (congrFun h (j+2)) x
  have pr (j : ℕ) (x : ℝ) : r (x+T)*s j (x+T)=r x*s j x := by
    have hh := h₂ j (x+T)
    rw [hp _ x,hq _ x,pderiv (hq _) x,par x,hq _ x] at hh
    linarith [h₂ j x]
  have perR : Function.Periodic r T := fun x=>by simpa only [s0,Pi.one_apply,mul_one] using pr 0 x
  exact ⟨par,perR,fun j x=>mul_left_cancel₀ (hr x).ne' (by simpa only [perR x] using pr j x)⟩

structure PeriodicChainFunctions (n : ℕ) (p q : Row) (f : ℝ→ℝ) (period : ℝ)
    extends GlobalChainFunctions n p q f where
  perF : ∀ j≤n+1, Function.Periodic (F j) period
  perA : ∀ j≤n, Function.Periodic (a j) period
  perR : ∀ j<n, Function.Periodic (r j) period

theorem periodic_chain_functions {period : ℝ} {n : ℕ} {p q : Row} {f : ℝ → ℝ}
    (chain : GlobalPositiveChain n p q) (hp0 : p 0=1) (hq0 : q 0=1)
    (hp : ∀ t, RegularAt p t) (hq : ∀ t, RegularAt q t)
    (hb : Bounded q n) (hf : ∀ t, AnalyticAt ℝ f t)
    (pp : PeriodicRow p period) (pq : PeriodicRow q period) (pf : Function.Periodic f period) :
    Nonempty (PeriodicChainFunctions n p q f period) := by
  induction chain with
  | @terminal p q eq =>
    subst q
    let F : ℕ → ℝ → ℝ | 0 => applyRow 1 p f | _+1 => f
    let A : ℕ → ℝ → ℝ := fun _ => p 1
    refine ⟨⟨⟨F,A,0,rfl,?_,rfl,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
    · funext x; simp [F,applyRow,identityRow]
    · intro j _ t
      cases j with
      | zero => exact applyRow_regular 1 (hp t) (hf t)
      | succ j => exact hf t
    · intro _ _ t; exact hp t 1
    · intro _ hj; omega
    · intro _ hj; omega
    · funext t
      simp [F,A,applyRow,Finset.sum_range_succ,hp0,iteratedDeriv_succ]
    · intro j _; cases j with
      | zero => exact applyRow_periodic 1 pp pf
      | succ j => exact pf
    · intro _ _; exact pp 1
    · intro _ hj; omega
  | @step n p q s a r hs0 hs hbs ha hr hpos h tail ih =>
    obtain ⟨pa,pr,ps⟩ := periodic_remainder pp pq hq0 hs0 hpos h
    obtain ⟨T⟩ := ih hq0 hs0 hq hs hbs pq ps
    let F : ℕ → ℝ → ℝ | 0 => applyRow (n+2) p f | j+1 => T.F j
    let A : ℕ → ℝ → ℝ | 0 => a | j+1 => T.a j
    let R : ℕ → ℝ → ℝ | 0 => r | j+1 => T.r j
    refine ⟨⟨⟨F,A,R,rfl,T.first,T.last,?_,?_,?_,?_,T.terminal⟩,?_,?_,?_⟩⟩
    · intro j hj t
      cases j with
      | zero => exact applyRow_regular _ (hp t) (hf t)
      | succ j => exact T.regular j (by omega) t
    · intro j hj t
      cases j with
      | zero => exact ha t
      | succ j => exact T.along j (by omega) t
    · intro j hj t
      cases j with
      | zero => exact ⟨hr t,hpos t⟩
      | succ j => exact T.positive j (by omega) t
    · intro j hj
      cases j with
      | zero =>
        change _ = deriv (T.F 0) + a*T.F 0-r*T.F 1
        rw [T.first,T.second]
        funext t
        exact (apply_division_step (hq t) hb (hf t) (fun j => (congrFun h j) ▸ Filter.EventuallyEq.rfl)).self_of_nhds
      | succ j => exact T.recurrence j (by omega)
    · intro j hj
      cases j with
      | zero => exact applyRow_periodic _ pp pf
      | succ j => exact T.perF j (by omega)
    · intro j hj
      cases j with
      | zero => exact pa
      | succ j => exact T.perA j (by omega)
    · intro j hj
      cases j with
      | zero => exact pr
      | succ j => exact T.perR j (by omega)

end MixedLoewner.AngularSubresultant
