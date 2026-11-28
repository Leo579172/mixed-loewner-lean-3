import MixedLoewner.AngularGlobalChain

/-! One global sequence of evaluated affine profiles, including its terminal
derivative relation. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

structure GlobalChainFunctions (n : ℕ) (p q : Row) (f : ℝ → ℝ) where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  first : F 0=applyRow (n+1) p f
  second : F 1=applyRow n q f
  last : F (n+1)=f
  regular : ∀ j ≤ n+1, ∀ t, AnalyticAt ℝ (F j) t
  along : ∀ j ≤ n, ∀ t, AnalyticAt ℝ (a j) t
  positive : ∀ j < n, ∀ t, AnalyticAt ℝ (r j) t ∧ 0<r j t
  recurrence : ∀ j < n, F j = deriv (F (j+1)) + a j*F (j+1) - r j*F (j+2)
  terminal : F n = deriv f+a n*f

def GlobalChainFunctions.atPoint {n : ℕ} {p q : Row} {f : ℝ → ℝ}
    (T : GlobalChainFunctions n p q f) (t : ℝ) : ChainFunctions n t p q f where
  F := T.F
  a := T.a
  r := T.r
  first := T.first
  second := T.second
  last := T.last
  regular j hj := T.regular j hj t
  coefficients j hj := ⟨T.along j (by omega) t,T.positive j hj t⟩
  recurrence j hj := (T.recurrence j hj) ▸ Filter.EventuallyEq.rfl

theorem global_chain_functions {n : ℕ} {p q : Row} {f : ℝ → ℝ}
    (chain : GlobalPositiveChain n p q) (hp0 : p 0=1) (hq0 : q 0=1)
    (hp : ∀ t, RegularAt p t) (hq : ∀ t, RegularAt q t)
    (hb : Bounded q n) (hf : ∀ t, AnalyticAt ℝ f t) : Nonempty (GlobalChainFunctions n p q f) := by
  induction chain with
  | @terminal p q eq =>
    subst q
    let F : ℕ → ℝ → ℝ | 0 => applyRow 1 p f | _+1 => f
    let A : ℕ → ℝ → ℝ := fun _ => p 1
    refine ⟨⟨F,A,0,rfl,?_,rfl,?_,?_,?_,?_,?_⟩⟩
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
  | @step n p q s a r hs0 hs hbs ha hr hpos h tail ih =>
    obtain ⟨T⟩ := ih hq0 hs0 hq hs hbs
    let F : ℕ → ℝ → ℝ | 0 => applyRow (n+2) p f | j+1 => T.F j
    let A : ℕ → ℝ → ℝ | 0 => a | j+1 => T.a j
    let R : ℕ → ℝ → ℝ | 0 => r | j+1 => T.r j
    refine ⟨⟨F,A,R,rfl,T.first,T.last,?_,?_,?_,?_,T.terminal⟩⟩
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

end MixedLoewner.AngularSubresultant
