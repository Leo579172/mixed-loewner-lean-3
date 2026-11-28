import MixedLoewner.AngularPositiveChain

/-! Application of the monic coefficient-row recurrence to an arbitrary analytic
test function on an affine angular chart. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace MixedLoewner.AngularSubresultant

def applyRow (d : ℕ) (p : Row) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (d+1), p j x * iteratedDeriv (d-j) f x

private theorem analytic_iter {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (m : ℕ) :
    AnalyticAt ℝ (iteratedDeriv m f) t := by
  induction m with
  | zero => simpa
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem applyRow_regular (d : ℕ) {p : Row} {f : ℝ → ℝ} {t : ℝ}
    (hp : RegularAt p t) (hf : AnalyticAt ℝ f t) : AnalyticAt ℝ (applyRow d p f) t :=
  by
  unfold applyRow
  exact Finset.analyticAt_sum _ (fun j _ => (hp j).fun_mul (analytic_iter hf _))

theorem applyRow_delay (d : ℕ) (p : Row) (f : ℝ → ℝ) :
    applyRow (d+1) (delay p) f = applyRow d p f := by
  funext t
  simp [applyRow,Finset.sum_range_succ' _ (d+1)]

theorem applyRow_scale (d : ℕ) (a : ℝ → ℝ) (p : Row) (f : ℝ → ℝ) :
    applyRow d (scale a p) f = a * applyRow d p f := by
  funext t; simp [applyRow,scale,mul_assoc,Finset.mul_sum]

theorem applyRow_add (d : ℕ) (p q : Row) (f : ℝ → ℝ) :
    applyRow d (p+q) f = applyRow d p f + applyRow d q f := by
  funext t; simp [applyRow,add_mul,Finset.sum_add_distrib]

theorem applyRow_sub (d : ℕ) (p q : Row) (f : ℝ → ℝ) :
    applyRow d (p-q) f = applyRow d p f - applyRow d q f := by
  funext t; simp [applyRow,sub_mul,Finset.sum_sub_distrib]

theorem applyRow_congr (d : ℕ) {p q : Row} {t : ℝ} (h : ∀ j, p j =ᶠ[𝓝 t] q j) (f : ℝ → ℝ) :
    applyRow d p f =ᶠ[𝓝 t] applyRow d q f := by
  filter_upwards [(Filter.eventually_all_finset (range (d+1))).2 (fun j _ => h j)] with x hx
  exact Finset.sum_congr rfl (fun j hj => by rw [hx j hj])

private theorem applyRow_prolong_at (d : ℕ) {q : Row} {f : ℝ → ℝ} {t : ℝ}
    (hq : ∀ j ∈ range (d+1), AnalyticAt ℝ (q j) t) (hb : q (d+1) = 0)
    (hf : AnalyticAt ℝ f t) :
    applyRow (d+1) (prolong q) f t = deriv (applyRow d q f) t := by
  let A (j : ℕ) := q j t * iteratedDeriv (d+1-j) f t
  let B (j : ℕ) := deriv (q j) t * iteratedDeriv (d-j) f t
  have H (j : ℕ) (hj : j ∈ range (d+1)) : HasDerivAt
      (fun x => q j x * iteratedDeriv (d-j) f x) (B j + A j) t := by
    have hdeg : d+1-j=(d-j)+1 := by have := mem_range.mp hj; omega
    simpa only [A,B,hdeg,iteratedDeriv_succ] using
      (hq j hj).differentiableAt.hasDerivAt.mul (analytic_iter hf (d-j)).differentiableAt.hasDerivAt
  have hd := (HasDerivAt.sum (u:=range (d+1)) H).deriv
  change _ = deriv (fun x => ∑ j ∈ range (d+1), q j x * iteratedDeriv (d-j) f x) t
  rw [hd,Finset.sum_add_distrib,applyRow,Finset.sum_range_succ']
  have hentry (j : ℕ) : prolong q (j+1) t * iteratedDeriv (d+1-(j+1)) f t = A (j+1) + B j := by
    simp [A,B,prolong,add_mul]
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ j ∈ range (d+1), A (j+1)) + A 0 = ∑ j ∈ range (d+1), A j := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ]
    simp [A,hb]
  change _ + A 0 = _
  linarith

theorem applyRow_prolong (d : ℕ) {q : Row} {f : ℝ → ℝ} {t : ℝ}
    (hq : RegularAt q t) (hb : Bounded q d) (hf : AnalyticAt ℝ f t) :
    applyRow (d+1) (prolong q) f =ᶠ[𝓝 t] deriv (applyRow d q f) := by
  filter_upwards [(Filter.eventually_all_finset (range (d+1))).mpr
    (fun j _ => (hq j).eventually_analyticAt), hf.eventually_analyticAt] with x hx hfx
  exact applyRow_prolong_at d hx (hb _ (by omega)) hfx

/-- Applying any chain step to the same analytic input preserves its first-order
differential relation, including the sign of the lower row. -/
theorem apply_division_step {n : ℕ} {p q s : Row} {a r f : ℝ → ℝ} {t : ℝ}
    (hq : RegularAt q t) (hbq : Bounded q (n+1)) (hf : AnalyticAt ℝ f t)
    (h : ∀ j, p j =ᶠ[𝓝 t] (prolong q + delay (scale a q) - delay (delay (scale r s))) j) :
    applyRow (n+2) p f =ᶠ[𝓝 t] deriv (applyRow (n+1) q f) +
      a * applyRow (n+1) q f - r * applyRow n s f := by
  apply (applyRow_congr (n+2) h f).trans
  rw [applyRow_sub,applyRow_add,applyRow_delay,applyRow_delay,applyRow_delay,applyRow_scale,applyRow_scale]
  exact ((applyRow_prolong (n+1) hq hbq hf).add Filter.EventuallyEq.rfl).sub Filter.EventuallyEq.rfl

/-- Actual functions and analytic coefficients at every level of the same chain.
Level zero is the higher-order input, and the final level is the test function. -/
structure ChainFunctions (n : ℕ) (t : ℝ) (p q : Row) (f : ℝ → ℝ) where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  first : F 0 = applyRow (n+1) p f
  second : F 1 = applyRow n q f
  last : F (n+1) = f
  regular : ∀ j ≤ n+1, AnalyticAt ℝ (F j) t
  coefficients : ∀ j < n, AnalyticAt ℝ (a j) t ∧ AnalyticAt ℝ (r j) t ∧ 0 < r j t
  recurrence : ∀ j < n, F j =ᶠ[𝓝 t] deriv (F (j+1)) +
    a j * F (j+1) - r j * F (j+2)

/-- Evaluate a complete positive differential-operator chain on one analytic input. -/
theorem chain_functions {n : ℕ} {p q : Row} {f : ℝ → ℝ} {t : ℝ}
    (chain : PositiveChain t n p q) (hp : RegularAt p t) (hq : RegularAt q t)
    (hb : Bounded q n) (hf : AnalyticAt ℝ f t) : Nonempty (ChainFunctions n t p q f) := by
  induction chain with
  | @terminal p q eq =>
    subst q
    let F : ℕ → ℝ → ℝ | 0 => applyRow 1 p f | _+1 => f
    exact ⟨⟨F,0,0,rfl,by funext x; simp [F,applyRow,identityRow],rfl,
      fun j _ => by cases j with
                     | zero => exact applyRow_regular 1 hp hf
                     | succ j => exact hf,
      fun j h => False.elim (by omega),fun j h => False.elim (by omega)⟩⟩
  | @step n p q s a r hs0 hs hbs ha hr hpos h tail ih =>
    obtain ⟨T⟩ := ih hq hs hbs
    let F : ℕ → ℝ → ℝ | 0 => applyRow (n+2) p f | j+1 => T.F j
    let A : ℕ → ℝ → ℝ | 0 => a | j+1 => T.a j
    let R : ℕ → ℝ → ℝ | 0 => r | j+1 => T.r j
    refine ⟨⟨F,A,R,rfl,T.first,T.last,?_,?_,?_⟩⟩
    · intro j hj
      cases j with
      | zero => exact applyRow_regular _ hp hf
      | succ j => exact T.regular j (by omega)
    · intro j hj
      cases j with
      | zero => exact ⟨ha,hr,hpos⟩
      | succ j => exact T.coefficients j (by omega)
    · intro j hj
      cases j with
      | zero =>
        change _ =ᶠ[𝓝 t] deriv (T.F 0) + a*T.F 0 - r*T.F 1
        rw [T.first,T.second]; exact apply_division_step hq hb hf h
      | succ j => exact T.recurrence j (by omega)

open TaylorToeplitz HomogeneousBoundary

/-- Normalized Taylor coefficients of a genuine analytic functional recurrence.
This also applies after an analytic chart or gauge change. -/
theorem functional_jet_recurrence {F G H a r : ℝ → ℝ} {t : ℝ}
    (hg : AnalyticAt ℝ G t) (hh : AnalyticAt ℝ H t)
    (ha : AnalyticAt ℝ a t) (hr : AnalyticAt ℝ r t)
    (rec : F =ᶠ[𝓝 t] deriv G + a*G - r*H) (j : ℕ) :
    jet F t j = (j+1:ℝ)*jet G t (j+1) +
      convolution (jet a t) (jet G t) j - convolution (jet r t) (jet H t) j := by
  rw [← jet_convolution (ha.mul hg) ha hg Filter.EventuallyEq.rfl,
      ← jet_convolution (hr.mul hh) hr hh Filter.EventuallyEq.rfl]
  simp only [jet,rec.iteratedDeriv_eq j,
    iteratedDeriv_sub ((hg.deriv.add (ha.mul hg)).contDiffAt (n:=j)) ((hr.mul hh).contDiffAt (n:=j)),
    iteratedDeriv_add (hg.deriv.contDiffAt (n:=j)) ((ha.mul hg).contDiffAt (n:=j)),
    iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem ChainFunctions.jet_recurrence {n : ℕ} {t : ℝ} {p q : Row} {f : ℝ → ℝ}
    (T : ChainFunctions n t p q f) (j : ℕ) (hj : j < n) (m : ℕ) :
    jet (T.F j) t m = (m+1:ℝ)*jet (T.F (j+1)) t (m+1) +
      convolution (jet (T.a j) t) (jet (T.F (j+1)) t) m -
      convolution (jet (T.r j) t) (jet (T.F (j+2)) t) m :=
  functional_jet_recurrence (T.regular _ (by omega)) (T.regular _ (by omega))
    (T.coefficients _ hj).1 (T.coefficients _ hj).2.1 (T.recurrence _ hj) m

end MixedLoewner.AngularSubresultant
