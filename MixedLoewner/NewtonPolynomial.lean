import MixedLoewner.NewtonBranch

/-! # Convergent ramified branches at simple roots of finite Newton faces -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.NewtonBranch
variable {K : Type*} [RCLike K]

/-- Finite bivariate polynomial, using triples `(coefficient, x degree, y degree)`. -/
def evalTerms (l : List (K × ℕ × ℕ)) (x y : K) : K :=
  (l.map (fun q => q.1*x^q.2.1*y^q.2.2)).sum

def weight (e s : ℕ) (q : K × ℕ × ℕ) : ℕ := e*q.2.1+s*q.2.2

/-- After `x=t^e`, `y=t^s v`, divide out weight `w` term by term. -/
def normalized (l : List (K × ℕ × ℕ)) (e s w : ℕ) (p : K × K) : K :=
  (l.map (fun q => q.1*p.1^(weight e s q-w)*p.2^q.2.2)).sum

/-- The coefficient polynomial on the supporting face of weight `w`. -/
def face (l : List (K × ℕ × ℕ)) (e s w : ℕ) (v : K) : K :=
  (l.map (fun q => if weight e s q = w then q.1*v^q.2.2 else 0)).sum

theorem normalized_at_zero {l : List (K × ℕ × ℕ)} {e s w : ℕ}
    (h : ∀ q ∈ l, w ≤ weight e s q) (v : K) : normalized l e s w (0,v) = face l e s w v := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hw := h q (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simp only [normalized, face, List.map_cons, List.sum_cons] at hl ⊢
    rw [hl]
    by_cases he : weight e s q = w
    · simp [he]
    · simp [he, zero_pow (show weight e s q - w ≠ 0 by omega)]

theorem normalized_eq {l : List (K × ℕ × ℕ)} {e s w : ℕ}
    (h : ∀ q ∈ l, w ≤ weight e s q) (t v : K) :
    evalTerms l (t^e) (t^s*v) = t^w * normalized l e s w (t,v) := by
  induction l with
  | nil => simp [evalTerms,normalized]
  | cons q l ih =>
    have hw := h q (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simp only [evalTerms, normalized, List.map_cons, List.sum_cons] at hl ⊢
    rw [mul_add, hl]
    congr 1
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      q.1 * t^(e*q.2.1) * (t^(s*q.2.2) * v^q.2.2) = q.1 * t^(weight e s q) * v^q.2.2 := by
        rw [weight,pow_add]; ring
      _ = _ := by
        conv_lhs => rw [← Nat.add_sub_of_le hw, pow_add]
        ring

private theorem normalized_analytic (l : List (K × ℕ × ℕ)) (e s w : ℕ) (p : K × K) :
    AnalyticAt K (normalized l e s w) p := by
  induction l with
  | nil => exact analyticAt_const
  | cons q l ih => exact ((analyticAt_const.mul (analyticAt_fst.pow _)).mul (analyticAt_snd.pow _)).add ih

/-- A simple real or complex face root gives an analytic solution in the
ramification parameter. Every nearby root in this normalized chart belongs
to that branch. The polynomial and its other roots can have arbitrary degree
and multiplicities. -/
theorem exists_simple_face_branch {l : List (K × ℕ × ℕ)} {e s w : ℕ}
    (h : ∀ q ∈ l, w ≤ weight e s q) (b : K) (hroot : face l e s w b = 0)
    (hsimple : deriv (face l e s w) b ≠ 0) :
    ∃ g : K → K, g 0 = b ∧ AnalyticAt K g 0 ∧
      (∀ᶠ t in 𝓝 0, evalTerms l (t^e) (t^s*g t) = 0) ∧
      ∀ᶠ p : K × K in 𝓝 (0,b), p.1 ≠ 0 → evalTerms l (p.1^e) (p.1^s*p.2) = 0 → p.2 = g p.1 := by
  let F := normalized l e s w
  have ha : AnalyticAt K F (0,b) := normalized_analytic _ _ _ _ _
  have heq : (fun v : K => F (0,v)) = face l e s w := funext (normalized_at_zero h)
  have hpath : HasDerivAt (fun v : K => ((0:K),v)) (0,1) b :=
    (hasDerivAt_const b 0).prodMk (hasDerivAt_id b)
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt b hpath
  have hv : fderiv K F (0,b) (0,1) ≠ 0 := by
    apply ne_of_eq_of_ne hd.deriv.symm
    simpa only [Function.comp_def,heq] using hsimple
  obtain ⟨g,hg0,hg,hex,hu⟩ := analytic_implicit_branch ha ((normalized_at_zero h b).trans hroot) hv
  refine ⟨g,hg0,hg,?_,?_⟩
  · filter_upwards [hex] with t ht
    rw [normalized_eq h, show normalized l e s w (t,g t) = 0 from ht, mul_zero]
  · filter_upwards [hu] with p hp
    intro hne hz
    apply hp
    rw [normalized_eq h] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)

end MixedLoewner.NewtonBranch
