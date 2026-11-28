import MixedLoewner.AngularDivision

/-! Strictly positive monic differential remainder chains of arbitrary length.
At each point, algebraic operations choose concrete coefficients analytic
on a neighborhood of that point. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

def Bounded (p : Row) (d : ℕ) := ∀ j, d < j → p j = 0

def identityRow : Row
  | 0 => 1
  | _+1 => 0

/-- There are n division stages, followed by the identity order-zero row.
Each signed equation holds coefficientwise on a neighborhood of t. -/
inductive PositiveChain (t : ℝ) : ℕ → Row → Row → Prop
  | terminal {p q : Row} (hq : q = identityRow) : PositiveChain t 0 p q
  | step {n : ℕ} {p q s : Row} {a r : ℝ → ℝ}
      (hs0 : s 0 = 1) (hs : RegularAt s t) (bounded : Bounded s n)
      (ha : AnalyticAt ℝ a t) (hr : AnalyticAt ℝ r t) (positive : 0 < r t)
      (equation : ∀ j, p j =ᶠ[𝓝 t]
        (prolong q + delay (scale a q) - delay (delay (scale r s))) j)
      (tail : PositiveChain t n q s) : PositiveChain t (n+1) p q

theorem bounded_normalized_raw {n : ℕ} {p q : Row} (hp : Bounded p (n+2))
    (hq : Bounded q (n+1)) : Bounded (normalize (raw p q)) n := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    funext x
    simp [normalize,raw,prolong,hp (j+1+2) (by omega),hq (j+1+2) (by omega),
      hq (j+1+1) (by omega)]

private theorem sign_succ (k : ℕ) : (-1:ℝ)^((k+1)*((k+1)-1)/2) =
    (-1:ℝ)^k * (-1:ℝ)^(k*(k-1)/2) := by
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ' k 1,Nat.choose_one_right,pow_add]

/-- Alternating signs of the principal minors force a full positive chain.
Each next coefficient is obtained by actual monic differentiation and division. -/
theorem finite_positive_chain (n : ℕ) (p q : Row) (t : ℝ)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hp : RegularAt p t) (hq : RegularAt q t)
    (bp : Bounded p (n+1)) (bq : Bounded q n)
    (sign : ∀ k, 0 < k → k ≤ n+1 → 0 < (-1:ℝ)^(k*(k-1)/2) * delta k p (delay q) t) :
    PositiveChain t n p q := by
  induction n generalizing p q with
  | zero =>
    apply PositiveChain.terminal
    funext j
    cases j with
    | zero => exact hq0
    | succ j => exact bq _ (by omega)
  | succ n ih =>
    let u := raw p q
    let s := normalize u
    let r (x : ℝ) := -(u 0 x)
    let a := quotient p q
    have hu : RegularAt u t := regular_raw hp hq
    have hr : 0 < r t := by
      have h := sign 2 (by decide) (by omega)
      rw [delta_two p q hp0 hq0] at h
      norm_num at h
      exact neg_pos.mpr h
    have hz : u 0 t ≠ 0 := ne_of_lt (neg_pos.mp hr)
    have hs : RegularAt s t := regular_normalize hu hz
    have hs0 : s 0=1 := rfl
    have bs : Bounded s n := bounded_normalized_raw bp bq
    refine PositiveChain.step hs0 hs bs (regular_quotient hp hq) (hu 0).neg hr ?_ ?_
    · intro j
      change p j =ᶠ[𝓝 t] (prolong q + delay (scale a q) - delay (delay (scale r s))) j
      have hn (m : ℕ) : u m =ᶠ[𝓝 t] -scale r s m := by
        filter_upwards [scale_normalize hu hz m] with x hx
        simpa [r,s,scale] using hx
      have hd := division p q hp0 hq0
      cases j with
      | zero =>
        apply Filter.Eventually.of_forall; intro x
        have h := congrFun (congrFun hd 0) x; simpa [delay] using h
      | succ j =>
        cases j with
        | zero =>
          apply Filter.Eventually.of_forall; intro x
          have h := congrFun (congrFun hd 1) x; simpa [delay,a] using h
        | succ j =>
          filter_upwards [hn j] with x hx
          have h := congrFun (congrFun hd (j+2)) x
          change u j x = -(scale r s j x) at hx
          change p (j+2) x = prolong q (j+2) x + scale a q (j+1) x + u j x at h
          change _ = prolong q (j+2) x + scale a q (j+1) x - scale r s j x
          rw [hx] at h; exact h
    · apply ih q s hq0 hs0 hq hs bq bs
      intro k hk hkn
      have h := sign (k+1) (by omega) (by omega)
      rw [sign_succ, delta_recursion k p q t hp0 hq0 hp hq hz] at h
      have e : (-1:ℝ)^k * (-1)^(k*(k-1)/2) * (u 0 t^k * delta k q (delay s) t) =
          r t ^ k * ((-1)^(k*(k-1)/2) * delta k q (delay s) t) := by
        rw [show r t = (-1)*u 0 t by simp [r],mul_pow]; ring
      rw [e] at h
      exact pos_of_mul_pos_right h (pow_pos hr k).le

end MixedLoewner.AngularSubresultant
