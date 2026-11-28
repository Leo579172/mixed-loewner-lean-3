import MixedLoewner.AngularChainEvaluation

/-! One common differential chain on the entire affine line. The coefficients
are canonical quotients of real functions, analytic everywhere, with pointwise
strict positivity and exact global identities. -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

inductive GlobalPositiveChain : ℕ → Row → Row → Prop
  | terminal {p q : Row} (hq : q = identityRow) : GlobalPositiveChain 0 p q
  | step {n : ℕ} {p q s : Row} {a r : ℝ → ℝ}
      (hs0 : s 0=1) (hs : ∀ t, RegularAt s t) (bounded : Bounded s n)
      (ha : ∀ t, AnalyticAt ℝ a t) (hr : ∀ t, AnalyticAt ℝ r t) (positive : ∀ t, 0<r t)
      (equation : p = prolong q + delay (scale a q) - delay (delay (scale r s)))
      (tail : GlobalPositiveChain n q s) : GlobalPositiveChain (n+1) p q

theorem global_positive_chain (n : ℕ) (p q : Row) (hp0 : p 0=1) (hq0 : q 0=1)
    (hp : ∀ t, RegularAt p t) (hq : ∀ t, RegularAt q t)
    (bp : Bounded p (n+1)) (bq : Bounded q n)
    (sign : ∀ t k, 0 < k → k ≤ n+1 → 0 < (-1:ℝ)^(k*(k-1)/2) * delta k p (delay q) t) :
    GlobalPositiveChain n p q := by
  induction n generalizing p q with
  | zero =>
    apply GlobalPositiveChain.terminal
    funext j
    cases j with
    | zero => exact hq0
    | succ j => exact bq _ (by omega)
  | succ n ih =>
    let u := raw p q
    let s := normalize u
    let r (x : ℝ) := -(u 0 x)
    let a := quotient p q
    have hu (t : ℝ) : RegularAt u t := regular_raw (hp t) (hq t)
    have hr (t : ℝ) : 0<r t := by
      have h := sign t 2 (by decide) (by omega)
      rw [delta_two p q hp0 hq0] at h
      norm_num at h
      exact neg_pos.mpr h
    have hz (t : ℝ) : u 0 t ≠ 0 := ne_of_lt (neg_pos.mp (hr t))
    have hs (t : ℝ) : RegularAt s t := regular_normalize (hu t) (hz t)
    have hs0 : s 0=1 := rfl
    have bs : Bounded s n := bounded_normalized_raw bp bq
    refine GlobalPositiveChain.step hs0 hs bs (fun t => regular_quotient (hp t) (hq t))
      (fun t => (hu t 0).neg) hr ?_ ?_
    · have hn (j : ℕ) (x : ℝ) : u j x = -(scale r s j x) := by
        simpa [r,s,scale] using (scale_normalize (hu x) (hz x) j).self_of_nhds
      have hd := division p q hp0 hq0
      funext j x
      match j with
      | 0 => simpa [delay] using congrFun (congrFun hd 0) x
      | 1 => simpa [delay,a] using congrFun (congrFun hd 1) x
      | j+2 =>
        have h := congrFun (congrFun hd (j+2)) x
        change p (j+2) x = prolong q (j+2) x + scale a q (j+1) x + u j x at h
        change _ = prolong q (j+2) x + scale a q (j+1) x - scale r s j x
        rw [hn] at h; exact h
    · apply ih q s hq0 hs0 hq hs bq bs
      intro t k hk hkn
      have h := sign t (k+1) (by omega) (by omega)
      have signNext : (-1:ℝ)^((k+1)*((k+1)-1)/2)=(-1:ℝ)^k*(-1:ℝ)^(k*(k-1)/2) := by
        rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ' k 1,Nat.choose_one_right,pow_add]
      rw [signNext,delta_recursion k p q t hp0 hq0 (hp t) (hq t) (hz t)] at h
      have e : (-1:ℝ)^k * (-1)^(k*(k-1)/2) * (u 0 t^k * delta k q (delay s) t) =
          r t ^ k * ((-1)^(k*(k-1)/2) * delta k q (delay s) t) := by
        rw [show r t = (-1)*u 0 t by simp [r],mul_pow]; ring
      rw [e] at h
      exact pos_of_mul_pos_right h (pow_pos (hr t) k).le

theorem GlobalPositiveChain.atPoint {n : ℕ} {p q : Row} (h : GlobalPositiveChain n p q)
    (t : ℝ) : PositiveChain t n p q := by
  induction h with
  | terminal he => exact PositiveChain.terminal he
  | step hs0 hs hb ha hr hpos he _ ih =>
    exact PositiveChain.step hs0 (hs t) hb (ha t) (hr t) (hpos t)
      (fun j => (congrFun he j) ▸ Filter.EventuallyEq.rfl) ih

end MixedLoewner.AngularSubresultant
