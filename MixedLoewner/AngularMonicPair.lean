import MixedLoewner.AngularRowChange

/-! The monic real and imaginary operators obtained by division by the
original principal symbol. Their determinant normalization has a fixed sign. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

def principalNorm (Y X : ℝ → ℝ) (t : ℝ) := Y t ^ 2 + X t ^ 2

def wronskian (Y X : ℝ → ℝ) (t : ℝ) := Y t * deriv X t - X t * deriv Y t

/-- Real part after dividing by the complex principal symbol. -/
def monicP (Y X : ℝ → ℝ) (p q : Row) : Row :=
  scale (fun t => Y t / principalNorm Y X t) p + scale (fun t => X t / principalNorm Y X t) q

/-- Padded complementary row, with its own positive leading weight removed. -/
def monicQ (n : ℕ) (Y X : ℝ → ℝ) (p q : Row) : Row :=
  scale (fun t => X t / (n * wronskian Y X t)) p + scale (fun t => -Y t / (n * wronskian Y X t)) q

/-- Exact normalization matrix determinant. -/
theorem delta_monic_pair (k n : ℕ) (Y X : ℝ → ℝ) (p q : Row) (t : ℝ)
    (hY : AnalyticAt ℝ Y t) (hX : AnalyticAt ℝ X t) (hp : RegularAt p t) (hq : RegularAt q t)
    (hn : 0 < n) (hW : 0 < wronskian Y X t) :
    delta k (monicP Y X p q) (monicQ n Y X p q) t =
      (-1 / (n*wronskian Y X t))^k * delta k p q t := by
  have hw : AnalyticAt ℝ (wronskian Y X) t := (hY.fun_mul hX.deriv).fun_sub (hX.fun_mul hY.deriv)
  have hv : AnalyticAt ℝ (principalNorm Y X) t := (hY.pow 2).fun_add (hX.pow 2)
  have hnorm : principalNorm Y X t ≠ 0 := by
    dsimp [principalNorm]; intro h
    have h0 : Y t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    have h1 : X t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    simp [wronskian,h0,h1] at hW
  have hden : (n:ℝ)*wronskian Y X t ≠ 0 := mul_ne_zero (by positivity) hW.ne'
  unfold monicP monicQ
  rw [delta_change k (fun t => Y t / principalNorm Y X t) (fun t => X t / principalNorm Y X t)
    (fun t => X t / (n * wronskian Y X t)) (fun t => -Y t / (n * wronskian Y X t)) p q t
    (hY.div hv hnorm) (hX.div hv hnorm)
    (hX.div (analyticAt_const.mul hw) hden) (hY.neg.div (analyticAt_const.mul hw) hden) hp hq]
  congr 2
  field_simp [hnorm,hden]
  unfold principalNorm
  ring

/-- The first row is monic; the second has dropped exactly one order and is
monic at that order. Only the leading two coefficients of each raw row enter. -/
theorem monic_pair_leading (n : ℕ) (Y X : ℝ → ℝ) (p q : Row) (t : ℝ)
    (hn : 0 < n) (hW : 0 < wronskian Y X t) (hy0 : p 0 t=Y t) (hx0 : q 0 t=X t)
    (hy1 : p 1 t=-(n:ℝ)*deriv Y t) (hx1 : q 1 t=-(n:ℝ)*deriv X t) :
    monicP Y X p q 0 t = 1 ∧ monicQ n Y X p q 0 t = 0 ∧ monicQ n Y X p q 1 t = 1 := by
  have hnorm : principalNorm Y X t ≠ 0 := by
    dsimp [principalNorm]; intro h
    have h0 : Y t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    have h1 : X t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    simp [wronskian,h0,h1] at hW
  have hden : (n:ℝ)*wronskian Y X t ≠ 0 := mul_ne_zero (by positivity) hW.ne'
  simp only [monicP,monicQ,scale,Pi.add_apply,hy0,hx0,hy1,hx1]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hnorm,hden]
  all_goals try dsimp only [principalNorm,wronskian]
  all_goals ring

/-- Directly transport the alternating sign of all real-pair minors to the
monic pair. The comparison works also when the top real row vanishes. -/
theorem monic_pair_sign (k n : ℕ) (Y X : ℝ → ℝ) (p q : Row) (t : ℝ)
    (hY : AnalyticAt ℝ Y t) (hX : AnalyticAt ℝ X t) (hp : RegularAt p t) (hq : RegularAt q t)
    (hn : 0 < n) (hW : 0 < wronskian Y X t)
    (hs : 0 < (-1:ℝ)^k * (-1:ℝ)^(k*(k-1)/2) * delta k p q t) :
    0 < (-1:ℝ)^(k*(k-1)/2) * delta k (monicP Y X p q) (monicQ n Y X p q) t := by
  rw [delta_monic_pair k n Y X p q t hY hX hp hq hn hW,div_pow]
  convert div_pos hs (pow_pos (mul_pos (show 0 < (n:ℝ) by positivity) hW) k) using 1; ring

end MixedLoewner.AngularSubresultant
