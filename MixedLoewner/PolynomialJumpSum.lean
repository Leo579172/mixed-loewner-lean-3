import MixedLoewner.PhysicalCrossings
import MixedLoewner.OrderedPolynomialSites

/-! # Telescoping the signed jumps of a product of real polynomials -/
noncomputable section
open Set Filter Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.PolynomialSites
open Crossings
/-- Half the change of the sign of the product from left to right. -/
def faceJump (P Q : ℝ[X]) (a : ℝ) := Ray.jump (leftPositive P Q a) (rightPositive P Q a)

private theorem eventually_pos_of_sign {α : Type*} {L : Filter α} [NeBot L] {f : α → ℝ}
    {b : Bool} (h : ∀ᶠ t in L, posSign (f t) = b) : (∀ᶠ t in L, 0<f t) ↔ b=true := by
  constructor
  · intro hz
    obtain ⟨t,ht,ht'⟩ := (h.and hz).exists
    simpa [posSign,ht'] using ht.symm
  · rintro rfl
    simpa only [posSign,decide_eq_true_eq] using h

theorem crossing_faceJump {P Q : ℝ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) (a : ℝ) :
    crossingCharge (fun v => (⟨P.eval v * Q.eval v,1⟩:ℂ)) a = faceJump P Q a := by
  classical
  unfold crossingCharge
  change (if (0:ℝ)<1 then (1:ℤ) else -1) * ((if ∀ᶠ t in 𝓝[>] a, 0 < P.eval t*Q.eval t then 1 else 0) -
    (if ∀ᶠ t in 𝓝[<] a, 0 < P.eval t*Q.eval t then 1 else 0)) = _
  rw [eventually_pos_of_sign (rightPositive_near hp hq a),eventually_pos_of_sign (leftPositive_near hp hq a)]
  cases hr : rightPositive P Q a <;> cases hl : leftPositive P Q a <;> simp [faceJump,Ray.jump,Ray.positive,hr,hl]

theorem faceJump_eq_productJump {P Q : ℝ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) (a : ℝ) :
    faceJump P Q a = Drift.productJump (P.rootMultiplicity a) (Q.rootMultiplicity a)
      (posSign (unitValue P a)) (posSign (unitValue Q a)) := by
  have hP := unitValue_ne hp a
  have hQ := unitValue_ne hq a
  rcases lt_or_gt_of_ne hP with hP|hP <;> rcases lt_or_gt_of_ne hQ with hQ|hQ <;>
    by_cases hn : (P.rootMultiplicity a + Q.rootMultiplicity a)%2 = 1 <;>
    simp [faceJump,Ray.jump,Ray.positive,leftPositive,rightPositive,posSign,Drift.productJump,hn,
      hP,hQ,not_lt_of_gt,mul_pos_iff,mul_neg_iff]

/-- The zero-free exterior signs fix the total signed jump. -/
theorem faceJump_sum {P Q : ℝ[X]} (hp : P≠0) (hq : Q≠0) {lo hi : Bool}
    (hl : ∀ᶠ y : ℝ in atBot, posSign (P.eval y*Q.eval y) = lo)
    (hr : ∀ᶠ y : ℝ in atTop, posSign (P.eval y*Q.eval y) = hi) :
    ∑ a ∈ P.roots.toFinset ∪ Q.roots.toFinset, faceJump P Q a = Ray.jump lo hi := by
  classical
  let S := P.roots.toFinset ∪ Q.roots.toFinset
  have inside (a : ℝ) : a ∈ S ↔ P.eval a * Q.eval a = 0 := by
    simp [S,mem_roots hp,mem_roots hq,IsRoot,mul_eq_zero]
  obtain ⟨l,hsg,hlt,hl0⟩ := (hl.and (((eventually_all_finset S).mpr (fun a _ => eventually_lt_atBot a)).and
    (eventually_lt_atBot (0:ℝ)))).exists
  obtain ⟨r,hsg',hgt,hr0⟩ := (hr.and (((eventually_all_finset S).mpr (fun a _ => eventually_gt_atTop a)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  let f (y : ℝ) : ℂ := ⟨P.eval y*Q.eval y,1⟩
  have hc : Continuous f := (Complex.continuous_ofReal.comp (P.continuous.mul Q.continuous)).add
    (continuous_const (y:=Complex.I)) |>.congr (fun t => by simp [f,Complex.ext_iff])
  have nL : (f l).re ≠ 0 := fun hh => (lt_irrefl l) (hlt l ((inside l).mpr hh))
  have nR : (f r).re ≠ 0 := fun hh => (lt_irrefl r) (hgt r ((inside r).mpr hh))
  have total := constant_companion_charge f S (hl0.le.trans hr0.le) hc.continuousOn nL nR
    (fun a => ⟨fun ha => ⟨⟨hlt _ ha,hgt _ ha⟩,(inside a).mp ha⟩,fun ha => (inside a).mpr ha.2⟩) true
    (fun _ _ => by norm_num [f])
  change (∑ a ∈ S, faceJump P Q a) = _
  calc
    _ = ∑ a ∈ S, crossingCharge f a := sum_congr rfl fun a _ => (crossing_faceJump hp hq a).symm
    _ = _ := by
      rw [total,←hsg,←hsg']
      simp [signedJump,Ray.jump,Ray.positive,posSign,f]

theorem faceJump_primitive {P G : ℝ[X]} {α : ℝ} (ha : 0<α)
    (hder : G.derivative = C α * P) (ha0 : G.eval a = 0) (hg : G≠0) :
    faceJump P G a = 1 := by
  have hm := (rootMultiplicity_pos'.mpr ⟨hg,ha0⟩)
  have hd : G.derivative≠0 := by
    intro h
    have hc := eq_C_of_derivative_eq_zero h
    have eqv := congrArg (Polynomial.eval a) hc
    rw [eval_C,ha0] at eqv
    have h0 : G.coeff 0 = 0 := eqv.symm
    exact hg (hc.trans (by rw [h0,map_zero]))
  have hp : P≠0 := fun h => hd (by simp [hder,h])
  obtain ⟨hl,hr⟩ := primitive_signs hm
  have scale (v : ℝ) : posSign (G.derivative.eval v*G.eval v) = posSign (P.eval v*G.eval v) := by
    simp [hder,posSign,mul_assoc,ha]
  have left := ((leftPositive_near hd hg a).and (leftPositive_near hp hg a)).exists
  have right := ((rightPositive_near hd hg a).and (rightPositive_near hp hg a)).exists
  obtain ⟨l,hl1,hl2⟩ := left
  obtain ⟨r,hr1,hr2⟩ := right
  rw [scale,hl] at hl1
  rw [scale,hr] at hr1
  simp [faceJump,←hl2,←hr2,hl1,hr1,Ray.jump,Ray.positive]

end MixedLoewner.PolynomialSites
