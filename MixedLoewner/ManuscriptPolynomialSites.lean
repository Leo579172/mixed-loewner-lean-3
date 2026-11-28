import MixedLoewner.PolynomialDrift
import MixedLoewner.PolynomialExterior

/-! # Taylor orders and positive primitive steps in the signed induction

At each real argument the Taylor jet appearing in (3) is the order of the
real linear factor and the sign of its local unit. For a pure primitive,
the derivative relation also gives the entire jump sum in (2).
-/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PolynomialSites

private theorem taylor_factor (p : ℝ[X]) (a : ℝ) :
    taylor a p = taylor a (reduced p a) * X ^ p.rootMultiplicity a := by
  have h := congrArg (taylor a) (p.pow_mul_divByMonic_rootMultiplicity_eq a)
  simpa [taylor_apply, reduced, mul_comm] using h.symm

theorem taylor_order {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    (taylor a p).natTrailingDegree = p.rootMultiplicity a := by
  have hc : (taylor a (reduced p a)).coeff 0 ≠ 0 := by
    simpa only [taylor_coeff_zero, unitValue] using unitValue_ne hp a
  have hn : taylor a (reduced p a) ≠ 0 := fun h => hc (by simp [h])
  rw [taylor_factor p a, natTrailingDegree_mul_X_pow hn, natTrailingDegree_eq_zero.mpr (Or.inr hc), zero_add]

theorem taylor_coeff_order (p : ℝ[X]) (a : ℝ) :
    (taylor a p).coeff (p.rootMultiplicity a) = unitValue p a := by
  rw [taylor_factor p a, coeff_mul_X_pow']
  simp [unitValue]

theorem taylor_sign {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    PolynomialDrift.rightPositive (taylor a p) = posSign (unitValue p a) := by
  simp only [PolynomialDrift.rightPositive, taylor_order hp, taylor_coeff_order, posSign]

theorem positive_scale_order_unit {p : ℝ[X]} (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (C c * p).rootMultiplicity a = p.rootMultiplicity a ∧
      unitValue (C c * p) a = c * unitValue p a := by
  have hs : C c * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc.ne') hp
  have ht : taylor a p ≠ 0 := fun h => hp (taylor_injective a (h.trans (map_zero _).symm))
  have hm : (C c * p).rootMultiplicity a = p.rootMultiplicity a := by
    rw [← taylor_order hs, taylor_mul, taylor_C, natTrailingDegree_mul (C_ne_zero.mpr hc.ne') ht,
      natTrailingDegree_C, zero_add, taylor_order hp]
  refine ⟨hm, ?_⟩
  rw [← taylor_coeff_order (C c * p) a, hm, taylor_mul, taylor_C, coeff_C_mul, taylor_coeff_order]

theorem pure_order_sign {A p : ℝ[X]} {c : ℝ} (hA : A ≠ 0) (hc : 0 < c)
    (hder : p.derivative = C c * A) (a : ℝ) (hr : 0 < p.rootMultiplicity a) :
    p.rootMultiplicity a = A.rootMultiplicity a + 1 ∧
    posSign (unitValue p a) = posSign (unitValue A a) := by
  obtain ⟨hord,hu⟩ := derivative_order_and_unit hr
  rw [hder] at hord hu
  obtain ⟨hs,us⟩ := positive_scale_order_unit hA hc a
  rw [us] at hu
  have hpos : 0 < (p.rootMultiplicity a : ℝ) := by exact_mod_cast hr
  have hsign := congrArg posSign hu
  simp only [posSign, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hpos] at hsign
  exact ⟨by omega,hsign.symm⟩


open Drift

/-- Degree and exterior sign of a positive primitive for arbitrary integration constant. -/
theorem pure_degree_sign {A p : ℝ[X]} {c : ℝ} (hA : A ≠ 0) (hc : 0 < c)
    (hder : p.derivative = C c * A) :
    p.natDegree = A.natDegree + 1 ∧ posSign p.leadingCoeff = posSign A.leadingCoeff := by
  have hne : p.derivative ≠ 0 := hder ▸ mul_ne_zero (C_ne_zero.mpr hc.ne') hA
  have hp : 0 < p.natDegree := Nat.pos_of_ne_zero fun h => hne (derivative_of_natDegree_zero h)
  have hpos : 0 < (p.natDegree : ℝ) := by exact_mod_cast hp
  obtain ⟨hdegree,hlc⟩ := derivative_degree_lc hp
  rw [hder, natDegree_C_mul_of_mul_ne_zero (mul_ne_zero hc.ne' (leadingCoeff_ne_zero.mpr hA))] at hdegree
  rw [hder, leadingCoeff_mul, leadingCoeff_C] at hlc
  have hsign := congrArg posSign hlc
  simp only [posSign, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_right hpos] at hsign
  exact ⟨by omega, hsign.symm⟩

/-- The integration constant can introduce any private real zeros, with
their actual multiplicities. The total product jump is still one. -/
theorem pure_jump_sum {A p : ℝ[X]} {c : ℝ} (hA : A ≠ 0) (hc : 0 < c)
    (hder : p.derivative = C c * A) (S : Finset ℝ)
    (cover : A.roots.toFinset ∪ p.roots.toFinset ⊆ S) :
    ∑ a ∈ S, faceJump A p a = 1 := by
  have hp : p ≠ 0 := fun h => mul_ne_zero (C_ne_zero.mpr hc.ne') hA (by simpa [h] using hder.symm)
  obtain ⟨hdeg,hsg⟩ := pure_degree_sign hA hc hder
  rw [faceJump_sum_on hA hp _ cover, hdeg, hsg, primitive_jump_right]

/-- Classification of a real argument in (2) determines its order in the
last polynomial of the primitive chain. -/
def orderAt (site : SiteKind) (m k ord : ℕ) : Prop :=
  match site with
  | .common => ord = m+k
  | .privateZero => 0 < ord
  | .outside => ord = 0

theorem pure_next_order_sign {A p : ℝ[X]} {c : ℝ} (hA : A ≠ 0) (hc : 0 < c)
    (hder : p.derivative = C c * A) (a : ℝ) (kind : SiteKind) (m k : ℕ) (γ : Bool)
    (hord : orderAt kind m k (A.rootMultiplicity a))
    (hsg : kind = .common → posSign (unitValue A a) = γ) :
    orderAt (nextKind kind (p.rootMultiplicity a)) m (k+1) (p.rootMultiplicity a) ∧
      ((nextKind kind (p.rootMultiplicity a)) = .common → posSign (unitValue p a) = γ) := by
  by_cases hz : p.rootMultiplicity a = 0
  · simp [nextKind, hz, orderAt]
  · have hpos := Nat.pos_of_ne_zero hz
    obtain ⟨hadd, hsame⟩ := pure_order_sign hA hc hder a hpos
    cases kind <;> simp_all [orderAt, nextKind]
    omega

/-- Equation (2) propagates across a positive primitive, summing over the
actual set of polynomial sites. The only bound used on a child is the
assigned bound at an exiting common site. -/
theorem pure_weight_sum {A p : ℝ[X]} {c : ℝ} (hA : A ≠ 0) (hc : 0 < c)
    (hder : p.derivative = C c * A) (S : Finset ℝ)
    (cover : A.roots.toFinset ∪ p.roots.toFinset ⊆ S) (kind : ℝ → SiteKind)
    (mass : ℝ → ℕ) (charge : ℝ → ℤ) (k : ℕ) (D : ℤ)
    (hstart : D ≤ (k : ℤ) + ∑ a ∈ S, weight (kind a) (charge a) k)
    (hord : ∀ a ∈ S, orderAt (kind a) (mass a) k (A.rootMultiplicity a))
    (hexit : ∀ a ∈ S, kind a = .common → p.rootMultiplicity a = 0 →
      charge a ≤ signedCap (mass a) k (posSign (unitValue A a)) (posSign (unitValue p a))) :
    D ≤ ((k+1 : ℕ) : ℤ) + ∑ a ∈ S, weight (nextKind (kind a) (p.rootMultiplicity a)) (charge a) (k+1) := by
  have hp : p ≠ 0 := fun h => mul_ne_zero (C_ne_zero.mpr hc.ne') hA (by simpa [h] using hder.symm)
  have hpt (a) (ha : a ∈ S) : weight (kind a) (charge a) k ≤ faceJump A p a +
        weight (nextKind (kind a) (p.rootMultiplicity a)) (charge a) (k+1) := by
    rw [faceJump_eq_productJump hA hp]
    exact pureTransition _ k (mass a) _ _ _ _ _ (hord a ha)
      (pure_order_sign hA hc hder a) (hexit a ha)
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, pure_jump_sum hA hc hder S cover] at hsum
  omega


/-- Every zero of the first primitive is common, including an argument at
which the projected polynomial does not vanish. -/
def firstKind (G : ℝ[X]) (a : ℝ) : SiteKind :=
  if G.rootMultiplicity a = 0 then .outside else .common

theorem first_order_sign {P G : ℝ[X]} {c : ℝ} (hp : P ≠ 0) (hc : 0 < c)
    (hder : G.derivative = C c * P) (a : ℝ) :
    orderAt (firstKind G a) (P.rootMultiplicity a) 1 (G.rootMultiplicity a) ∧
    (firstKind G a = .common → posSign (unitValue G a) = posSign (unitValue P a)) := by
  by_cases hz : G.rootMultiplicity a = 0
  · simp [firstKind, hz, orderAt]
  · simpa [firstKind, hz, orderAt] using pure_order_sign hp hc hder a (Nat.pos_of_ne_zero hz)

/-- F2 is the initial row on any later enlarged finite set of sites. -/
theorem first_weight_sum {G : ℝ[X]} (S : Finset ℝ)
    (cover : G.roots.toFinset ⊆ S) (charge : ℝ → ℤ) (D : ℤ)
    (hF2 : D = 1 + ∑ a ∈ G.roots.toFinset, (charge a - 1)) :
    D = 1 + ∑ a ∈ S, weight (firstKind G a) (charge a) 1 := by
  have ro (a : ℝ) : a ∈ G.roots.toFinset ↔ 0 < G.rootMultiplicity a := by
    simp [← Multiset.count_pos, count_roots]
  have hroots : (∑ a ∈ G.roots.toFinset, (charge a - 1)) =
      ∑ a ∈ G.roots.toFinset, weight (firstKind G a) (charge a) 1 := by
    apply sum_congr rfl
    intro a ha
    simp [firstKind, ((ro a).mp ha).ne', weight]
  have hext := sum_subset cover (f := fun a => weight (firstKind G a) (charge a) 1)
    (fun a _ ha => by
      have h0 : G.rootMultiplicity a = 0 := Nat.eq_zero_of_not_pos fun hp => ha ((ro a).mpr hp)
      simp [firstKind,h0,weight])
  rw [← hext, ← hroots, hF2]

/-- Closing a row with a nonzero constant, either at the assigned rank or
at a smaller cutoff. All jumps and multiplicities refer to actual real sites. -/
theorem constant_stop {A : ℝ[X]} (hA : A ≠ 0) {c : ℝ} (hc : c ≠ 0) (S : Finset ℝ)
    (cover : A.roots.toFinset ⊆ S) (kind : ℝ → SiteKind) (mass : ℝ → ℕ)
    (charge : ℝ → ℤ) (k : ℕ) (D : ℤ)
    (hstart : D ≤ (k : ℤ) + ∑ a ∈ S, weight (kind a) (charge a) k)
    (hord : ∀ a ∈ S, orderAt (kind a) (mass a) k (A.rootMultiplicity a))
    (hchildren : ∀ a ∈ S, kind a = .common →
      charge a ≤ signedCap (mass a) k (posSign (unitValue A a)) (posSign c)) :
    D ≤ (k : ℤ) + productJump A.natDegree 0 (posSign A.leadingCoeff) (posSign c) := by
  have hn : C c ≠ (0:ℝ[X]) := C_ne_zero.mpr hc
  have hm (a : ℝ) : (C c).rootMultiplicity a = 0 := rootMultiplicity_eq_zero (by simpa using hc)
  have hu (a : ℝ) : unitValue (C c) a = c := by simp [unitValue,reduced,hm]
  have hpt (a : ℝ) (ha : a∈S) : weight (kind a) (charge a) k ≤ faceJump A (C c) a := by
    rw [faceJump_eq_productJump hA hn, hm, hu]
    have ho := hord a ha
    cases h : kind a with
    | common =>
      have ch := hchildren a ha h
      simp only [h,orderAt] at ho
      simp only [ho,weight,signedCap,productJump,Nat.add_zero] at ch ⊢
      omega
    | privateZero => exact jump_lower _ _ _ _
    | outside =>
      simp only [h,orderAt] at ho
      simp [weight,ho,productJump]
  have hsum := sum_le_sum hpt
  have cov : A.roots.toFinset ∪ (C c).roots.toFinset ⊆ S := by simpa using cover
  rw [faceJump_sum_on hA hn S cov, natDegree_C, leadingCoeff_C] at hsum
  omega

end MixedLoewner.PolynomialSites
