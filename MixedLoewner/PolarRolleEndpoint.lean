import MixedLoewner.PolynomialReciprocalRoots

/-! # The endpoint-enhanced polar Rolle inequality

The reciprocal coordinate sends `(X-c)P'-mP` to `-X T'`, where
`T=reflect m (taylor c P)`.  Projective root conservation and ordinary
multiplicity Rolle give precisely the endpoint correction in Lemma 6.2.
-/
noncomputable section
open Polynomial
namespace MixedLoewner.KernelMoment

/-- Coefficients of the Euler differential X d/dX. -/
theorem coeff_X_derivative (P : ℝ[X]) (k : ℕ) :
    (X*P.derivative).coeff k = (k:ℝ)*P.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

theorem polar_coefficient (P : ℝ[X]) (c : ℝ) (m k : ℕ) :
    ((X-C c)*P.derivative-C (m:ℝ)*P).coeff k =
      ((k:ℝ)-m)*P.coeff k-c*(k+1)*P.coeff (k+1) := by
  rw [sub_mul,coeff_sub,coeff_sub,coeff_X_derivative,coeff_C_mul,coeff_C_mul,coeff_derivative]
  ring

/-- The reciprocal-polynomial derivative identity, including padded degrees. -/
theorem reflect_euler (P : ℝ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    reflect m (X*P.derivative-C (m:ℝ)*P) = -X*(reflect m P).derivative := by
  apply Polynomial.ext
  intro k
  have euler (j : ℕ) : (X*P.derivative-C (m:ℝ)*P).coeff j = ((j:ℝ)-m)*P.coeff j := by
    rw [coeff_sub,coeff_X_derivative,coeff_C_mul]
    ring
  rw [coeff_reflect,euler,neg_mul,coeff_neg,coeff_X_derivative,coeff_reflect]
  by_cases hk : k≤m
  · rw [revAt_le hk]
    rw [Nat.cast_sub hk]
    ring
  · rw [revAt_eq_self_of_lt (by omega)]
    rw [coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by omega))]
    simp

/-- Translation commutes with differentiation. -/
theorem derivative_taylor (P : ℝ[X]) (c : ℝ) :
    (taylor c P).derivative = taylor c P.derivative := by
  simp [taylor_apply,derivative_comp]

/-- The exact coordinate transformation for the polar differential. -/
theorem translated_reflect_polar (P : ℝ[X]) (c : ℝ) (m : ℕ) (hm : P.natDegree ≤ m) :
    reflect m (taylor c ((X-C c)*P.derivative-C (m:ℝ)*P)) =
      -X*(reflect m (taylor c P)).derivative := by
  have ht : taylor c ((X-C c)*P.derivative-C (m:ℝ)*P) =
      X*(taylor c P).derivative-C (m:ℝ)*(taylor c P) := by
    rw [map_sub,taylor_mul,taylor_mul,map_sub,taylor_X,taylor_C,taylor_C,←derivative_taylor]
    ring
  rw [ht]
  exact reflect_euler _ m (by simpa only [natDegree_taylor] using hm)

/-- The polar differential has degree no larger than the degree bound. -/
theorem polar_natDegree_le (P : ℝ[X]) (c : ℝ) (m : ℕ) (hm : P.natDegree ≤ m) :
    ((X-C c)*P.derivative-C (m:ℝ)*P).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [polar_coefficient,coeff_eq_zero_of_natDegree_lt (hm.trans_lt hk),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1)]
  simp

/-- When the leading degree is below m, it survives the polar differential. -/
theorem polar_natDegree_ge_of_lt (P : ℝ[X]) (hp : P ≠ 0) (c : ℝ) (m : ℕ)
    (hm : P.natDegree < m) :
    P.natDegree ≤ ((X-C c)*P.derivative-C (m:ℝ)*P).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [polar_coefficient,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree+1)]
  simp only [mul_zero,sub_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hm.ne)) (by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hp)

/-- The finite-endpoint noncancellation condition loses at most one degree. -/
theorem polar_degree_loss_at_most_one (P : ℝ[X]) (hp : P ≠ 0) (c : ℝ)
    (m : ℕ) (hmpos : 1≤m) (hm : P.natDegree ≤ m)
    (hend : P.coeff m = 0 ∨ (m:ℝ)*c*P.coeff m + P.coeff (m-1) ≠ 0) :
    P.natDegree ≤ ((X-C c)*P.derivative-C (m:ℝ)*P).natDegree + 1 := by
  by_cases hlt : P.natDegree < m
  · exact (polar_natDegree_ge_of_lt P hp c m hlt).trans (Nat.le_succ _)
  have hdeg : P.natDegree=m := by omega
  have coefftop : P.coeff m ≠ 0 := hdeg ▸ (by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hp)
  have hnext := hend.resolve_left coefftop
  have coeffnext : ((X-C c)*P.derivative-C (m:ℝ)*P).coeff (m-1) ≠ 0 := by
    rw [polar_coefficient,show m-1+1=m by omega,Nat.cast_sub hmpos]
    push_cast
    have he : ((m:ℝ)-1-m)*P.coeff (m-1)-c*((m:ℝ)-1+1)*P.coeff m =
        -((m:ℝ)*c*P.coeff m+P.coeff (m-1)) := by ring
    rw [he]
    exact neg_ne_zero.mpr hnext
  have h := le_natDegree_of_ne_zero coeffnext
  omega

/-- Lemma 6.2(e),(f): the endpoint-enhanced polar Rolle bound, with every
real zero counted with multiplicity. -/
theorem polar_rolle_endpoint (P : ℝ[X]) (hp : P ≠ 0) (c : ℝ)
    (m : ℕ) (hmpos : 1≤m) (hm : P.natDegree ≤ m)
    (horder : P.rootMultiplicity c < m)
    (hend : P.coeff m = 0 ∨ (m:ℝ)*c*P.coeff m + P.coeff (m-1) ≠ 0) :
    P.roots.card ≤ ((X-C c)*P.derivative-C (m:ℝ)*P).roots.card + 1 := by
  let G := (X-C c)*P.derivative-C (m:ℝ)*P
  let T := reflect m (taylor c P)
  have hn : G ≠ 0 := (polar_rootMultiplicity_of_lt P hp c m horder).1
  have hmult : G.rootMultiplicity c = P.rootMultiplicity c :=
    (polar_rootMultiplicity_of_lt P hp c m horder).2
  have hdeg : G.natDegree ≤ m := polar_natDegree_le P c m hm
  have hg := translated_reflect_card_roots G hn c m hdeg
  have hp' := translated_reflect_card_roots P hp c m hm
  have he : reflect m (taylor c G) = -X*T.derivative := translated_reflect_polar P c m hm
  have td : T.derivative ≠ 0 := by
    intro h
    have gt : reflect m (taylor c G) = 0 := by rw [he,h,mul_zero]
    have tg := reflect_eq_zero_iff.mp gt
    exact hn (taylor_injective c (tg.trans (map_zero _).symm))
  have hr : (reflect m (taylor c G)).roots.card = T.derivative.roots.card+1 := by
    rw [he,roots_mul (mul_ne_zero (neg_ne_zero.mpr X_ne_zero) td),roots_neg,roots_X,
      Multiset.card_add,Multiset.card_singleton]
    omega
  rw [hr,hmult] at hg
  have rolle := card_roots_le_derivative_card_roots_add_one T
  have loss := polar_degree_loss_at_most_one P hp c m hmpos hm hend
  change P.natDegree ≤ G.natDegree+1 at loss
  change T.roots.card + P.rootMultiplicity c = _ at hp'
  change P.roots.card ≤ G.roots.card+1
  omega

end MixedLoewner.KernelMoment
