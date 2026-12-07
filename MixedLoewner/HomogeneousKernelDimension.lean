import MixedLoewner.TerminalKernelJets
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Complex.FiniteDimensional

/-! # The polynomial dimension estimate for the homogeneous kernel

The polar differential lowers the degree bound by one, including the
cancellation of its nominal highest coefficient.  Iteration gives the
actual low-dimensional target of the mixed homogeneous operator.
-/
noncomputable section
open Polynomial Complex Finset
open scoped BigOperators
namespace MixedLoewner.SlopeOperator

/-- A degree-m polar differential has output degree at most m-1. -/
theorem affine_polar_degree (m : ℕ) (a b : ℂ) {F : ℂ[X]}
    (hF : F.natDegree ≤ m+1) :
    (affine a b * F.derivative + C (a*(m+1))*F).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have he : (affine a b * F.derivative + C (a*(m+1))*F).coeff k =
      b * (k+1) * F.coeff (k+1) + a * ((m+1:ℂ)-k) * F.coeff k := by
    simp only [affine, sub_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_mul, coeff_derivative]
    have hsub : k-1+1=k := by omega
    have hx : (X * F.derivative).coeff k = F.coeff k * (k:ℂ) := by
      conv_lhs => rw [←hsub, coeff_X_mul, coeff_derivative, hsub]
      have hc : ((k-1 : ℕ) : ℂ)+1 = (k:ℂ) := by exact_mod_cast hsub
      linear_combination F.coeff k * hc
    rw [hx]
    push_cast
    ring
  rw [he, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k+1)]
  by_cases hkm : k=m+1
  · subst k
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k)]
    simp

/-- Iterated mixed differentiation maps degree-(m+d) forms to degree-m forms. -/
theorem LA_slopeSymbol_degree (bs : List ℂ) (m : ℕ) {F : ℂ[X]}
    (hF : F.natDegree ≤ m+bs.length) :
    (LA bs.length (m+1) (slopeSymbol bs) F).natDegree ≤ m := by
  induction bs generalizing m with
  | nil => simpa [LA,slopeSymbol] using hF
  | cons b bs ih =>
    rw [List.length_cons, slopeSymbol, LA_affine,
      ←derivative_LA _ _ _ _ (slopeSymbol_degree bs)]
    simpa only [Nat.cast_add, Nat.cast_one] using affine_polar_degree m (ax b) (ay b)
      (ih (m+1) (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 bs.length] using hF))

/-- Linearity of the actual slope operator in the input. -/
theorem LA_add (d n : ℕ) (A F G : ℂ[X]) :
    LA d n A (F+G) = LA d n A F + LA d n A G := by
  have hadd (j : ℕ) : (derivative^[j]) (F+G) = (derivative^[j]) F + (derivative^[j]) G := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
  simp [LA, hadd, mul_add, Finset.sum_add_distrib]

theorem LA_smul (d n : ℕ) (A F : ℂ[X]) (c : ℝ) :
    LA d n A (c • F) = c • LA d n A F := by
  have hsmul (j : ℕ) : (derivative^[j]) (c • F) = c • (derivative^[j]) F := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, derivative_smul]
  simp [LA, hsmul, mul_smul_comm, Finset.smul_sum]

/-- Real coefficient extension is an R-linear map. -/
def complexifyPolynomial : ℝ[X] →ₗ[ℝ] ℂ[X] where
  toFun F := F.map ofRealHom
  map_add' := fun _ _ => Polynomial.map_add _
  map_smul' := by
    intro c F
    ext k
    simp [coeff_map, coeff_smul, Complex.real_smul]

/-- The actual homogeneous mixed operator, recorded by its m+1 complex coefficients. -/
def homogeneousCoefficientMap (bs : List ℂ) (m : ℕ) :
    Polynomial.degreeLT ℝ (m+bs.length+1) →ₗ[ℝ] (Fin (m+1) → ℂ) where
  toFun F j := (LA bs.length (m+1) (slopeSymbol bs) (complexifyPolynomial F.val)).coeff j
  map_add' := by
    intro F G
    funext j
    simp only [Submodule.coe_add, map_add, LA_add, coeff_add, Pi.add_apply]
  map_smul' := by
    intro c F
    funext j
    simp only [SetLike.val_smul, map_smul, LA_smul, coeff_smul, Pi.smul_apply, RingHom.id_apply]

/-- The real homogeneous kernel has the dimension stated in Lemma 13.1. -/
theorem homogeneous_kernel_finrank_lower (bs : List ℂ) (m : ℕ) :
    bs.length - (m+1) ≤ Module.finrank ℝ (LinearMap.ker (homogeneousCoefficientMap bs m)) := by
  let L := homogeneousCoefficientMap bs m
  letI : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (m+bs.length+1)) :=
    FiniteDimensional.of_injective (Polynomial.degreeLTEquiv ℝ _).toLinearMap
      (Polynomial.degreeLTEquiv ℝ _).injective
  have hin : Module.finrank ℝ (Polynomial.degreeLT ℝ (m+bs.length+1)) = m+bs.length+1 := by
    rw [(Polynomial.degreeLTEquiv ℝ _).finrank_eq]
    simp
  have hout : Module.finrank ℝ (Fin (m+1) → ℂ) = 2*(m+1) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  have h := L.finrank_range_add_finrank_ker
  have hr := (LinearMap.range L).finrank_le
  rw [hin] at h
  rw [hout] at hr
  dsimp [L] at h hr
  omega

/-- Vanishing recorded coefficients is vanishing of the whole output,
because the target degree bound was proved for the genuine operator. -/
theorem homogeneousCoefficientMap_eq_zero_iff (bs : List ℂ) (m : ℕ)
    (F : Polynomial.degreeLT ℝ (m+bs.length+1)) :
    homogeneousCoefficientMap bs m F = 0 ↔
      LA bs.length (m+1) (slopeSymbol bs) (F.val.map ofRealHom) = 0 := by
  constructor
  · intro h
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases hj : j < m+1
    · exact congrFun h ⟨j,hj⟩
    · apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt (LA_slopeSymbol_degree bs m ?_) (by omega)
      apply natDegree_map_le.trans
      apply natDegree_le_of_degree_le
      have hdeg := Polynomial.mem_degreeLT.mp F.property
      exact (Order.lt_succ_iff).mp hdeg
  · intro h
    funext j
    change (LA _ _ _ (F.val.map ofRealHom)).coeff j = 0
    rw [h, coeff_zero]

end MixedLoewner.SlopeOperator
