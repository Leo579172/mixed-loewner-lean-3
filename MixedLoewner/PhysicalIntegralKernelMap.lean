import MixedLoewner.KernelStableRepresentation
import MixedLoewner.HomogeneousKernelDimension

/-! # The actual linear injection into the homogeneous kernel, Proposition 13.4 -/
noncomputable section
open Polynomial Complex
namespace MixedLoewner.KernelMoment
open SlopeOperator

theorem density_degree_bound (bs : List ℂ) (m : ℕ) (hm : m+1 < bs.length)
    (q : Polynomial.degreeLT ℝ (bs.length-(m+1))) :
    q.val.natDegree+m+2 ≤ bs.length := by
  by_cases hq : q.val = 0
  · simp only [hq,natDegree_zero]
    omega
  · have h := (Polynomial.natDegree_lt_iff_degree_lt hq).mpr
      (Polynomial.mem_degreeLT.mp q.property)
    omega

theorem physical_density_moments (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1)
    (m : ℕ) (hm : m+1 < bs.length)
    (q : Polynomial.degreeLT ℝ (bs.length-(m+1))) :
    MomentsIntegrable (stableWeight (slopeSymbol bs)) q.val (m+bs.length) := by
  have hq := density_degree_bound bs m hm q
  apply KernelRational.stable_weight_moments
  · intro t
    exact slopeSymbol_ne_upper bs hb (t:ℂ) (by simp)
  · rw [physical_symbol_natDegree bs hb]
    omega

/-- The image polynomial has the prescribed homogeneous degree bound. -/
def physicalIntegralPolynomial (bs : List ℂ) (m : ℕ)
    (q : Polynomial.degreeLT ℝ (bs.length-(m+1))) :
    Polynomial.degreeLT ℝ (m+bs.length+1) :=
  ⟨transform (stableWeight (slopeSymbol bs)) q.val (m+bs.length), by
    apply Polynomial.mem_degreeLT.mpr
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le (transform_natDegree_le
        (stableWeight (slopeSymbol bs)) q.val (m+bs.length)))⟩

theorem physicalIntegralPolynomial_mem_kernel (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1)
    (m : ℕ) (hm : m+1 < bs.length)
    (q : Polynomial.degreeLT ℝ (bs.length-(m+1))) :
    homogeneousCoefficientMap bs m (physicalIntegralPolynomial bs m q) = 0 := by
  rw [homogeneousCoefficientMap_eq_zero_iff]
  exact physical_transform_in_kernel bs hb m q.val (density_degree_bound bs m hm q)

/-- The genuine integral representation as a linear map into the genuine
finite-dimensional homogeneous kernel. -/
def physicalIntegralKernelMap (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1)
    (m : ℕ) (hm : m+1 < bs.length) :
    Polynomial.degreeLT ℝ (bs.length-(m+1)) →ₗ[ℝ]
      LinearMap.ker (homogeneousCoefficientMap bs m) where
  toFun q := ⟨physicalIntegralPolynomial bs m q,
    physicalIntegralPolynomial_mem_kernel bs hb m hm q⟩
  map_add' := by
    intro q r
    apply Subtype.ext
    apply Subtype.ext
    exact transform_add _ q.val r.val _
      (physical_density_moments bs hb m hm q) (physical_density_moments bs hb m hm r)
  map_smul' := by
    intro a q
    apply Subtype.ext
    apply Subtype.ext
    exact transform_smul _ q.val a _

/-- Injectivity is proved by the positive square integral, exactly as in
Proposition 13.4; it is not an extra hypothesis on this map. -/
theorem physicalIntegralKernelMap_injective (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1)
    (m : ℕ) (hm : m+1 < bs.length) :
    Function.Injective (physicalIntegralKernelMap bs hb m hm) := by
  intro q r he
  apply Subtype.ext
  have hreal (t : ℝ) : (slopeSymbol bs).eval (t:ℂ) ≠ 0 :=
    slopeSymbol_ne_upper bs hb (t:ℂ) (by simp)
  have hq := density_degree_bound bs m hm q
  have hr := density_degree_bound bs m hm r
  apply transform_injective (stableWeight (slopeSymbol bs))
    (stableWeight_continuous _ hreal) (stableWeight_pos _ hreal) q.val r.val
    (n:=m+bs.length) (by omega) (by omega)
    (physical_density_moments bs hb m hm q) (physical_density_moments bs hb m hm r)
  exact congrArg (fun x => x.val.val) he

end MixedLoewner.KernelMoment
