import MixedLoewner.HigherOrderSignedTest
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Ordinary polynomial tests for orientation and regularity -/
noncomputable section
open Complex MvPolynomial Set Filter Metric
open scoped ComplexConjugate Topology
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- Evaluate an independent-variable polynomial on the physical plane. -/
def sliceField (P : Ring₂) (z : ℂ) : ℂ := aeval (realSlice z) P

def wirtingerLinearMap (A B : ℂ) : ℂ→L[ℝ]ℂ :=
  A • ContinuousLinearMap.id ℝ ℂ+B • (conjCLE : ℂ→L[ℝ]ℂ)

private theorem jet_apply (A B v : ℂ) : wirtingerLinearMap A B v=A*v+B*conj v := rfl

private theorem sliceJet_X (i : Fin 2) (a : ℂ) :
    HasFDerivAt (sliceField (X i))
      (wirtingerLinearMap (sliceField (pderiv 0 (X i)) a) (sliceField (pderiv 1 (X i)) a)) a := by
  fin_cases i
  · convert hasFDerivAt_id (𝕜:=ℝ) a using 1
    · funext z; simp [sliceField,realSlice]
    · ext1 v; simp [jet_apply,sliceField]
  · convert (conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt (x:=a) using 1
    · funext z; simp [sliceField,realSlice]
    · ext1 v; simp [jet_apply,sliceField]

/-- The real differential on the physical plane has exactly the two formal
partial derivatives as its complex-linear and conjugate-linear coefficients. -/
theorem sliceField_hasFDerivAt (P : Ring₂) (a : ℂ) :
    HasFDerivAt (sliceField P)
      (wirtingerLinearMap (sliceField (pderiv 0 P) a) (sliceField (pderiv 1 P) a)) a := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    convert hasFDerivAt_const (𝕜:=ℝ) (F:=ℂ) c a using 1
    · funext z; simp [sliceField]
    · ext1 v; simp [jet_apply,sliceField]
  | add P Q hp hq =>
    convert hp.add hq using 1
    · funext z
      simp [sliceField]
    · ext1 v
      simp only [map_add,sliceField,jet_apply,ContinuousLinearMap.add_apply]
      ring
  | mul_X P i hp =>
    convert hp.mul (sliceJet_X i a) using 1
    · funext z
      simp [sliceField]
    · ext1 v
      simp only [Derivation.leibniz,smul_eq_mul,sliceField,map_add,map_mul,jet_apply,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
      ring

/-- Formal algebraic partial derivatives agree with the two Wirtinger
derivatives of the physical polynomial map. -/
theorem sliceField_wirtinger (P : Ring₂) (a : ℂ) :
    dz (sliceField P) a=sliceField (pderiv 0 P) a ∧
      dbar (sliceField P) a=sliceField (pderiv 1 P) a := by
  simp only [dz,dbar,(sliceField_hasFDerivAt P a).fderiv,jet_apply,map_one,
    mul_one,conj_I,mul_neg]
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A regular target is characterized by two unequal moduli of ordinary
polynomial values at each real preimage. -/
def algebraicRegularValue (P : Ring₂) (v : ℂ) : Prop :=
  ∀ a : ℂ, sliceField P a=v →
    ‖sliceField (pderiv 0 P) a‖≠‖sliceField (pderiv 1 P) a‖

theorem sliceField_regular_iff (P : Ring₂) (v : ℂ) :
    IsRegularValue (sliceField P) v ↔ algebraicRegularValue P v := by
  have det (a : ℂ) : (fderiv ℝ (sliceField P) a).det≠0 ↔
      ‖sliceField (pderiv 0 P) a‖≠‖sliceField (pderiv 1 P) a‖ := by
    rw [fderiv_det_eq_wirtinger_norms,(sliceField_wirtinger P a).1,(sliceField_wirtinger P a).2]
    constructor
    · exact fun h e=>h (by rw [e,sub_self])
    · intro h e
      apply h
      simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp (sub_eq_zero.mp e)
  exact ⟨fun h a ha=>(det a).mp (h a ha), fun h a ha=>(det a).mpr (h a ha)⟩

def algebraicOrientationCount (P : Ring₂) (S : Finset ℂ) : ℤ :=
  ((S.filter (fun a=>‖sliceField (pderiv 1 P) a‖<‖sliceField (pderiv 0 P) a‖)).card:ℤ) -
  ((S.filter (fun a=>‖sliceField (pderiv 0 P) a‖<‖sliceField (pderiv 1 P) a‖)).card:ℤ)

theorem sliceField_orientation (P : Ring₂) (S : Finset ℂ) :
    wirtingerRegularCount (sliceField P) S=algebraicOrientationCount P S := by
  simp only [wirtingerRegularCount,algebraicOrientationCount,(sliceField_wirtinger P _).1,
    (sliceField_wirtinger P _).2]

/-- This polynomial is given by the explicit Cartesian coefficient
recursion of the mixed operator and its leading harmonic monomial. -/
def normalizedFieldPolynomial (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ) : Ring₂ :=
  let bs := (0:ℂ)::tail
  C (leadingScale n bs.length)*fieldEquation ts bs n

theorem slice_normalizedFieldPolynomial (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ) :
    sliceField (normalizedFieldPolynomial ts tail n)=
      mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n)) := by
  funext a
  simpa [sliceField,normalizedFieldPolynomial] using (tailEquations_eval ts (0::tail) n a).1

/-- Membership in the finite physical disk fiber can be tested using the
polynomial equation alone. -/
theorem mem_diskFiber_iff_equation (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v a : ℂ) :
    a∈normalizedDiskFiber ts tail n degree r v ↔
      ‖a‖≤r ∧ sliceField (normalizedFieldPolynomial ts tail n) a=v := by
  rw [mem_normalizedDiskFiber,slice_normalizedFieldPolynomial]
  simp

/-- The terminal test uses only the polynomial equation and its two formal
partial derivatives. Both orientation counts are ordinary cardinalities. -/
def HigherAlgebraicOrientationBound : Prop :=
  ∀ (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ), 2≤tail.length → (∀ b∈tail, ‖b‖<1) →
    ∀ n : ℕ, ceiling (lift ts)<n → ∀ degree : ceiling (mixedTerms (0::tail) (lift ts))<n,
    let P := normalizedFieldPolynomial ts tail n
    sliceField P 0=0 → ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0<ε → ∃ v : ℂ,
      ‖v‖<ε ∧ v≠0 ∧ algebraicRegularValue P v ∧
        -(((0:ℂ)::tail).length:ℤ) ≤ algebraicOrientationCount P (normalizedDiskFiber ts tail n degree r v)

theorem mixedIndexBound_iff_higherAlgebraicOrientationBound :
    MixedIndexBound ↔ HigherAlgebraicOrientationBound := by
  rw [mixedIndexBound_iff_higherNormalizedFiberBound]
  unfold HigherNormalizedFiberBound HigherAlgebraicOrientationBound
  simp only [←sliceField_regular_iff,←sliceField_orientation,slice_normalizedFieldPolynomial]

end MixedLoewner.HarmonicTail
