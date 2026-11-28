import MixedLoewner.HarmonicTailReduction
import MixedLoewner.FiniteLeadingQuotient
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Complex polynomial equations for the index-preserving harmonic tail
The independent variables are Z=x+iy and W=x−iy. The second equation is
the complexification of the conjugate of the physical field. -/
noncomputable section
open Complex MvPolynomial
open scoped ComplexConjugate
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

abbrev Ring₂ := MvPolynomial (Fin 2) ℂ

def cartX : Ring₂ := C (1/2:ℂ)*X 0+C (1/2:ℂ)*X 1
def cartY : Ring₂ := C (1/(2*I):ℂ)*X 0+C (-(1/(2*I)):ℂ)*X 1

def realSlice (z : ℂ) : Fin 2 → ℂ := ![z,conj z]

private theorem linear_degree (c d : ℂ) :
    (C c * X (0:Fin 2)+C d * X 1).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  apply max_le <;> apply (totalDegree_mul _ _).trans <;> simp

private theorem coordinates_eval (z : ℂ) :
    aeval (realSlice z) cartX = (z.re:ℂ) ∧ aeval (realSlice z) cartY = (z.im:ℂ) := by
  have alg (c : ℂ) : algebraMap ℂ ℂ c=c := rfl
  simp only [cartX,cartY,map_add,map_mul,aeval_C,aeval_X,realSlice,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons,alg,Complex.re_eq_add_conj,Complex.im_eq_sub_conj]
  constructor <;> ring

/-- Encode a Cartesian monomial list in the two independent complex
coordinates, applying the chosen map to its coefficients. -/
def encode (c : ℂ→ℂ) : List Term → Ring₂
  | [] => 0
  | t::ts => C (c t.1)*cartX^t.2.1*cartY^t.2.2+encode c ts

theorem encode_degree (c : ℂ→ℂ) (ts : List Term) : (encode c ts).totalDegree≤ceiling ts := by
  induction ts with
  | nil => simp [encode,ceiling]
  | cons t ts ih =>
    apply (totalDegree_add _ _).trans (max_le_max _ ih)
    have xa : cartX.totalDegree≤1 := linear_degree _ _
    have ya : cartY.totalDegree≤1 := linear_degree _ _
    have xp : (cartX^t.2.1).totalDegree≤t.2.1 := by
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left t.2.1 xa
    have yp : (cartY^t.2.2).totalDegree≤t.2.2 := by
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left t.2.2 ya
    apply (totalDegree_mul _ _).trans (Nat.add_le_add _ yp)
    exact (totalDegree_mul _ _).trans (by simpa using xp)

theorem encode_value (ts : List Term) (z : ℂ) :
    aeval (realSlice z) (encode id ts)=value ts z ∧
    aeval (realSlice z) (encode conj ts)=conj (value ts z) := by
  induction ts with
  | nil => simp [encode,value]
  | cons t ts ih =>
    obtain ⟨hx,hy⟩ := coordinates_eval z
    simp [encode,value,term,xpos,ypos,hx,hy,ih.1,ih.2] at *

def leadingScale (n d : ℕ) : ℂ := (derivMult n d:ℂ)/2

private theorem scale_ne (n d : ℕ) : leadingScale n d≠0 :=
  div_ne_zero (by exact_mod_cast (derivMult_pos n d).ne') (by norm_num)

/-- Normalized lower-order terms in the two complex polynomial equations. -/
def tailRemainder (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (c : ℂ→ℂ) : Ring₂ :=
  C (leadingScale n bs.length)⁻¹ * encode c (mixedTerms bs (lift ts))

theorem tailRemainder_degree (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (c : ℂ→ℂ)
    (hn : ceiling (mixedTerms bs (lift ts)) < n) : (tailRemainder ts bs n c).totalDegree < n := by
  apply lt_of_le_of_lt (totalDegree_mul _ _) ?_
  simpa using (encode_degree c (mixedTerms bs (lift ts))).trans_lt hn

def fieldEquation (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) : Ring₂ :=
  X 0 ^ n + C bs.prod * X 1 ^ n + tailRemainder ts bs n id

def conjugateEquation (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) : Ring₂ :=
  C (conj bs.prod) * X 0 ^ n + X 1 ^ n + tailRemainder ts bs n conj

/-- The represented pair evaluates to the genuine mixed field and its
conjugate, with the same nonzero scalar normalization. -/
theorem tailEquations_eval (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (z : ℂ) :
    let f := mixed bs (asComplex (harmonicTailInput ts bs n)) z
    leadingScale n bs.length * aeval (realSlice z) (fieldEquation ts bs n)=f ∧
    leadingScale n bs.length * aeval (realSlice z) (conjugateEquation ts bs n)=conj f := by
  let m := mixed bs (asComplex (polynomialInput ts)) z
  obtain ⟨v,w⟩ := encode_value (mixedTerms bs (lift ts)) z
  rw [mixedTerms_correct,value_lift] at v w
  change _=m at v
  change _=conj m at w
  let A := leadingScale n bs.length
  have hA : A≠0 := scale_ne _ _
  have conjTwo : conj (2 : ℂ) = 2 := map_ofNat _ _
  have conjA : conj A=A := by simp [A,leadingScale,conjTwo]
  have hf : mixed bs (asComplex (harmonicTailInput ts bs n)) z =
      m+A*(z^n+bs.prod*(conj z)^n) := harmonicTail_output ts bs n z
  dsimp only
  rw [hf]
  simp only [fieldEquation,conjugateEquation,tailRemainder,map_add,map_mul,map_pow,aeval_C,
    aeval_X,v,w,conjA,conj_conj]
  change A*(z^n+bs.prod*(conj z)^n+A⁻¹*m)=_ ∧
    A*(conj bs.prod*z^n+(conj z)^n+A⁻¹*conj m)=_
  constructor <;> field_simp <;> ring

/-- The ideal of the two complexified mixed-output equations. -/
def tailIdeal (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) : Ideal Ring₂ :=
  Ideal.span {fieldEquation ts bs n,conjugateEquation ts bs n}

/-- The global complex zero algebra of the physical field is finite
dimensional whenever the added output degree exceeds the old one. -/
theorem finite_tail_algebra (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ)
    (hn : bs≠[]) (hb : ∀ b∈bs,‖b‖<1) (degree : ceiling (mixedTerms bs (lift ts))<n) :
    Module.Finite ℂ (Ring₂ ⧸ tailIdeal ts bs n) := by
  have hdet : 1-bs.prod*conj bs.prod≠0 := by
    intro h
    have eq : bs.prod*conj bs.prod=1 := (sub_eq_zero.mp h).symm
    have norms := congrArg (fun z : ℂ => ‖z‖) eq
    change ‖bs.prod*conj bs.prod‖=‖(1:ℂ)‖ at norms
    rw [norm_mul,norm_conj,norm_one] at norms
    have := prod_norm_lt_one bs hn hb
    nlinarith [norm_nonneg bs.prod]
  apply FiniteLeadingQuotient.finite_of_mixed_leading_powers (tailIdeal ts bs n) n bs.prod (conj bs.prod)
    (tailRemainder ts bs n id) (tailRemainder ts bs n conj) hdet
    (tailRemainder_degree ts bs n id degree) (tailRemainder_degree ts bs n conj degree)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Reduction with a finite-dimensional *global* complex zero algebra. A
single polynomial core works simultaneously for all sufficiently large
degrees of the added harmonic tail, with exactly the same local index. -/
theorem exists_finite_algebra_representatives {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (bs : List ℂ) (hn : bs≠[]) (hb : ∀ b∈bs,‖b‖<1)
    (hi : IsolatedZero (mixed bs (asComplex U))) :
    ∃ (ts : List (ℝ×ℕ×ℕ)) (K : ℕ), ∀ n : ℕ, K<n →
      Module.Finite ℂ (Ring₂ ⧸ tailIdeal ts bs n) ∧
      IsolatedZero (mixed bs (asComplex (harmonicTailInput ts bs n))) ∧
      ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ↔
        HasLocalIndex (mixed bs (asComplex (harmonicTailInput ts bs n))) k := by
  obtain ⟨ts,K,_,degree,h⟩ := exists_index_preserving_harmonic_tail hU bs hi
  exact ⟨ts,K,fun n hK => ⟨finite_tail_algebra ts bs n hn hb (degree.trans_lt hK),h n hK⟩⟩

end MixedLoewner.HarmonicTail
