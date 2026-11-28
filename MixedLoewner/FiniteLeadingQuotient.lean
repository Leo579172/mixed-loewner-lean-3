import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic

/-! Quotients with pure leading powers of both coordinates are finite.
The images of the rectangle of monomials with both exponents less than N
span, by reduction in strictly decreasing total degree. -/
noncomputable section
open MvPolynomial Set
open scoped BigOperators
namespace MixedLoewner.FiniteLeadingQuotient
variable {K : Type*} [Field K]
local notation "R" => MvPolynomial (Fin 2) K

private theorem mono_two (m : Fin 2 →₀ ℕ) (c : K) :
    monomial m c=C c*(X 0^m 0*X 1^m 1) := by
  rw [monomial_eq,Finsupp.prod_fintype m (fun i n => X i ^ n) (fun _=>pow_zero _),Fin.prod_univ_two]

private theorem exps_le {p : R} {m : Fin 2 →₀ ℕ} (hm : m∈p.support) :
    m 0 + m 1 ≤ p.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype m (fun _ n=>n) (fun _=>rfl),Fin.sum_univ_two] at h
  exact h

/-- The quotient is finite over the coefficient field whenever each Nth
coordinate power can be replaced by a polynomial of lower total degree. -/
theorem finite_and_finrank_le_of_coordinate_relations (J : Ideal R) (N : ℕ) (lower : Fin 2 → R)
    (degree : ∀ i, (lower i).totalDegree<N) (rel : ∀ i, X i ^N-lower i∈J) :
    Module.Finite K (R ⧸ J) ∧ Module.finrank K (R ⧸ J) ≤ N^2 := by
  classical
  let q := Ideal.Quotient.mkₐ K J
  let basisMon (i : Fin N × Fin N) := q (X 0 ^ (i.1:ℕ) * X 1 ^ (i.2:ℕ))
  let V := Submodule.span K (range basisMon)
  have reduce (i : Fin 2) : q (X i ^ N) = q (lower i) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (rel i)
  have all (n : ℕ) : ∀ p : R, p.totalDegree ≤ n → q p ∈ V := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn
      rw [p.as_sum]
      rw [map_sum]
      apply Submodule.sum_mem
      intro m hm
      let c := coeff m p
      let a := m 0
      let b := m 1
      have ab : a+b≤n := (exps_le hm).trans hn
      rw [mono_two]
      change q (C c * (X 0^a*X 1^b))∈V
      have scalar (g : R) (hg : q g∈V) : q (C c*g)∈V := by
        simpa only [Algebra.smul_def,map_mul,AlgHom.commutes] using V.smul_mem c hg
      apply scalar
      by_cases ha : a<N
      · by_cases hb : b<N
        · exact Submodule.subset_span (Set.mem_range_self (⟨⟨a,ha⟩,⟨b,hb⟩⟩ : Fin N × Fin N))
        · let g : R := (X 0^a*X 1^(b-N))*lower 1
          have dg : g.totalDegree < n := by
            have e := totalDegree_mul (X 0^a*X 1^(b-N) : R) (lower 1)
            have cm := totalDegree_mul (X 0^a : R) (X 1^(b-N))
            simp only [totalDegree_X_pow] at cm
            change ((X 0^a*X 1^(b-N))*lower 1 : R).totalDegree < n
            have dl := degree 1
            omega
          have pw : (X 1 : R)^b = X 1^(b-N)*X 1^N := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
          rw [pw,←mul_assoc,map_mul,reduce 1,←map_mul]
          exact ih _ dg g le_rfl
      · let g : R := (X 0^(a-N)*X 1^b)*lower 0
        have dg : g.totalDegree < n := by
          have e := totalDegree_mul (X 0^(a-N)*X 1^b : R) (lower 0)
          have cm := totalDegree_mul (X 0^(a-N) : R) (X 1^b)
          simp only [totalDegree_X_pow] at cm
          change ((X 0^(a-N)*X 1^b)*lower 0 : R).totalDegree < n
          have dl := degree 0
          omega
        have pw : (X 0 : R)^a=X 0^(a-N)*X 0^N := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
        rw [pw,mul_right_comm, map_mul,reduce 0,←map_mul]
        exact ih _ dg g le_rfl
  have spans : V=⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact all _ p le_rfl
  constructor
  · exact Module.finite_def.mpr (Submodule.fg_def.mpr ⟨range basisMon,finite_range _,spans⟩)
  · have h : (range basisMon).finrank K ≤ Fintype.card (Fin N × Fin N) := finrank_range_le_card _
    change Module.finrank K V ≤ _ at h
    rw [spans, finrank_top] at h
    simpa [sq] using h

theorem finite_of_coordinate_relations (J : Ideal R) (N : ℕ) (lower : Fin 2 → R)
    (degree : ∀ i, (lower i).totalDegree<N) (rel : ∀ i, X i ^N-lower i∈J) :
    Module.Finite K (R ⧸ J) :=
  (finite_and_finrank_le_of_coordinate_relations J N lower degree rel).1

/-- An invertible leading coefficient matrix reduces a two-polynomial
system to the two coordinate power relations at the same degree. -/
theorem finite_and_finrank_le_of_mixed_leading_powers (J : Ideal R) (N : ℕ) (b c : K) (f g : R)
    (hdet : 1-b*c ≠ 0) (hf : f.totalDegree<N) (hg : g.totalDegree<N)
    (h₁ : X 0^N + C b*X 1^N + f ∈ J)
    (h₂ : C c*X 0^N + X 1^N + g ∈ J) : Module.Finite K (R ⧸ J) ∧ Module.finrank K (R ⧸ J) ≤ N^2 := by
  let a := (1-b*c)⁻¹
  let lower : Fin 2 → R := ![C a*(C b*g-f), C a*(C c*f-g)]
  have small (w : K) (p q : R) (hp : p.totalDegree<N) (hq : q.totalDegree<N) :
      (C a*(C w*p-q)).totalDegree<N := by
    have h := totalDegree_mul (C w : R) p
    have k := totalDegree_sub (C w*p) q
    have l := totalDegree_mul (C a : R) (C w*p-q)
    simp only [totalDegree_C,zero_add] at h l
    omega
  apply finite_and_finrank_le_of_coordinate_relations J N lower
  · intro i
    fin_cases i
    · exact small b g f hg hf
    · exact small c f g hf hg
  have inv : C a*(1-C b*C c)=(1:R) := by
    rw [←map_mul,←map_one C,←map_sub,←map_mul,show a*(1-b*c)=1 from inv_mul_cancel₀ hdet,map_one]
  intro i
  fin_cases i
  · change X 0^N-C a*(C b*g-f)∈J
    have incl := J.mul_mem_left (C a) (J.sub_mem h₁ (J.mul_mem_left (C b) h₂))
    convert incl using 1
    linear_combination -(X 0^N)*inv
  · change X 1^N-C a*(C c*f-g)∈J
    have incl := J.mul_mem_left (C a) (J.sub_mem h₂ (J.mul_mem_left (C c) h₁))
    convert incl using 1
    linear_combination -(X 1^N)*inv

theorem finite_of_mixed_leading_powers (J : Ideal R) (N : ℕ) (b c : K) (f g : R)
    (hdet : 1-b*c ≠ 0) (hf : f.totalDegree<N) (hg : g.totalDegree<N)
    (h₁ : X 0^N + C b*X 1^N + f ∈ J)
    (h₂ : C c*X 0^N + X 1^N + g ∈ J) : Module.Finite K (R ⧸ J) :=
  (finite_and_finrank_le_of_mixed_leading_powers J N b c f g hdet hf hg h₁ h₂).1

/-- The common affine zeros of two generators inject into the algebra
characters of their quotient, a finite set for a finite-dimensional algebra. -/
theorem finite_and_card_le_finrank_of_finite_quotient (P Q : R)
    (h : Module.Finite K (R ⧸ Ideal.span ({P,Q} : Set R))) :
    {u : Fin 2→K | eval u P=0 ∧ eval u Q=0}.Finite ∧
      {u : Fin 2→K | eval u P=0 ∧ eval u Q=0}.ncard ≤ Module.finrank K (R ⧸ Ideal.span ({P,Q} : Set R)) := by
  classical
  let J : Ideal R := Ideal.span {P,Q}
  let Z := {u : Fin 2→K | eval u P=0 ∧ eval u Q=0}
  letI : Module.Finite K (R ⧸ J) := h
  have vanish (u : Z) (a : R) (ha : a∈J) : aeval (u.val) a=0 := by
    obtain ⟨s,t,eq⟩ := Ideal.mem_span_pair.mp ha
    change eval u.val a=0
    rw [←eq,map_add,map_mul,map_mul,u.property.1,u.property.2]
    simp
  let charMap (u : Z) : (R ⧸ J) →ₐ[K] K := Ideal.Quotient.liftₐ J (aeval u.val) (vanish u)
  have inj : Function.Injective charMap := by
    intro u v hh
    apply Subtype.ext
    funext i
    have eq := DFunLike.congr_fun hh (Ideal.Quotient.mk J (X i))
    change aeval u.val (X i : R) = aeval v.val (X i : R) at eq
    simpa only [aeval_X] using eq
  haveI : Finite Z := Finite.of_injective charMap inj
  refine ⟨Set.toFinite Z, ?_⟩
  change Nat.card Z ≤ Module.finrank K (R ⧸ J)
  exact (Nat.card_le_card_of_injective charMap inj).trans (card_algHom_le_finrank K (R ⧸ J) K)

theorem finite_zero_set_of_finite_quotient (P Q : R)
    (h : Module.Finite K (R ⧸ Ideal.span ({P,Q} : Set R))) :
    {u : Fin 2→K | eval u P=0 ∧ eval u Q=0}.Finite :=
  (finite_and_card_le_finrank_of_finite_quotient P Q h).1

/-- The two equations have only finitely many common points over K. -/
theorem finite_zero_set_of_mixed_leading_powers (N : ℕ) (b c : K) (f g : R)
    (hdet : 1-b*c ≠ 0) (hf : f.totalDegree<N) (hg : g.totalDegree<N) :
    {u : Fin 2→K | eval u (X 0^N+C b*X 1^N+f)=0 ∧
      eval u (C c*X 0^N+X 1^N+g)=0}.Finite := by
  apply finite_zero_set_of_finite_quotient
  apply finite_of_mixed_leading_powers _ N b c f g hdet hf hg
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

end MixedLoewner.FiniteLeadingQuotient
