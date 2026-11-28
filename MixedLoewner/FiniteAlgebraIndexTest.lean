import MixedLoewner.HarmonicTailAlgebra

/-! # A finite complex intersection test for the analytic mixed index
Every tested real potential is a polynomial and every tested complex zero algebra
is finite dimensional. Vanishing at the origin suffices to give isolation. -/
noncomputable section
open Complex MvPolynomial Filter Set
open scoped ComplexConjugate Topology
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

def polyPotential (P : Ring₂) (z : ℂ) : ℝ := (aeval (realSlice z) P).re

private theorem poly_analytic (P : Ring₂) (z : ℂ) :
    AnalyticAt ℝ (fun w : ℂ=> aeval (realSlice w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using (analyticAt_const (v:=algebraMap ℂ ℂ a) (x:=z) (𝕜:=ℝ))
  | add P Q hp hq => simpa only [map_add] using hp.add hq
  | mul_X P i hp =>
    have an : AnalyticAt ℝ (fun w=>realSlice w i) z := by
      fin_cases i
      · exact analyticAt_id
      · exact conjCLE.analyticAt z
    simpa only [map_mul,aeval_X] using hp.mul an

theorem polyPotential_analytic (P : Ring₂) (z : ℂ) : AnalyticAt ℝ (polyPotential P) z :=
  (reCLM.analyticAt _).comp (poly_analytic P z)

theorem harmonicTail_is_polyPotential (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) :
    ∃ P : Ring₂, polyPotential P=harmonicTailInput ts bs n := by
  refine ⟨encode id (lift ts) + X 0^(n+bs.length),?_⟩
  funext z
  have val := (encode_value (lift ts) z).1
  rw [value_lift] at val
  simp only [polyPotential,map_add,map_pow,aeval_X,val]
  rfl

/-- Both equations use independent complex variables. Their restrictions to
the real plane give the actual mixed field and its conjugate up to scale. -/
def Represents (F G : Ring₂) (f : ℂ→ℂ) : Prop :=
  ∃ c : ℂ, c≠0 ∧ ∀ z : ℂ,
    c * aeval (realSlice z) F=f z ∧ c * aeval (realSlice z) G=conj (f z)

theorem finite_real_zeros {F G : Ring₂} {f : ℂ→ℂ}
    (alg : Module.Finite ℂ (Ring₂ ⧸ Ideal.span ({F,G} : Set Ring₂))) (rep : Represents F G f) :
    {z : ℂ | f z=0}.Finite := by
  let S := {u : Fin 2→ℂ | eval u F=0 ∧ eval u G=0}
  have fin : S.Finite := FiniteLeadingQuotient.finite_zero_set_of_finite_quotient F G alg
  obtain ⟨c,hc,atZ⟩ := rep
  have inj : Function.Injective realSlice := fun u v h => congrFun h 0
  apply (fin.preimage inj.injOn).subset
  intro z (hz : f z=0)
  obtain ⟨a,b⟩ := atZ z
  rw [hz] at a b
  simp only [map_zero] at b
  exact ⟨(mul_eq_zero.mp a).resolve_left hc,(mul_eq_zero.mp b).resolve_left hc⟩

private theorem isolated_of_finite {f : ℂ→ℂ} (fin : {z : ℂ | f z=0}.Finite) (zero : f 0=0) :
    IsolatedZero f := by
  let E := {z : ℂ | f z=0} \ {0}
  have hE : E.Finite := fin.subset (by intro x h; exact h.1)
  have hn : (0:ℂ)∉E := fun h=>h.2 (Set.mem_singleton 0)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨zero,r,hr,fun z hp hz eq => ?_⟩
  exact h (by simpa using hz) ⟨eq,fun he => (norm_pos_iff.mp hp) (Set.mem_singleton_iff.mp he)⟩

/-- Finite polynomial intersection problem, with no assumption of isolation
and no power-series data or packet choices. -/
def FiniteAlgebraIndexBound : Prop :=
  ∀ (P F G : Ring₂) (bs : List ℂ), bs≠[] → (∀ b∈bs,‖b‖<1) →
    Module.Finite ℂ (Ring₂ ⧸ Ideal.span ({F,G} : Set Ring₂)) →
    Represents F G (mixed bs (asComplex (polyPotential P))) →
    mixed bs (asComplex (polyPotential P)) 0=0 →
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex (polyPotential P))) k ∧ -(bs.length:ℤ)≤k

theorem mixedIndexBound_iff_finiteAlgebraIndexBound :
    MixedIndexBound ↔ FiniteAlgebraIndexBound := by
  constructor
  · intro bound P F G bs hn hb alg rep zero
    exact bound _ bs (polyPotential_analytic P 0) hn hb (isolated_of_finite (finite_real_zeros alg rep) zero)
  · intro test
    apply mixedIndexBound_iff_harmonicTopPolynomialBound.mpr
    intro ts bs hn hb n _ degree iso
    obtain ⟨P,hP⟩ := harmonicTail_is_polyPotential ts bs n
    have alg := finite_tail_algebra ts bs n hn hb degree
    have rep : Represents (fieldEquation ts bs n) (conjugateEquation ts bs n)
        (mixed bs (asComplex (harmonicTailInput ts bs n))) := by
      refine ⟨leadingScale n bs.length,div_ne_zero ?_ (by norm_num),tailEquations_eval ts bs n⟩
      exact_mod_cast (derivMult_pos n bs.length).ne'
    rw [←hP] at iso rep ⊢
    exact test P _ _ bs hn hb alg rep iso.1

end MixedLoewner.HarmonicTail
