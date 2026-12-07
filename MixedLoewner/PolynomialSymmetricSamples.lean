import MixedLoewner.PolynomialSimpleRolle
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Explicit distinct real roots of the symmetric polynomial model -/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PolynomialModel

/-- Positive squared nodes used in the symmetric perturbation. -/
def squaredRootPolynomial (s : ℕ) : ℝ[X] :=
  ∏ j : Fin s, (X-C (((j.val+1:ℕ):ℝ)^2))

/-- Symmetric real roots, together with the root at zero in odd degree. -/
def symmetricModel (ε s r : ℕ) (δ : ℝ) : ℝ[X] :=
  X^ε * expand ℝ 2 ((squaredRootPolynomial s).scaleRoots (δ^2)*(X+1)^r)

theorem squaredRootPolynomial_monic (s : ℕ) : (squaredRootPolynomial s).Monic :=
  monic_prod_X_sub_C (fun j : Fin s => (((j.val+1:ℕ):ℝ)^2)) univ

theorem squaredRootPolynomial_degree (s : ℕ) : (squaredRootPolynomial s).natDegree=s := by
  simp only [squaredRootPolynomial,natDegree_finset_prod_X_sub_C_eq_card,card_univ,Fintype.card_fin]

theorem symmetricModel_monic (ε s r : ℕ) (δ : ℝ) : (symmetricModel ε s r δ).Monic := by
  have hF : ((squaredRootPolynomial s).scaleRoots (δ^2)).Monic :=
    (monic_scaleRoots_iff _).mpr (squaredRootPolynomial_monic s)
  have hX : ((X+1)^r:ℝ[X]).Monic := (show (X+1:ℝ[X]).Monic from by simpa using (monic_X_add_C (1:ℝ))).pow r
  exact (monic_X.pow ε).mul ((monic_expand_iff (by decide : 0<2)).mpr (hF.mul hX))

theorem symmetricModel_degree (ε s r : ℕ) (δ : ℝ) :
    (symmetricModel ε s r δ).natDegree=ε+2*(s+r) := by
  have hF : ((squaredRootPolynomial s).scaleRoots (δ^2)).Monic :=
    (monic_scaleRoots_iff _).mpr (squaredRootPolynomial_monic s)
  have hX : ((X+1)^r:ℝ[X]).Monic := (show (X+1:ℝ[X]).Monic from by simpa using (monic_X_add_C (1:ℝ))).pow r
  have hQ := hF.mul hX
  have hex := (monic_expand_iff (by decide : 0<2)).mpr hQ
  rw [symmetricModel,natDegree_mul (monic_X.pow ε).ne_zero hex.ne_zero,natDegree_X_pow,
    natDegree_expand,natDegree_mul hF.ne_zero hX.ne_zero,natDegree_scaleRoots,
    squaredRootPolynomial_degree,natDegree_pow]
  simp [show (X+1:ℝ[X]).natDegree=1 by simpa using natDegree_X_add_C (1:ℝ),Nat.mul_comm]

private theorem symmetricModel_node (ε s r : ℕ) (δ : ℝ) (j : Fin s) :
    (symmetricModel ε s r δ).eval (δ*((j.val+1:ℕ):ℝ))=0 ∧
    (symmetricModel ε s r δ).eval (-(δ*((j.val+1:ℕ):ℝ)))=0 := by
  have root : (squaredRootPolynomial s).eval (((j.val+1:ℕ):ℝ)^2)=0 := by
    rw [squaredRootPolynomial,eval_prod]
    apply Finset.prod_eq_zero (mem_univ j)
    simp
  have scale : ((squaredRootPolynomial s).scaleRoots (δ^2)).eval (δ^2*(((j.val+1:ℕ):ℝ)^2))=0 := by
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id ℝ) (s:=δ^2) (by simpa using root)
  constructor <;> simp only [symmetricModel,eval_mul,eval_pow,eval_X,expand_eval,neg_sq,mul_pow,scale,zero_mul,mul_zero]

/-- The explicit nodes `±δ(j+1)` and, when ε=1, zero give the full
prescribed distinct real sample. No assertion about unlisted roots is
needed: later multiplicity Rolle proves exactness and simplicity. -/
theorem symmetricModel_distinct_samples {ε s r : ℕ} (hε : ε≤1)
    {δ : ℝ} (hδ : 0<δ) : ∃ S : Finset ℝ, S.card=ε+2*s ∧
      ∀ x∈S, (symmetricModel ε s r δ).eval x=0 := by
  classical
  let f := fun j : Fin s => δ*((j.val+1:ℕ):ℝ)
  have pos (j : Fin s) : 0<f j := mul_pos hδ (by exact_mod_cast Nat.succ_pos j.val)
  have inj : Function.Injective f := by
    intro i j h
    have cast : ((i.val+1:ℕ):ℝ)=((j.val+1:ℕ):ℝ) := mul_left_cancel₀ hδ.ne' h
    apply Fin.ext
    exact Nat.add_right_cancel (Nat.cast_injective cast)
  let Spos := univ.image f
  let Sneg := univ.image (fun j => -(f j))
  have pc : Spos.card=s := by simp [Spos,Finset.card_image_of_injective _ inj]
  have nc : Sneg.card=s := by
    dsimp [Sneg]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin s => -f j) from
      fun i j h => inj (neg_injective h))]
    simp
  have hp (x : ℝ) (hx : x∈Spos) : 0<x := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact pos j
  have hn (x : ℝ) (hx : x∈Sneg) : x<0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact neg_neg_of_pos (pos j)
  have dis : Disjoint Spos Sneg := disjoint_left.mpr fun x hp' hn' =>
    (lt_asymm (hp x hp') (hn x hn'))
  let S := Spos∪Sneg
  have card : S.card=2*s := by rw [card_union_of_disjoint dis,pc,nc]; omega
  have znot : (0:ℝ)∉S := by
    intro hz
    rcases mem_union.mp hz with hz|hz
    · exact (lt_irrefl 0) (hp 0 hz)
    · exact (lt_irrefl 0) (hn 0 hz)
  have roots (x : ℝ) (hx : x∈S) : (symmetricModel ε s r δ).eval x=0 := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (symmetricModel_node ε s r δ j).1
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (symmetricModel_node ε s r δ j).2
  rcases (show ε=0 ∨ ε=1 by omega) with hz|ho
  · refine ⟨S,by omega,roots⟩
  · refine ⟨insert 0 S,by rw [card_insert_of_not_mem znot,card]; omega,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp [symmetricModel,ho]
    · exact roots x hx

/-- Explicit-parameter form of the prescribed symmetric real root sample. -/
theorem symmetricModel_samples (ε s r : ℕ) (δ : ℝ) (hε : ε≤1) (hδ : 0<δ) :
    ∃ S : Finset ℝ, S.card=ε+2*s ∧ ∀ x∈S, (symmetricModel ε s r δ).eval x=0 :=
  symmetricModel_distinct_samples hε hδ

end MixedLoewner.PolynomialModel
