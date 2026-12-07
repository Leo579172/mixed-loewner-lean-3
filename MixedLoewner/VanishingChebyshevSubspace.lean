import MixedLoewner.ChebyshevJetSpace
import Mathlib.LinearAlgebra.Basis.Fin

/-! # The vanishing hyperplane in a Chebyshev kernel

Evaluation at the distinguished point cuts the actual function space by
one dimension. Initial-jet interpolation constructs its basis and a
complement, as used in Proposition 14.1.
-/
noncomputable section
open Set Finset
namespace MixedLoewner.Analytic

def vanishingSubspace (E : Submodule ℝ (ℝ→ℝ)) (a : ℝ) : Submodule ℝ (ℝ→ℝ) where
  carrier := {f | f∈E ∧ f a=0}
  zero_mem' := ⟨E.zero_mem,rfl⟩
  add_mem' := by rintro f g ⟨hf,hfz⟩ ⟨hg,hgz⟩; exact ⟨E.add_mem hf hg,by simp [hfz,hgz]⟩
  smul_mem' := by rintro c f ⟨hf,hfz⟩; exact ⟨E.smul_mem c hf,by simp [hfz]⟩

lemma vanishingSubspace_le (E : Submodule ℝ (ℝ→ℝ)) (a : ℝ) : vanishingSubspace E a≤E :=
  fun _ h=>h.1

lemma vanishingSubspace_analytic (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (a : ℝ) :
    ∀f:vanishingSubspace E a,∀t,AnalyticAt ℝ f.val t :=
  fun f t=>hE ⟨f.val,f.property.1⟩ t

def vanishingJet (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (n : ℕ) (a : ℝ) :
    vanishingSubspace E a →ₗ[ℝ] (Fin n→ℝ) where
  toFun f j := iteratedDeriv (j.val+1) f.val a
  map_add' := by
    intro f g; funext j
    exact iteratedDeriv_add ((vanishingSubspace_analytic E hE a f a).contDiffAt)
      ((vanishingSubspace_analytic E hE a g a).contDiffAt)
  map_smul' := by
    intro c f; funext j
    exact iteratedDeriv_const_smul ((vanishingSubspace_analytic E hE a f a).contDiffAt) c

lemma vanishingJet_bijective (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (n : ℕ) (a : ℝ)
    (hJ : Function.Bijective (analyticSpaceJet E hE (n+1) a)) :
    Function.Bijective (vanishingJet E hE n a) := by
  constructor
  · intro f g h
    have he : (⟨f.val,f.property.1⟩:E)=(⟨g.val,g.property.1⟩:E) := by
      apply hJ.1
      funext j
      refine Fin.cases ?_ (fun i=>?_) j
      · change f.val a=g.val a
        rw [f.property.2,g.property.2]
      · exact congrFun h i
    exact Subtype.ext (congrArg (fun w : E => w.val) he)
  · intro v
    obtain ⟨f,hf⟩ := hJ.2 (Fin.cons 0 v)
    have hz : f.val a=0 := congrFun hf 0
    refine ⟨⟨f.val,⟨f.property,hz⟩⟩,?_⟩
    funext i
    exact congrFun hf i.succ

/-- The actual codimension-one function space has the expected basis. -/
noncomputable def vanishingBasis (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (n : ℕ) (a : ℝ)
    (hJ : Function.Bijective (analyticSpaceJet E hE (n+1) a)) :
    Basis (Fin n) ℝ (vanishingSubspace E a) :=
  (Pi.basisFun ℝ (Fin n)).map
    (LinearEquiv.ofBijective (vanishingJet E hE n a) (vanishingJet_bijective E hE n a hJ)).symm

lemma vanishingSubspace_finrank (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (n : ℕ) (a : ℝ)
    (hJ : Function.Bijective (analyticSpaceJet E hE (n+1) a)) :
    Module.finrank ℝ (vanishingSubspace E a)=n := by
  rw [Module.finrank_eq_card_basis (vanishingBasis E hE n a hJ)]
  simp

/-- A vanishing basis followed by one normalized complement is a full
basis of the original space, in exactly the `snoc` order of the proof. -/
theorem vanishing_basis_complement (E : Submodule ℝ (ℝ→ℝ))
    (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t) (n : ℕ) (a : ℝ)
    (B : Basis (Fin (n+1)) ℝ E)
    (hJ : Function.Bijective (analyticSpaceJet E hE (n+1) a)) :
    ∃ (B₀ : Basis (Fin n) ℝ (vanishingSubspace E a)) (φ : E)
      (B' : Basis (Fin (n+1)) ℝ E),
      φ.val a=1 ∧ (fun j=>(B' j).val)=Fin.snoc (fun i=>(B₀ i).val) φ.val := by
  classical
  let B₀ := vanishingBasis E hE n a hJ
  obtain ⟨φ,hφ⟩ := hJ.2 (fun _=>1)
  have hφa : φ.val a=1 := congrFun hφ 0
  let inc := Submodule.inclusion (vanishingSubspace_le E a)
  let ψ : Fin n→E := fun i=>inc (B₀ i)
  have hi : Function.Injective inc := Submodule.inclusion_injective _
  have hψ : LinearIndependent ℝ ψ := B₀.linearIndependent.map' inc (LinearMap.ker_eq_bot.mpr hi)
  let ev : E→ₗ[ℝ]ℝ :=
    { toFun := fun f=>f.val a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have spanle : Submodule.span ℝ (range ψ)≤LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (B₀ i).val a=0
    exact (B₀ i).property.2
  have hφnot : φ∉Submodule.span ℝ (range ψ) := by
    intro h
    have hz : φ.val a=0 := spanle h
    linarith
  have hli : LinearIndependent ℝ (Fin.snoc ψ φ) := linearIndependent_fin_snoc.mpr ⟨hψ,hφnot⟩
  have hdim : Fintype.card (Fin (n+1))=Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis B).symm
  let B' := basisOfLinearIndependentOfCardEqFinrank hli hdim
  refine ⟨B₀,φ,B',hφa,?_⟩
  have eq := coe_basisOfLinearIndependentOfCardEqFinrank hli hdim
  funext j
  change ((basisOfLinearIndependentOfCardEqFinrank hli hdim) j).val=_
  rw [congrFun eq j]
  refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [ψ,inc]

end MixedLoewner.Analytic
