import MixedLoewner.WeightedRolleGlobalGluing
import MixedLoewner.WeightedRolleCardinality
import MixedLoewner.FiniteZeroNeighborhoods

/-! # Weighted Rolle from the proved local replacement constructions

This is the finite assembly step: isolated local patches are selected in
disjoint neighborhoods, their actual corrections are periodized, and the
relative Rolle theorem is applied to the resulting smooth function.
-/
noncomputable section
open Set Finset Metric
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.Analytic
open AngularSubresultant Crossings

/-- The finite global assembly uses local functions with proved supports
and zero sets. The only numerical inputs are their actual cardinalities. -/
theorem relative_weighted_bound_of_local_patches (k : ℕ) (hk : 0<k)
    (E : Submodule ℝ (ℝ→ℝ)) (hE : ∀f:E,∀t,AnalyticAt ℝ f.val t)
    (T : ℝ) (hT : 0<T) (hbound : ChebyshevJetBound E k T)
    (hmono : ∀f:E,∀t,f.val (t+T)=(-1:ℝ)^(k-1)*f.val t)
    (B : Basis (Fin k) ℝ E) (A : Row) (monic : A 0=1) (bounded : Bounded A k)
    (regular : ∀t,RegularAt A t) (period : ∀j,Function.Periodic (A j) T)
    (kernel : ∀f:E,applyRow k A f.val=0)
    (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (gp : ∀t,g (t+T)=(-1:ℝ)^(k-1)*g t)
    (a : ℝ) (ga : g a≠0) (ha : applyRow k A g a≠0) (Z : Finset ℝ)
    (zeros : ∀x,x∈Z ↔ x∈Ico a (a+T) ∧ (g x=0 ∨ applyRow k A g x=0))
    (inputCredit outputCredit : ℝ→ℤ)
    (patches : ∀t∈Z,∀R:ℝ,0<R →
      (∀x∈closedBall t R,x≠t → g x≠0 ∧ applyRow k A g x≠0) →
      ∃r:ℝ,0<r ∧ r<R ∧ ∃P:LocalRollePatch k A g t r,
        (P.inputZeros.card:ℤ)=inputCredit t ∧ (P.outputZeros.card:ℤ)≤outputCredit t) :
    (∑t∈Z,inputCredit t)≤∑t∈Z,outputCredit t := by
  classical
  have interior (z : ℝ) (hz : z∈Z) : z∈Ioo a (a+T) := by
    obtain ⟨hi,hz0⟩ := (zeros z).mp hz
    refine ⟨lt_of_le_of_ne hi.1 ?_,hi.2⟩
    intro eq
    subst z
    exact hz0.elim ga ha
  obtain ⟨R⟩ := separatingRadii_exists Z a (a+T) interior
  have unionZeros (x : ℝ) (hx : x∈Ico a (a+T)) :
      (g x=0 ∨ applyRow k A g x=0)↔x∈Z := by
    rw [zeros]
    exact ⟨fun h=>⟨hx,h⟩,fun h=>h.2⟩
  have choices (z : Z) := patches z.val z.property (R.radius z) (R.positive z)
    (fun x hx hn=>R.punctured_nonzero g (applyRow k A g) unionZeros z hx hn)
  choose r hr hsmall P input output using choices
  let R' := R.shrink r hr (fun z=>(hsmall z).le)
  have outside (x : ℝ) (hx : x∈Ico a (a+T)) (hn : ∀z:Z,x∉closedBall z.val (r z)) :
      g x≠0 ∧ applyRow k A g x≠0 := by
    apply R'.outside_nonzero g (applyRow k A g) unionZeros hx
    simpa only [Set.mem_iUnion,not_exists] using hn
  obtain ⟨v,S,H,hv,vp,S_exact,H_exact,Scard,Hcard,Ssimple,_⟩ :=
    glue_local_rolle_patches hg hT (pow_ne_zero _ (by norm_num)) gp
      (fun z:Z=>z.val) r P R'.disjoint R'.inside outside
  have card := relative_rolle_card_le k hk E hE T hT hbound hmono B A monic bounded
    regular period kernel v hv vp a S H
    (fun x hx=>⟨((S_exact x).mp hx).1,((S_exact x).mp hx).2,Ssimple x hx⟩)
    (fun x hx hz=>(H_exact x).mpr ⟨hx,hz⟩)
  have card' : (S.card:ℤ)≤H.card := by exact_mod_cast card
  have inputSum : (S.card:ℤ)=∑t∈Z,inputCredit t := by
    rw [Scard,Nat.cast_sum]
    simp_rw [input]
    exact Finset.sum_coe_sort Z inputCredit
  have outputSum : (H.card:ℤ)≤∑t∈Z,outputCredit t := by
    rw [Hcard,Nat.cast_sum,←Finset.sum_coe_sort Z outputCredit]
    exact Finset.sum_le_sum (fun z _=>output z)
  rw [←inputSum]
  exact card'.trans outputSum

end MixedLoewner.Analytic
