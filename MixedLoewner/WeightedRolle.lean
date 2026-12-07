import MixedLoewner.WeightedRolleLocalPatch
import MixedLoewner.WeightedRollePatchAssembly
import MixedLoewner.WeightedCreditSums
import MixedLoewner.TerminalAngularOrder

/-! # The weighted Rolle theorem on a period

The theorem has no perturbation or local-patch premise. Its proof constructs
all local patches from the analytic input and operator, glues their actual
compact corrections, and applies the relative Rolle theorem to the resulting
smooth periodic or antiperiodic function. The seam is chosen outside both
zero sets; the period-rotation module removes that harmless restriction.
-/
noncomputable section
open Set Finset Metric
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.Analytic
open AngularSubresultant Crossings

/-- Weighted Rolle on a period cut outside both zero sets. This is the
analytic, arbitrary-multiplicity statement used by the low-degree terminal
operator; all smoothing constructions are proved in its dependencies. -/
theorem weighted_rolle_anchored (N k : ℕ) (hN : 0<N) (hk : 0<k)
    (A : Row) (monic : A 0=1) (bounded : Bounded A k)
    (regular : ∀t,RegularAt A t) (T : ℝ) (hT : 0<T)
    (period : ∀j,Function.Periodic (A j) T)
    (B : Basis (Fin k) ℝ (analyticKernel k A))
    (hbound : ChebyshevJetBound (analyticKernel k A) k T)
    (kernelMono : ∀f:analyticKernel k A,∀t,f.val (t+T)=(-1:ℝ)^(k-1)*f.val t)
    (g : ℝ→ℝ) (hg : ∀t,AnalyticAt ℝ g t)
    (gp : ∀t,g (t+T)=(-1:ℝ)^(k-1)*g t)
    (nonzero : applyRow k A g≠0)
    (cap : ∀t,(scalarData (applyRow k A g) t).1≤2*N-1)
    (a : ℝ) (ga : g a≠0) (ha : applyRow k A g a≠0) (G H : Finset ℝ)
    (hG : ∀t,t∈G ↔ t∈Ico a (a+T) ∧ g t=0)
    (hH : ∀t,t∈H ↔ t∈Ico a (a+T) ∧ applyRow k A g t=0) :
    (∑t∈G,tangentCredit (N+k) (scalarData g t).1)≤
      ∑t∈H,tangentCredit N (scalarData (applyRow k A g) t).1 := by
  classical
  have ng : g≠0 := by
    intro eq
    apply nonzero
    rw [eq]
    funext x
    simp [applyRow]
  have outAnalytic (t : ℝ) : AnalyticAt ℝ (applyRow k A g) t :=
    applyRow_regular k (regular t) (hg t)
  have jg (t : ℝ) : Nonempty (ScalarJet g t) := SlopeOperator.global_scalar_jet hg ng t
  have jh (t : ℝ) : Nonempty (ScalarJet (applyRow k A g) t) :=
    SlopeOperator.global_scalar_jet outAnalytic nonzero t
  have dimension : k≤Module.finrank ℝ (analyticKernel k A) := by
    rw [Module.finrank_eq_card_basis B]
    simp
  have unionZeros (t : ℝ) : t∈G∪H ↔
      t∈Ico a (a+T) ∧ (g t=0 ∨ applyRow k A g t=0) := by
    rw [Finset.mem_union,hG,hH]
    tauto
  have result := relative_weighted_bound_of_local_patches k hk
    (analyticKernel k A) (fun f=>f.property.1) T hT hbound kernelMono B A monic bounded
    regular period (fun f=>f.property.2) g
    (contDiff_iff_contDiffAt.mpr fun t=>(hg t).contDiffAt) gp a ga ha (G∪H) unionZeros
    (fun t=>tangentCredit (N+k) (scalarData g t).1)
    (fun t=>tangentCredit N (scalarData (applyRow k A g) t).1)
    (by
      intro t ht R hR isolated
      obtain ⟨J⟩ := jg t
      obtain ⟨K⟩ := jh t
      exact weighted_rolle_local_patch N k hN hk A monic bounded regular dimension g hg
        t J K (cap t) R hR isolated)
  obtain ⟨inputUnion,outputUnion⟩ := sum_credit_union_of_zero_sets g (applyRow k A g)
    (N+k) N (Ico a (a+T)) G H (fun t _=>jg t) (fun t _=>jh t) hG hH
  rwa [inputUnion,outputUnion] at result

end MixedLoewner.Analytic
