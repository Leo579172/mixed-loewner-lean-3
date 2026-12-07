import MixedLoewner.ChebyshevKernelReduction
import MixedLoewner.WronskianReduction
import MixedLoewner.WronskianMonodromy

/-! Functional properties of the actual operators used in relative Rolle. -/

noncomputable section
open Finset
open scoped BigOperators ContDiff

namespace MixedLoewner.Analytic
open AngularSubresultant

theorem analytic_everywhere_smooth {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t) :
    ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr (fun t => (hf t).contDiffAt)

theorem applyRow_smooth (k : ℕ) (p : Row) (v : ℝ → ℝ)
    (hp : ∀ t, RegularAt p t) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (applyRow k p v) := by
  apply ContDiff.sum
  intro j _
  have hvi : ContDiff ℝ ∞ (iteratedDeriv (k-j) v) := by
    rw [iteratedDeriv_eq_iterate]
    exact hv.iterate_deriv (k-j)
  exact (analytic_everywhere_smooth (fun t => hp t j)).mul hvi

theorem applyRow_signed_monodromy (k : ℕ) (p : Row) (v : ℝ → ℝ) (T σ : ℝ)
    (hp : ∀ j, Function.Periodic (p j) T) (hv : ∀ t, v (t+T) = σ*v t) (t : ℝ) :
    applyRow k p v (t+T) = σ*applyRow k p v t := by
  simp only [applyRow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp j t, signed_shift_iteratedDeriv v T σ hv]
  ring

def applyRowOnSpace (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (k : ℕ) (p : Row) :
    E →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := applyRow k p f.val
  map_add' := fun f g => applyRow_input_add k p (hE f) (hE g)
  map_smul' := fun c f => applyRow_input_smul k p (hE f) c

theorem wronskianRow_annihilates_space (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) (k : ℕ)
    (B : Basis (Fin k) ℝ E) (f : E) :
    applyRow k (wronskianRow (fun j => (B j).val)) f.val = 0 := by
  let L := applyRowOnSpace E hE k (wronskianRow (fun j => (B j).val))
  have hz : L = 0 := B.ext (fun j => wronskianRow_annihilates _ j)
  exact congrArg (fun l : E →ₗ[ℝ] (ℝ → ℝ) => l f) hz

theorem row_eq_wronskian_of_space (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t) {k : ℕ} (hk : 0 < k)
    {T : ℝ} (hT : 0 < T) (hbound : ChebyshevJetBound E k T)
    (B : Basis (Fin k) ℝ E) (p : Row) (hp0 : p 0 = 1) (hpb : Bounded p k)
    (hker : ∀ f : E, applyRow k p f.val = 0) :
    p = wronskianRow (fun j => (B j).val) := by
  funext j t
  exact row_eq_wronskianRow_at _ p t
    (chebyshev_basis_wronskian_ne_zero E hE hk hT hbound B t)
    (congrFun hp0 t) hpb (fun i => congrFun (hker (B i)) t) j

end MixedLoewner.Analytic
