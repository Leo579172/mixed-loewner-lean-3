import MixedLoewner.SmoothJetChange
import MixedLoewner.TerminalKernelJets
import Mathlib.LinearAlgebra.Determinant

/-!
# Scalar Wronskian geometry

The Wronskians in the relative Rolle proof are ordinary determinants of
successive derivative jets. This file proves their analytic regularity,
their exact scaling under multiplication by a common function, and the
nonvanishing of the full Wronskian of a basis of a monic analytic kernel.
-/

noncomputable section
open Matrix Finset OrderDual
open scoped BigOperators ContDiff

namespace MixedLoewner.Analytic
open AngularSubresultant

/-- The ordinary scalar Wronskian, with successive derivative jets as rows. -/
def scalarJetMatrix {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => iteratedDeriv i.val (f j) t

def scalarWronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (scalarJetMatrix f t).det

theorem scalarWronskian_analytic {n : ℕ} (f : Fin n → ℝ → ℝ) {t : ℝ}
    (hf : ∀ j, AnalyticAt ℝ (f j) t) : AnalyticAt ℝ (scalarWronskian f) t := by
  change AnalyticAt ℝ (fun x => Matrix.det (fun i j : Fin n => iteratedDeriv i.val (f j) x)) t
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_prod
  intro j _
  rw [iteratedDeriv_eq_iterate]
  exact (hf j).iterated_deriv _

/-- The triangular jet matrix for a common multiplier. -/
def multiplicationJetMatrix (n : ℕ) (g : ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => changeJet g id i.val j.val t

theorem multiplicationJetMatrix_det (n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    (multiplicationJetMatrix n g t).det = g t ^ n := by
  have ht : (multiplicationJetMatrix n g t).BlockTriangular toDual := by
    intro i j hij
    exact congrFun (changeJet_above g id i.val j.val hij) t
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp [multiplicationJetMatrix, changeJet_diag]

/-- The actual jet matrix of `g*f` factors by the lower triangular Leibniz
matrix. In particular, common zeros of `g` do not need to be excluded. -/
theorem multiplicationJetMatrix_mul {n : ℕ} (g : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    {t : ℝ} (hg : AnalyticAt ℝ g t) (hf : ∀ j, AnalyticAt ℝ (f j) t) :
    scalarJetMatrix (fun j x => g x * f j x) t =
      multiplicationJetMatrix n g t * scalarJetMatrix f t := by
  ext i j
  rw [Matrix.mul_apply]
  change iteratedDeriv i.val (fun x => g x * f j x) t =
    ∑ k : Fin n, changeJet g id i.val k.val t * iteratedDeriv k.val (f j) t
  rw [Fin.sum_univ_eq_sum_range
    (fun k => changeJet g id i.val k t * iteratedDeriv k (f j) t)]
  have he := iterated_coordinate_product (g := g) (τ := id) hg analyticAt_id (hf j) i.val
  dsimp only [id_eq] at he
  rw [he]
  change (∑ k ∈ range (i.val + 1), changeJet g id i.val k t * iteratedDeriv k (f j) t) =
    ∑ k ∈ range n, changeJet g id i.val k t * iteratedDeriv k (f j) t
  apply Finset.sum_subset (Finset.range_mono i.isLt)
  intro k _ hk
  have hki : i.val < k := by rw [mem_range] at hk; omega
  rw [changeJet_above _ _ _ _ hki]
  exact zero_mul _

/-- Wronskian scaling in the paper: multiplying each of `n` functions by
`g` multiplies the determinant by exactly `g^n`, including at zeros of `g`. -/
theorem scalarWronskian_mul {n : ℕ} (g : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    {t : ℝ} (hg : AnalyticAt ℝ g t) (hf : ∀ j, AnalyticAt ℝ (f j) t) :
    scalarWronskian (fun j x => g x * f j x) t = g t ^ n * scalarWronskian f t := by
  rw [scalarWronskian, multiplicationJetMatrix_mul g f hg hf,
    Matrix.det_mul, multiplicationJetMatrix_det]
  rfl

theorem multiplicationJetMatrix_mul_smooth {n : ℕ} (g : ℝ → ℝ)
    (f : Fin n → ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (t : ℝ) :
    scalarJetMatrix (fun j x => g x * f j x) t =
      multiplicationJetMatrix n g t * scalarJetMatrix f t := by
  ext i j
  rw [Matrix.mul_apply]
  change iteratedDeriv i.val (fun x => g x * f j x) t =
    ∑ k : Fin n, changeJet g id i.val k.val t * iteratedDeriv k.val (f j) t
  rw [Fin.sum_univ_eq_sum_range
    (fun k => changeJet g id i.val k t * iteratedDeriv k (f j) t)]
  have he := smooth_iterated_coordinate_product (g := g) (τ := id)
    hg contDiff_id (hf j) i.val t
  dsimp only [id_eq] at he
  rw [he]
  apply Finset.sum_subset (Finset.range_mono i.isLt)
  intro k _ hk
  have hki : i.val < k := by rw [mem_range] at hk; omega
  rw [changeJet_above _ _ _ _ hki]
  exact zero_mul _

/-- Smooth Wronskian scaling, valid for the cutoff perturbations in §14.4. -/
theorem scalarWronskian_mul_smooth {n : ℕ} (g : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (t : ℝ) :
    scalarWronskian (fun j x => g x * f j x) t = g t ^ n * scalarWronskian f t := by
  rw [scalarWronskian, multiplicationJetMatrix_mul_smooth g f hg hf,
    Matrix.det_mul, multiplicationJetMatrix_det]
  rfl

/-- A full basis of a monic analytic kernel has a nowhere-zero Wronskian.
This follows from the proved initial-jet uniqueness and dimension argument,
without taking an ODE existence or Wronskian theorem as an axiom. -/
theorem kernel_basis_wronskian_ne_zero {d : ℕ} {p : Row} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d)
    (B : Basis (Fin d) ℝ (analyticKernel d p)) :
    scalarWronskian (fun j => (B j).val) t ≠ 0 := by
  have hd : d ≤ Module.finrank ℝ (analyticKernel d p) := by
    rw [Module.finrank_eq_card_basis B]
    simp
  let E : analyticKernel d p ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective (kernelJet d p t)
      ⟨kernelJet_injective hp0 hp hb, kernelJet_surjective_of_finrank hp0 hp hb hd⟩
  have h := (E.isUnit_det B (Pi.basisFun ℝ (Fin d))).ne_zero
  have he : scalarJetMatrix (fun j => (B j).val) t =
      LinearMap.toMatrix B (Pi.basisFun ℝ (Fin d)) E := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  change (scalarJetMatrix (fun j => (B j).val) t).det ≠ 0
  rw [he]
  exact h

end MixedLoewner.Analytic
