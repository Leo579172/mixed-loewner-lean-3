import MixedLoewner.Perturbation

/-! # Real bivariate polynomial representation of Taylor truncations

Expanding a real multilinear map in the two real coordinate directions
gives one term per subset of the argument slots. Summing these expansions
represents every Taylor truncation in the polynomial-input convention. -/

noncomputable section
open Complex
open scoped BigOperators
namespace MixedLoewner.Analytic

/-- Real and imaginary coordinate monomials for a diagonal multilinear term. -/
def diagonalTerms {n : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) :
    List (ℝ × ℕ × ℕ) :=
  (Finset.univ : Finset (Finset (Fin n))).toList.map (fun s =>
    (P (s.piecewise (fun _ => 1) (fun _ => I)), s.card, (Finset.univ \ s).card))

theorem polynomialInput_diagonalTerms {n : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ)
    (z : ℂ) : polynomialInput (diagonalTerms P) z = P (fun _ => z) := by
  classical
  let x : Fin n → ℂ := fun _ => z.re • (1 : ℂ)
  let y : Fin n → ℂ := fun _ => z.im • I
  have hxy : (fun _ : Fin n => z) = x + y := by
    funext i
    simp [x, y, Complex.real_smul]
  rw [hxy, P.map_add_univ]
  simp only [polynomialInput, diagonalTerms, List.map_map, Finset.sum_map_toList,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro s _
  let b : Fin n → ℂ := s.piecewise (fun _ => 1) (fun _ => I)
  let c : Fin n → ℝ := s.piecewise (fun _ => z.re) (fun _ => z.im)
  have hm : s.piecewise x y = fun i => c i • b i := by
    funext i
    by_cases hi : i ∈ s <;> simp [x, y, c, b, Finset.piecewise, hi]
  rw [hm, P.map_smul_univ, smul_eq_mul]
  have hc : (∏ i, c i) = z.re ^ s.card * z.im ^ (Finset.univ \ s).card := by
    simp [c, Finset.prod_piecewise]
  rw [hc]
  change P b * _ * _ = _ * P b
  ring

/-- The truncation through degrees strictly below `L` is a finite sum of
real bivariate monomials. -/
theorem exists_polynomialInput_partialSum (p : FormalMultilinearSeries ℝ ℂ ℝ) (L : ℕ) :
    ∃ terms, polynomialInput terms = p.partialSum L := by
  induction L with
  | zero =>
    exact ⟨[], by funext z; simp [polynomialInput, FormalMultilinearSeries.partialSum]⟩
  | succ L ih =>
    obtain ⟨terms, ht⟩ := ih
    refine ⟨terms ++ diagonalTerms (p L), ?_⟩
    funext z
    have hadd : polynomialInput (terms ++ diagonalTerms (p L)) z =
        polynomialInput terms z + polynomialInput (diagonalTerms (p L)) z := by
      simp [polynomialInput]
    rw [hadd, ht, polynomialInput_diagonalTerms]
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]

end MixedLoewner.Analytic
