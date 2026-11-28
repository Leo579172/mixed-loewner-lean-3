import MixedLoewner.RegularLeading
import MixedLoewner.HomogeneousCoordinates
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The winding of a regular homogeneous binary form

Homogenize a univariate polynomial in the coordinates (z, conj z).
Factorization over ℂ gives the degree minus the affine degree conjugate
factors, and one real-linear factor per affine root with multiplicity.
The map z ↦ z / conj z covers the unit circle, so regularity of the
form there is exactly what excludes roots on the unit circle.
-/
noncomputable section

open Complex Polynomial Filter Asymptotics
open scoped ComplexConjugate Topology

namespace MixedLoewner.Analytic

/-- The degree-e homogeneous form in (z, conj z) attached to q of degree at most e. -/
def projectiveForm (e : ℕ) (q : Polynomial ℂ) (z : ℂ) : ℂ :=
  (conj z)^e * q.eval (z / conj z)

/-- All linear factors, including the factors at infinity. -/
def projectiveFactors (e : ℕ) (q : Polynomial ℂ) : List (ℂ × ℂ) :=
  List.replicate (e - q.natDegree) (0,1) ++ q.roots.toList.map (fun a => (1,-a))

private theorem length_rootsList (q : Polynomial ℂ) : q.roots.toList.length = q.natDegree := by
  simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm

theorem projectiveFactors_length {e : ℕ} {q : Polynomial ℂ} (he : q.natDegree ≤ e) :
    (projectiveFactors e q).length = e := by
  simp only [projectiveFactors, List.length_append, List.length_replicate, List.length_map,
    length_rootsList, Nat.sub_add_cancel he]

private theorem eval_rootsList (q : Polynomial ℂ) (x : ℂ) :
    q.eval x = q.leadingCoeff * (q.roots.toList.map (fun a => x-a)).prod := by
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits q)]
  conv_lhs => rw [← Multiset.coe_toList q.roots]
  rfl

private theorem conj_mul_ratio (z : ℂ) : conj z * (z / conj z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : conj z ≠ 0 := by simpa using hz
    field_simp

private theorem factoredForm_rootsList (c z : ℂ) (xs : List ℂ) :
    factoredForm c (xs.map fun a => (1,-a)) z =
      c * (conj z)^xs.length * (xs.map (fun a => z / conj z - a)).prod := by
  induction xs with
  | nil => simp [factoredForm]
  | cons a xs ih =>
    simp only [List.map_cons, factoredForm, leadingModes, pow_one, one_mul, neg_mul, ih,
      List.length_cons, List.prod_cons, pow_succ]
    have h := conj_mul_ratio z
    calc
      _ = (conj z * (z / conj z - a)) * (c * (conj z)^xs.length *
          (xs.map (fun b => z / conj z - b)).prod) := by rw [mul_sub, h]; ring
      _ = _ := by ring

private theorem factoredForm_extra (c z : ℂ) (n : ℕ) (xs : List (ℂ × ℂ)) :
    factoredForm c (List.replicate n (0,1) ++ xs) z =
      (conj z)^n * factoredForm c xs z := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, factoredForm, leadingModes, pow_one,
      zero_mul, one_mul, zero_add, ih, pow_succ]
    ring

/-- The factorization is a global equality, also at the origin. -/
theorem projectiveForm_eq_factored {e : ℕ} {q : Polynomial ℂ} (he : q.natDegree ≤ e) :
    projectiveForm e q = factoredForm q.leadingCoeff (projectiveFactors e q) := by
  funext z
  simp only [projectiveForm, projectiveFactors, factoredForm_extra, factoredForm_rootsList,
    length_rootsList, eval_rootsList]
  have hp := pow_add (conj z) (e-q.natDegree) q.natDegree
  rw [Nat.sub_add_cancel he] at hp
  rw [hp]
  ring

/-- Every point of the unit circle is z / conj z for a point z of that same circle. -/
theorem exists_unit_ratio {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z / conj z = a := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hs : ‖z‖^2 = 1 := by rw [← norm_pow, hz, ha]
  have hzn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hc : z * conj z = 1 := by rw [Complex.mul_conj', hzn]; norm_num
  have hne : conj z ≠ 0 := by intro h; simp [h] at hc
  refine ⟨z,hzn, (div_eq_iff hne).mpr ?_⟩
  rw [← hz, sq, mul_assoc, hc, mul_one]

theorem projective_regularFactors {e : ℕ} {q : Polynomial ℂ}
    (hr : ∀ z : ℂ, ‖z‖ = 1 → projectiveForm e q z ≠ 0) :
    RegularFactors (projectiveFactors e q) := by
  classical
  have hq : q ≠ 0 := by
    intro h
    exact hr 1 (by norm_num) (by simp [projectiveForm,h])
  intro v hv
  rcases List.mem_append.mp hv with hinf | hfin
  · have hv' : v = (0,1) := List.eq_of_mem_replicate hinf
    subst v
    simp
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hfin
    simp only [norm_one,norm_neg]
    intro hn
    obtain ⟨z,hz,hqz⟩ := exists_unit_ratio hn.symm
    have hroot : q.eval a = 0 := (Polynomial.mem_roots hq).mp (Multiset.mem_toList.mp ha)
    exact hr z hz (by simp [projectiveForm,hqz,hroot])

/-- Count roots inside the unit disk with their multiplicities. -/
def insideRoots (q : Polynomial ℂ) : ℕ :=
  (q.roots.toList.filter (fun a => decide (‖a‖ < 1))).length

private theorem rootTurns (xs : List ℂ) :
    factorTurns (xs.map (fun a => ((1:ℂ), -a))) =
      2 * ((xs.filter (fun a => decide (‖a‖ < 1))).length : ℤ) - xs.length := by
  induction xs with
  | nil => simp [factorTurns]
  | cons a xs ih =>
    by_cases ha : ‖a‖ < 1 <;> simp [factorTurns, ha, ih] <;> omega

private theorem extraTurns (n : ℕ) (xs : List (ℂ × ℂ)) :
    factorTurns (List.replicate n (0,1) ++ xs) = factorTurns xs - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, factorTurns, norm_one, norm_zero,
      if_neg (by norm_num : ¬ (1:ℝ) < 0), Nat.cast_succ, ih]
    omega

theorem projectiveFactors_turns {e : ℕ} {q : Polynomial ℂ} (he : q.natDegree ≤ e) :
    factorTurns (projectiveFactors e q) = 2 * (insideRoots q : ℤ) - e := by
  rw [projectiveFactors, extraTurns, rootTurns, length_rootsList, Nat.cast_sub he]
  unfold insideRoots
  omega

/-- The exact index of a continuous germ with a nonvanishing homogeneous leading form. -/
theorem index_of_projective_leading {e : ℕ} {q : Polynomial ℂ} (he : q.natDegree ≤ e)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → projectiveForm e q z ≠ 0)
    {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hrem : (fun z => g z - projectiveForm e q z) =o[𝓝 0] (fun z : ℂ => z^e)) :
    HasLocalIndex g (2 * (insideRoots q : ℤ) - e) := by
  have hq : q ≠ 0 := by
    intro h
    exact hr 1 (by norm_num) (by simp [projectiveForm,h])
  rw [← projectiveFactors_turns he]
  apply index_of_regular_factored_leading _ (Polynomial.leadingCoeff_ne_zero.mpr hq) _
    (projective_regularFactors hr) hg
  rwa [← projectiveForm_eq_factored he, projectiveFactors_length he]

/-- An arbitrary regular homogeneous leading output of degree at most operator order
gives the desired one-sided mixed bound. -/
theorem mixed_bound_of_projective_leading (u : ℂ → ℝ) (bs : List ℂ)
    {e : ℕ} {q : Polynomial ℂ} (he : q.natDegree ≤ e) (hed : e ≤ bs.length)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → projectiveForm e q z ≠ 0)
    (hg : ∀ᶠ z in 𝓝 0, ContinuousAt (mixed bs (asComplex u)) z)
    (hrem : (fun z => mixed bs (asComplex u) z - projectiveForm e q z)
      =o[𝓝 0] (fun z : ℂ => z^e)) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k :=
  ⟨_, index_of_projective_leading he hr hg hrem, by omega⟩

/-- In the ordinary x,y coordinates there is no factorization hypothesis and only the
unit circle must be checked. The formula also gives the two-sided |k| ≤ e. -/
theorem index_of_realCoordinate_leading {e : ℕ} {c : ℕ → ℂ}
    (hr : ∀ z : ℂ, ‖z‖ = 1 → realCoordinateForm e c z ≠ 0)
    {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hrem : (fun z => g z - realCoordinateForm e c z) =o[𝓝 0] (fun z : ℂ => z^e)) :
    let k := 2 * (insideRoots (coordinatePolynomial e c) : ℤ) - e
    HasLocalIndex g k ∧ -(e : ℤ) ≤ k ∧ k ≤ (e : ℤ) := by
  dsimp only
  have he := coordinatePolynomial_degree e c
  have hproj : realCoordinateForm e c = projectiveForm e (coordinatePolynomial e c) :=
    funext (realCoordinateForm_eq_projective e c)
  rw [hproj] at hr hrem
  have hb := factorTurns_bounds (projectiveFactors e (coordinatePolynomial e c))
  rw [projectiveFactors_turns he, projectiveFactors_length he] at hb
  exact ⟨index_of_projective_leading he hr hg hrem,hb⟩

end MixedLoewner.Analytic
