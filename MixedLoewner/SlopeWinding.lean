import MixedLoewner.ShiftedWinding

/-! # Half-plane description of the upper-shifted winding

Using a dehomogenized slope x = y / x₁, a finite root a gives the binary
factor a x₁ − y. The projective root at infinity gives x₁.
Every real root, including infinity, has winding −1 on the upper shift.
-/

noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- In complex coordinates this pair represents twice the linear form `a x − y`. -/
def slopeFactor (a : ℂ) : ℂ × ℂ := (a+I,a-I)

theorem slopeFactor_linear (a z : ℂ) :
    leadingModes (slopeFactor a).1 (slopeFactor a).2 1 z =
      2 * (a * (z.re : ℂ) - (z.im : ℂ)) := by
  apply Complex.ext <;> simp [leadingModes, slopeFactor, Complex.mul_re, Complex.mul_im] <;> ring

theorem slopeFactor_positive_iff (a : ℂ) :
    ‖(slopeFactor a).2‖ < ‖(slopeFactor a).1‖ ↔ 0 < a.im := by
  have h : ‖a+I‖^2 - ‖a-I‖^2 = 4*a.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  change ‖a-I‖ < ‖a+I‖ ↔ _
  constructor
  · intro hh
    nlinarith [sq_lt_sq' (show -‖a+I‖ < ‖a-I‖ by linarith [norm_nonneg (a-I)]) hh]
  · intro ha
    by_contra! hn
    nlinarith [sq_le_sq' (show -‖a-I‖ ≤ ‖a+I‖ by linarith [norm_nonneg (a-I),norm_nonneg (a+I)]) hn]

/-- The factors at infinity are `2x`; the remaining factors are `2(ax−y)`. -/
def slopeFactors (infinity : ℕ) (roots : List ℂ) : List (ℂ × ℂ) :=
  List.replicate infinity (1,1) ++ roots.map slopeFactor

private theorem slopeFinite_nonzero (a : ℂ) : (slopeFactor a).1 ≠ 0 ∨ (slopeFactor a).2 ≠ 0 := by
  by_contra! h
  change a+I=0 ∧ a-I=0 at h
  have hc := congrArg Complex.im h.1
  have hd := congrArg Complex.im h.2
  simp only [Complex.add_im, Complex.sub_im, Complex.I_im, Complex.zero_im] at hc hd
  linarith

private theorem finiteTurns (roots : List ℂ) :
    factorTurns (roots.map slopeFactor) =
      2*((roots.filter (fun a => decide (0 < a.im))).length : ℤ) - roots.length := by
  induction roots with
  | nil => simp [factorTurns]
  | cons a roots ih =>
    change (if ‖(slopeFactor a).2‖ < ‖(slopeFactor a).1‖ then (1:ℤ) else -1) +
      factorTurns (roots.map slopeFactor) = _
    rw [ih]
    by_cases h : 0 < a.im
    · simp [h,(slopeFactor_positive_iff a).mpr h]; omega
    · have hh : ¬ ‖(slopeFactor a).2‖ < ‖(slopeFactor a).1‖ := fun t => h ((slopeFactor_positive_iff a).mp t)
      rw [if_neg hh]
      simp [h]
      omega


private theorem infinityTurns (n : ℕ) (xs : List (ℂ × ℂ)) :
    factorTurns (List.replicate n (1,1) ++ xs) = factorTurns xs - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (if ‖(1:ℂ)‖ < ‖(1:ℂ)‖ then (1:ℤ) else -1) +
      factorTurns (List.replicate n (1,1) ++ xs) = _
    rw [ih]
    simp
    omega

/-- Twice the number of strictly upper roots minus the full homogeneous
degree, with every algebraic multiplicity present in the root list. -/
theorem upper_slope_winding (c : ℂ) (hc : c ≠ 0) (infinity : ℕ) (roots : List ℂ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ =>
      angularExtension c (slopeFactors infinity roots) ((t:ℂ)+s*I))
      (2*((roots.filter (fun a => decide (0 < a.im))).length : ℤ)
        - (infinity + roots.length : ℕ)) := by
  have hx : factorTurns (slopeFactors infinity roots) =
      2*((roots.filter (fun a => decide (0 < a.im))).length : ℤ) - (infinity+roots.length : ℕ) := by
    rw [slopeFactors, infinityTurns, finiteTurns, Nat.cast_add]
    omega
  rw [← hx]
  apply eventually_angularWinding _ hc
  intro v hv
  rcases List.mem_append.mp hv with hi | hi
  · have h : v = (1,1) := List.eq_of_mem_replicate hi
    simp [h]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact slopeFinite_nonzero a

end MixedLoewner.Analytic
