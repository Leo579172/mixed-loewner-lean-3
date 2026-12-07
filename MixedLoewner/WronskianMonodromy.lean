import MixedLoewner.WronskianOperator
import MixedLoewner.ProjectiveSine

/-! Monodromy of the actual Wronskians and their coefficient rows. -/

noncomputable section
open Matrix

namespace MixedLoewner.Analytic

theorem signed_shift_iteratedDeriv (f : ℝ → ℝ) (T σ : ℝ)
    (hf : ∀ t, f (t+T) = σ*f t) (m : ℕ) (t : ℝ) :
    iteratedDeriv m f (t+T) = σ*iteratedDeriv m f t := by
  induction m generalizing t with
  | zero => exact hf t
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact signed_shift_deriv (iteratedDeriv m f) T σ ih t

theorem scalarWronskian_monodromy {n : ℕ} (f : Fin n → ℝ → ℝ) (T σ : ℝ)
    (hf : ∀ j t, f j (t+T) = σ*f j t) (t : ℝ) :
    scalarWronskian f (t+T) = σ^n * scalarWronskian f t := by
  have he : scalarJetMatrix f (t+T) = σ • scalarJetMatrix f t := by
    ext i j
    exact signed_shift_iteratedDeriv (f j) T σ (hf j) i.val t
  rw [scalarWronskian, he, Matrix.det_smul]
  simp [scalarWronskian]

theorem wronskianMinor_monodromy {n : ℕ} (f : Fin n → ℝ → ℝ) (T σ : ℝ)
    (hf : ∀ j t, f j (t+T) = σ*f j t) (i : Fin (n+1)) (t : ℝ) :
    (wronskianMinor f i (t+T)).det = σ^n * (wronskianMinor f i t).det := by
  have he : wronskianMinor f i (t+T) = σ • wronskianMinor f i t := by
    ext r j
    exact signed_shift_iteratedDeriv (f j) T σ (hf j) (i.succAbove r).val t
  rw [he, Matrix.det_smul]
  simp

/-- Common nonzero monodromy cancels from every cofactor quotient. -/
theorem wronskianRow_periodic {n : ℕ} (f : Fin n → ℝ → ℝ) (T σ : ℝ)
    (hσ : σ ≠ 0) (hf : ∀ j t, f j (t+T) = σ*f j t) (j : ℕ) :
    Function.Periodic (wronskianRow f j) T := by
  intro t
  simp only [wronskianRow]
  split_ifs
  · rw [wronskianCoefficient, wronskianCoefficient,
      scalarWronskian_monodromy f T σ hf,
      wronskianMinor_monodromy f T σ hf]
    rw [← mul_assoc, mul_comm _ (σ^n), mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero n hσ)]
  · rfl

/-- The Wronskian ratio used in cyclic Rolle is genuinely periodic even
when the individual kernel functions and input are antiperiodic. -/
theorem wronskian_ratio_periodic {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (φ v : ℝ → ℝ) (T σ : ℝ) (hσ : σ ≠ 0)
    (hψ : ∀ j t, ψ j (t+T) = σ*ψ j t)
    (hφ : ∀ t, φ (t+T) = σ*φ t) (hv : ∀ t, v (t+T) = σ*v t) :
    Function.Periodic (fun t => scalarWronskian (Fin.snoc ψ v) t /
      scalarWronskian (Fin.snoc ψ φ) t) T := by
  have hm (u : ℝ → ℝ) (hu : ∀ t, u (t+T) = σ*u t) :
      ∀ j t, (Fin.snoc ψ u : Fin (n+1) → ℝ → ℝ) j (t+T) =
        σ*(Fin.snoc ψ u : Fin (n+1) → ℝ → ℝ) j t := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hu
    · simpa using hψ i
  intro t
  dsimp only
  rw [scalarWronskian_monodromy _ T σ (hm v hv),
    scalarWronskian_monodromy _ T σ (hm φ hφ),
    mul_div_mul_left _ _ (pow_ne_zero (n+1) hσ)]

end MixedLoewner.Analytic
