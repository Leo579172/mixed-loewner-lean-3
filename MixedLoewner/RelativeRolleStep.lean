import MixedLoewner.CyclicRolle
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The distinguished-ray step in relative Rolle

These are the scalar counting consequences of the two Wronskian identities
in Proposition 14.1. They include the potentially lost zero at the
distinguished ray. The hypotheses are explicit identities between ordinary
functions, not a zero-counting assumption.
-/

noncomputable section
open Set

namespace MixedLoewner.Analytic

/-- After the common vanishing factor in the differentiated Wronskian identity
is cancelled away from the distinguished ray, continuity gives the missing
output zero at that ray. Only first derivatives of the reduced scalar factors
are needed. -/
theorem relative_rolle_distinguished_zero (k : ℕ) (ρ b c h out : ℝ → ℝ)
    {a T : ℝ} (hT : 0 < T)
    (hρ : Differentiable ℝ ρ) (hb : Differentiable ℝ b)
    (hh : Differentiable ℝ h)
    (hdρ : Continuous (deriv ρ)) (hdb : Continuous (deriv b))
    (hdh : Continuous (deriv h)) (hc : Continuous c) (hout : Continuous out)
    (hρa : ρ a = 0) (hha : h a = 0) (hca : c a ≠ 0)
    (hρne : ∀ t ∈ Ioo a (a + T), ρ t ≠ 0)
    (hid : ∀ t ∈ Ioo a (a + T),
      deriv (fun x => ρ x ^ (k + 1) * b x * h x) t =
        ρ t ^ k * (c t * out t)) : out a = 0 := by
  let g (t : ℝ) := ((k + 1 : ℕ) : ℝ) * deriv ρ t * b t * h t +
    ρ t * (deriv b t * h t + b t * deriv h t)
  have hg : Continuous g :=
    (((continuous_const.mul hdρ).mul hb.continuous).mul hh.continuous).add
      (hρ.continuous.mul ((hdb.mul hh.continuous).add (hb.continuous.mul hdh)))
  have he : EqOn (fun t => c t * out t) g (Ioo a (a + T)) := by
    intro t ht
    have hder := (((hρ t).hasDerivAt.pow (k + 1)).mul (hb t).hasDerivAt).mul
      (hh t).hasDerivAt
    have hexp : deriv (fun x => ρ x ^ (k + 1) * b x * h x) t = ρ t ^ k * g t := by
      rw [hder.deriv]
      simp only [Nat.add_sub_cancel]
      dsimp [g]
      ring
    exact mul_left_cancel₀ (pow_ne_zero k (hρne t ht)) ((hid t ht).symm.trans hexp)
  have ham : a ∈ closure (Ioo a (a + T)) := by
    rw [closure_Ioo (by linarith : a ≠ a + T)]
    exact ⟨le_rfl, by linarith⟩
  have heq := he.closure (hc.mul hout) hg ham
  have hz : c a * out a = 0 := by simpa [g, hρa, hha] using heq
  exact (mul_eq_zero.mp hz).resolve_left hca

/-- The induction step's scalar zero count. A finite sample of `r` reduced
zeros gives `r+1` output zeros in the half-open period. The proof separates
whether the distinguished ray belongs to the sample, and recovers that ray
as an output zero in the latter case. -/
theorem relative_rolle_step_samples (k : ℕ) (ρ b c h out : ℝ → ℝ)
    {a T : ℝ} (hT : 0 < T)
    (hρ : Differentiable ℝ ρ) (hb : Differentiable ℝ b)
    (hh : Differentiable ℝ h)
    (hdρ : Continuous (deriv ρ)) (hdb : Continuous (deriv b))
    (hdh : Continuous (deriv h)) (hc : Continuous c) (hout : Continuous out)
    (hρa : ρ a = 0) (hcne : ∀ t ∈ Ico a (a + T), c t ≠ 0)
    (hρne : ∀ t ∈ Ioo a (a + T), ρ t ≠ 0)
    (hperiod : ρ (a + T) ^ (k + 1) * b (a + T) * h (a + T) =
      ρ a ^ (k + 1) * b a * h a)
    (hid : ∀ t ∈ Ioo a (a + T),
      deriv (fun x => ρ x ^ (k + 1) * b x * h x) t =
        ρ t ^ k * (c t * out t))
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ico a (a + T) ∧ h t = 0) :
    ∃ q : Finset ℝ, q.card = s.card + 1 ∧
      ∀ t ∈ q, t ∈ Ico a (a + T) ∧ out t = 0 := by
  classical
  let F (t : ℝ) := ρ t ^ (k + 1) * b t * h t
  have hFa : F a = 0 := by simp [F, hρa]
  have hFc : Continuous F := ((hρ.continuous.pow (k + 1)).mul hb.continuous).mul hh.continuous
  have hain : a ∈ Ico a (a + T) := ⟨le_rfl, by linarith⟩
  have hsz : ∀ t ∈ insert a s, t ∈ Ico a (a + T) ∧ F t = 0 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hain, hFa⟩
    · exact ⟨(hs t ht).1, by simp [F, (hs t ht).2]⟩
  obtain ⟨q, hq, hqz⟩ := cyclic_rolle_samples F hFc.continuousOn hperiod
    (insert a s) (Finset.mem_insert_self _ _) hsz
  have hqout (t : ℝ) (ht : t ∈ q) : t ∈ Ico a (a + T) ∧ out t = 0 := by
    have hm : t ∈ Ico a (a + T) := ⟨(hqz t ht).1.1.le, (hqz t ht).1.2⟩
    refine ⟨hm, ?_⟩
    have hz := (hid t (hqz t ht).1).symm.trans (hqz t ht).2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (pow_ne_zero k (hρne t (hqz t ht).1)))).resolve_left (hcne t hm)
  by_cases ha : a ∈ s
  · have hqa : a ∉ q := fun ht => (lt_irrefl _ (hqz a ht).1.1)
    have houta := relative_rolle_distinguished_zero k ρ b c h out hT hρ hb hh
      hdρ hdb hdh hc hout hρa (hs a ha).2 (hcne a hain) hρne hid
    refine ⟨insert a q, ?_, ?_⟩
    · rw [Finset.card_insert_of_not_mem hqa, hq, Finset.insert_eq_of_mem ha]
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hain, houta⟩
      · exact hqout t ht
  · refine ⟨q, ?_, hqout⟩
    rw [hq, Finset.card_insert_of_not_mem ha]

end MixedLoewner.Analytic
