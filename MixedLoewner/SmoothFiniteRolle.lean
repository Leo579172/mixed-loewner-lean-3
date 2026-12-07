import MixedLoewner.RolleGapDisjoint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Finite Rolle counting on a real interval. A nonvanishing m-th
ordinary derivative bounds the number of distinct zeros by m. -/
noncomputable section
open Set Finset
open scoped ContDiff
namespace MixedLoewner.Analytic

/-- A finite sample of zeros survives k differentiations with loss at most k. -/
theorem smooth_iterated_rolle_samples {a b : ℝ} (f : ℝ→ℝ)
    (hf : ContDiff ℝ ∞ f) (S : Finset ℝ)
    (zeros : ∀x∈S, x∈Icc a b ∧ f x=0) (k : ℕ) (hk : k≤S.card) :
    ∃T : Finset ℝ, T.card=S.card-k ∧
      ∀x∈T, x∈Icc a b ∧ iteratedDeriv k f x=0 := by
  induction k generalizing f S with
  | zero => exact ⟨S,by simp,by simpa using zeros⟩
  | succ k ih =>
    obtain ⟨Q,hcard,_,hz⟩ := finite_rolle_samples_disjoint f (S.card-1)
      hf.continuous.continuousOn S (by omega) zeros
    obtain ⟨T,hT,hzeros⟩ := ih (deriv f) (contDiff_infty_iff_deriv.mp hf).2 Q
      (fun x hx => ⟨Ioo_subset_Icc_self (hz x hx).1,(hz x hx).2⟩) (by omega)
    refine ⟨T,by omega,?_⟩
    simpa only [iteratedDeriv_succ'] using hzeros

/-- Nonvanishing of the m-th derivative gives the sharp distinct-root bound. -/
theorem smooth_zero_sample_card_le {a b : ℝ} (f : ℝ→ℝ)
    (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (top : ∀x∈Icc a b, iteratedDeriv m f x≠0)
    (S : Finset ℝ) (zeros : ∀x∈S,x∈Icc a b ∧ f x=0) : S.card≤m := by
  by_contra h
  obtain ⟨T,hcard,hzeros⟩ := smooth_iterated_rolle_samples f hf S zeros m (by omega)
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hn
  exact top x (hzeros x hx).1 (hzeros x hx).2

/-- A full-sized simple sample exhausts all zeros of the interval. -/
theorem smooth_zero_sample_complete {a b : ℝ} (f : ℝ→ℝ)
    (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (top : ∀x∈Icc a b, iteratedDeriv m f x≠0)
    (S : Finset ℝ) (card : S.card=m)
    (zeros : ∀x∈S,x∈Icc a b ∧ f x=0) :
    ∀x, x∈S ↔ x∈Icc a b ∧ f x=0 := by
  intro x
  refine ⟨zeros x,?_⟩
  intro hx
  by_contra hn
  have upper := smooth_zero_sample_card_le f hf m top (insert x S)
    (fun y hy => by rcases Finset.mem_insert.mp hy with rfl|hy; exact hx; exact zeros y hy)
  rw [Finset.card_insert_of_not_mem hn,card] at upper
  omega

end MixedLoewner.Analytic
