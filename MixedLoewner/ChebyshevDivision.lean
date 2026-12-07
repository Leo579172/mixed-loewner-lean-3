import MixedLoewner.ChebyshevJetSpace
import MixedLoewner.SimpleZeroDivision

/-! Inheritance of the Chebyshev multiplicity bound after dividing a
vanishing subspace by a function with one zero in every period. -/

noncomputable section
open Set Finset
open scoped BigOperators

namespace MixedLoewner.Analytic
open AngularSubresultant

theorem ZeroJet.mul_left {g ρ : ℝ → ℝ} {t : ℝ} {m : ℕ}
    (hg : AnalyticAt ℝ g t) (hρ : AnalyticAt ℝ ρ t) (hz : ZeroJet g t m) :
    ZeroJet (fun x => ρ x * g x) t m := by
  intro j hj
  have he := iterated_coordinate_product (τ := id) hρ analyticAt_id hg j
  simp only [id_eq] at he
  rw [he]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hz i (by have := Finset.mem_range.mp hi; omega), mul_zero]

theorem ZeroJet.mul_left_zero {g ρ : ℝ → ℝ} {t : ℝ} {m : ℕ}
    (hg : AnalyticAt ℝ g t) (hρ : AnalyticAt ℝ ρ t)
    (hρz : ρ t = 0) (hz : ZeroJet g t m) :
    ZeroJet (fun x => ρ x * g x) t (m+1) := by
  intro j hj
  have he := iterated_coordinate_product (τ := id) hρ analyticAt_id hg j
  simp only [id_eq] at he
  rw [he]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases him : i < m
  · rw [hz i him, mul_zero]
  · have hij : i = j := by have := Finset.mem_range.mp hi; omega
    subst i
    rw [changeJet_diag, hρz, zero_mul, zero_mul]

private theorem sum_insert_increment (S : Finset ℝ) (p : ℝ) (m : ℝ → ℕ) :
    (∑ t ∈ insert p S, if t=p then (if p∈S then m p else 0)+1 else m t) =
      (∑ t ∈ S, m t)+1 := by
  classical
  by_cases hp : p ∈ S
  · rw [Finset.insert_eq_of_mem hp]
    have he (t : ℝ) :
        (if t=p then (if p∈S then m p else 0)+1 else m t) =
          m t + if t=p then 1 else 0 := by
      by_cases ht : t = p <;> simp [hp, ht]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp [hp]
  · have he : (∑ t ∈ S, if t=p then (if p∈S then m p else 0)+1 else m t) =
        ∑ t ∈ S, m t := by
      apply Finset.sum_congr rfl
      intro t ht
      have htp : t ≠ p := fun h => hp (h ▸ ht)
      rw [if_neg htp]
    rw [Finset.sum_insert hp, he]
    simp [hp, Nat.add_comm]

/-- Dividing removes one forced zero from every period. The lift is an
actual injective linear map given pointwise by multiplication by `ρ`.
The conclusion is the full multiplicity Chebyshev condition on the quotient
space, not just a distinct-zero bound. -/
theorem chebyshev_bound_divide (E F : Submodule ℝ (ℝ → ℝ))
    (hF : ∀ g : F, ∀ t, AnalyticAt ℝ g.val t) {k : ℕ} (hk : 0 < k)
    {T : ℝ} (hbound : ChebyshevJetBound E (k+1) T)
    (ρ : ℝ → ℝ) (hρ : ∀ t, AnalyticAt ℝ ρ t)
    (hρzero : ∀ a : ℝ, ∃ p ∈ Ico a (a+T), ρ p = 0)
    (L : F →ₗ[ℝ] E) (hL : Function.Injective L)
    (hfactor : ∀ g : F, ∀ t, (L g).val t = ρ t * g.val t) :
    ChebyshevJetBound F k T := by
  classical
  intro g hg a S m hS hz
  obtain ⟨p, hp, hρp⟩ := hρzero a
  let w (t : ℝ) := if t=p then (if p∈S then m p else 0)+1 else m t
  have hLn : L g ≠ 0 := fun he => hg (hL (he.trans (map_zero L).symm))
  have hprod : (L g).val = fun t => ρ t * g.val t := funext (hfactor g)
  have hloc : ∀ t ∈ insert p S, ZeroJet (L g).val t (w t) := by
    intro t ht
    rw [hprod]
    by_cases htp : t = p
    · subst t
      dsimp [w]
      rw [if_pos rfl]
      apply ZeroJet.mul_left_zero (hF g p) (hρ p) hρp
      by_cases hps : p ∈ S
      · simpa [hps] using hz p hps
      · simp only [if_neg hps]
        intro j hj
        omega
    · have htS : t ∈ S := (Finset.mem_insert.mp ht).resolve_left htp
      change ZeroJet (fun t => ρ t * g.val t) t (if t=p then _ else m t)
      rw [if_neg htp]
      exact ZeroJet.mul_left (hF g t) (hρ t) (hz t htS)
  have hb := hbound (L g) hLn a (insert p S) w
    (fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hp
      · exact hS t ht) hloc
  rw [show (∑ t ∈ insert p S, w t) = (∑ t ∈ S, m t)+1 from
    sum_insert_increment S p m] at hb
  omega

end MixedLoewner.Analytic
