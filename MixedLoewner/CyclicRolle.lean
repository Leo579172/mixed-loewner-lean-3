import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Finset.Sort

/-!
# Cyclic Rolle counting

The cyclic part of Proposition 14.1 of the updated paper.  The formulation uses
arbitrary finite samples of zeros, so it does not assume that the full zero set
of the derivative is finite.  Every resulting derivative zero lies strictly
inside the chosen period; this is essential at the distinguished ray in the
Wronskian induction.
-/

noncomputable section
open Set

namespace MixedLoewner.Analytic

/-- Rolle's theorem in each successive gap of a strictly ordered zero sample.
The resulting derivative zeros are themselves strictly ordered. -/
theorem ordered_rolle_samples (n : ℕ) (f : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hc : ∀ i : Fin n, ContinuousOn f (Icc (x i.castSucc) (x i.succ)))
    (hz : ∀ i, f (x i) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      ∀ i, y i ∈ Ioo (x i.castSucc) (x i.succ) ∧ deriv f (y i) = 0 := by
  have hgap (i : Fin n) :
      ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 :=
    exists_deriv_eq_zero (hx (Fin.castSucc_lt_succ i)) (hc i)
      ((hz _).trans (hz _).symm)
  choose y hy hd using hgap
  refine ⟨y, ?_, fun i => ⟨hy i, hd i⟩⟩
  intro i j hij
  have hidx : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  exact (hy i).2.trans_le ((hx.monotone hidx).trans (hy j).1.le)

/-- A finite set of `n+1` zeros in a closed interval gives `n` distinct
derivative zeros in its interior. -/
theorem finite_rolle_samples (f : ℝ → ℝ) {a b : ℝ} (n : ℕ)
    (hc : ContinuousOn f (Icc a b)) (s : Finset ℝ)
    (hcard : s.card = n + 1)
    (hs : ∀ x ∈ s, x ∈ Icc a b ∧ f x = 0) :
    ∃ q : Finset ℝ, q.card = n ∧
      ∀ y ∈ q, y ∈ Ioo a b ∧ deriv f y = 0 := by
  classical
  let x : Fin (n + 1) ↪o ℝ := s.orderEmbOfFin hcard
  have hm (i : Fin (n + 1)) : x i ∈ s := s.orderEmbOfFin_mem hcard i
  have hx (i : Fin (n + 1)) : x i ∈ Icc a b := (hs _ (hm i)).1
  obtain ⟨y, hy, hyz⟩ := ordered_rolle_samples n f x x.strictMono
    (fun i => hc.mono (Icc_subset_Icc (hx _).1 (hx _).2))
    (fun i => (hs _ (hm i)).2)
  refine ⟨Finset.univ.image y, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hy.injective]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨(hx _).1.trans_lt (hyz i).1.1,
      (hyz i).1.2.trans_le (hx _).2⟩, (hyz i).2⟩

/-- Cyclic Rolle, with a prescribed zero at the endpoint of a period.
No derivative zero supplied by this theorem lies at that endpoint. -/
theorem cyclic_rolle_samples (f : ℝ → ℝ) {a T : ℝ}
    (hc : ContinuousOn f (Icc a (a + T)))
    (hperiod : f (a + T) = f a) (s : Finset ℝ) (ha : a ∈ s)
    (hs : ∀ x ∈ s, x ∈ Ico a (a + T) ∧ f x = 0) :
    ∃ q : Finset ℝ, q.card = s.card ∧
      ∀ y ∈ q, y ∈ Ioo a (a + T) ∧ deriv f y = 0 := by
  classical
  have hnot : a + T ∉ s := fun h => (lt_irrefl _ ((hs _ h).1.2))
  apply finite_rolle_samples f s.card hc (insert (a + T) s)
  · simp [hnot]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨⟨(hs _ ha).1.1.trans (hs _ ha).1.2.le, le_rfl⟩,
        hperiod.trans (hs _ ha).2⟩
    · exact ⟨⟨(hs _ hx).1.1, (hs _ hx).1.2.le⟩, (hs _ hx).2⟩

/-- Division by a nowhere-zero solution converts a first-order equation into
an ordinary derivative. This is the gauge identity used in the base case of
the paper's relative Rolle induction. -/
theorem first_order_gauge_identity (v φ c : ℝ → ℝ) (t : ℝ)
    (hv : DifferentiableAt ℝ v t) (hφ : DifferentiableAt ℝ φ t)
    (hn : φ t ≠ 0) (hker : deriv φ t + c t * φ t = 0) :
    deriv v t + c t * v t = φ t * deriv (fun x => v x / φ x) t := by
  have he : deriv φ t = -(c t * φ t) := by linarith
  rw [deriv_div hv hφ hn, he]
  field_simp
  ring

/-- The full first-order case of relative cyclic Rolle. A nowhere-zero
periodic kernel solution guarantees that the output has at least as many
distinct zeros as any finite sample of input zeros. Simplicity of the input
zeros is unnecessary for this base case. -/
theorem first_order_relative_rolle (v φ c : ℝ → ℝ) {a T : ℝ}
    (hv : Differentiable ℝ v) (hφ : Differentiable ℝ φ)
    (hn : ∀ t, φ t ≠ 0)
    (hker : ∀ t, deriv φ t + c t * φ t = 0)
    (hvperiod : v (a + T) = v a) (hφperiod : φ (a + T) = φ a)
    (s : Finset ℝ) (ha : a ∈ s)
    (hs : ∀ x ∈ s, x ∈ Ico a (a + T) ∧ v x = 0) :
    ∃ q : Finset ℝ, q.card = s.card ∧
      ∀ y ∈ q, y ∈ Ioo a (a + T) ∧ deriv v y + c y * v y = 0 := by
  obtain ⟨q, hq, hqz⟩ := cyclic_rolle_samples (fun t => v t / φ t)
    (hv.continuous.continuousOn.div hφ.continuous.continuousOn (fun t _ => hn t))
    (by dsimp only; rw [hvperiod, hφperiod]) s ha
    (fun t ht => ⟨(hs t ht).1, by dsimp only; rw [(hs t ht).2, zero_div]⟩)
  refine ⟨q, hq, fun t ht => ⟨(hqz t ht).1, ?_⟩⟩
  rw [first_order_gauge_identity v φ c t (hv t) (hφ t) (hn t) (hker t),
    (hqz t ht).2, mul_zero]

end MixedLoewner.Analytic
