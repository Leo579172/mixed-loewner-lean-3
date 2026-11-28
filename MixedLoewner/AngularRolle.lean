import MixedLoewner.AngularCrossings
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Finset.Sort

/-! # Local zero counts by iterated Rolle on an angular interval -/

noncomputable section
open Set Complex
namespace MixedLoewner.Analytic

/-- `n+1` distinct ordered zeros on an interval force a zero of the nth
derivative. Only continuity of the lower ordinary derivatives is required. -/
theorem iteratedRolle {S : Set ℝ} (hS : OrdConnected S) (n : ℕ) (f : ℝ → ℝ)
    (hc : ∀ j < n, ContinuousOn (iteratedDeriv j f) S)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hm : ∀ i, x i ∈ S)
    (hz : ∀ i, f (x i) = 0) : ∃ y ∈ S, iteratedDeriv n f y = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, hm 0, by simpa using hz 0⟩
  | succ n ih =>
    have hfc : ContinuousOn f S := by simpa using hc 0 (Nat.zero_lt_succ _)
    have between (i : Fin (n+1)) : ∃ y ∈ Ioo (x i.castSucc) (x i.succ), deriv f y = 0 :=
      exists_deriv_eq_zero (hx (Fin.castSucc_lt_succ i)) (hfc.mono (hS.out (hm _) (hm _)))
        ((hz _).trans (hz _).symm)
    choose y hy hd using between
    have hyinc : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun i =>
      (hy i.castSucc).2.trans (hy i.succ).1
    have hym i : y i ∈ S := hS.out (hm _) (hm _) ⟨(hy i).1.le, (hy i).2.le⟩
    have hdc (j : ℕ) (hj : j < n) : ContinuousOn (iteratedDeriv j (deriv f)) S := by
      rw [← iteratedDeriv_succ']
      exact hc (j+1) (by omega)
    rw [iteratedDeriv_succ']
    exact ih (deriv f) hdc y hyinc hym hd

/-- A derivative uniformly different from zero bounds the number of distinct
real zeros in the entire interval, with no assumption at the individual roots. -/
theorem angular_zeros_card_le {S : Set ℝ} (hS : OrdConnected S) (n : ℕ) (f : ℝ → ℝ)
    (hc : ∀ j < n, ContinuousOn (iteratedDeriv j f) S)
    (hn : ∀ y ∈ S, iteratedDeriv n f y ≠ 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ S ∧ f x = 0) : s.card ≤ n := by
  by_contra! h
  let pick : Fin (n+1) ↪o ℝ := (Fin.castLEOrderEmb h).trans (s.orderEmbOfFin rfl)
  have hm (i : Fin (n+1)) : pick i ∈ s := s.orderEmbOfFin_mem rfl _
  obtain ⟨y,hy,hyz⟩ := iteratedRolle hS n f hc pick pick.strictMono
    (fun i => (hs _ (hm i)).1) (fun i => (hs _ (hm i)).2)
  exact hn y hy hyz

/-- A covering of the angular zeros by intervals on which specified derivatives
are nonzero bounds the winding by half the sum of their orders. -/
theorem winding_bound_of_rolle_cover {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (hw : circleWinding f r k) (θ : ℝ) (S : ι → Set ℝ) (m : ι → ℕ)
    (hS : ∀ i, OrdConnected (S i))
    (hc : ∀ i j, j < m i → ContinuousOn
      (iteratedDeriv j (fun t => lineProjection θ (f (circleMap 0 r t)))) (S i))
    (hn : ∀ i t, t ∈ S i →
      iteratedDeriv (m i) (fun s => lineProjection θ (f (circleMap 0 r s))) t ≠ 0)
    (hcover : ∀ t ∈ Ico 0 (2*Real.pi), lineProjection θ (f (circleMap 0 r t)) = 0 →
      ∃ i, t ∈ S i) : 2*k.natAbs ≤ ∑ i, m i := by
  classical
  obtain ⟨t,hi,ht⟩ := circleWinding_line_samples hw θ
  let Z := Finset.univ.image t
  let Zs (i : ι) := Z.filter (fun x => x ∈ S i)
  have hZ : Z.card = 2*k.natAbs := by simp [Z, Finset.card_image_of_injective _ hi]
  have hsub : Z ⊆ Finset.univ.biUnion Zs := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hm⟩ := hcover _ (ht j).1 (ht j).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hm⟩⟩
  have hcap i : (Zs i).card ≤ m i := by
    apply angular_zeros_card_le (hS i) (m i) _ (hc i) (hn i)
    intro x hx
    obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hm,(ht j).2⟩
  rw [← hZ]
  exact (Finset.card_mono hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun i _ => hcap i)))

end MixedLoewner.Analytic
