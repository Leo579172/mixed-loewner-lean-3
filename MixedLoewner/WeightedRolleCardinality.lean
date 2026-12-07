import MixedLoewner.RelativeRolle
import MixedLoewner.EffectiveMultiplicityBound

/-!
# Extracting weighted bounds from the constructed smooth perturbation

These final counting lemmas apply the proved relative Rolle theorem to an
actual smooth perturbation. The perturbation and its exact zero controls
are constructed in the local and global gluing modules; this file performs
only the finite-set containment and integer comparison at the end.
-/

noncomputable section
open Set Finset
open scoped BigOperators ContDiff

namespace MixedLoewner.Analytic
open AngularSubresultant Crossings

theorem relative_rolle_card_le (k : ℕ) (hk : 0 < k)
    (E : Submodule ℝ (ℝ → ℝ)) (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t)
    (T : ℝ) (hT : 0 < T) (hbound : ChebyshevJetBound E k T)
    (hmono : ∀ f : E, ∀ t, f.val (t+T) = (-1:ℝ)^(k-1)*f.val t)
    (B : Basis (Fin k) ℝ E) (p : Row) (hp0 : p 0 = 1) (hpb : Bounded p k)
    (hp : ∀ t, RegularAt p t) (hpp : ∀ j, Function.Periodic (p j) T)
    (hker : ∀ f : E, applyRow k p f.val = 0)
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hvp : ∀ t, v (t+T) = (-1:ℝ)^(k-1)*v t)
    (a : ℝ) (S H : Finset ℝ)
    (hS : ∀ t ∈ S, t ∈ Ico a (a+T) ∧ v t = 0 ∧ deriv v t ≠ 0)
    (hH : ∀ t ∈ Ico a (a+T), applyRow k p v t = 0 → t ∈ H) :
    S.card ≤ H.card := by
  obtain ⟨Q, hQcard, hQ⟩ := relative_rolle_samples k hk E hE T hT hbound hmono
    B p hp0 hpb hp hpp hker v hv hvp a S hS
  rw [← hQcard]
  exact Finset.card_mono (fun t ht => hH t (hQ t ht).1 (hQ t ht).2)

/-- Once the local perturbations have supplied the required number of
simple input zeros and the stated upper bound on all output zeros, the
weighted inequality follows directly from the genuine relative theorem. -/
theorem relative_weighted_bound_of_smoothing (N k : ℕ) (hk : 0 < k)
    (E : Submodule ℝ (ℝ → ℝ)) (hE : ∀ f : E, ∀ t, AnalyticAt ℝ f.val t)
    (T : ℝ) (hT : 0 < T) (hbound : ChebyshevJetBound E k T)
    (hmono : ∀ f : E, ∀ t, f.val (t+T) = (-1:ℝ)^(k-1)*f.val t)
    (B : Basis (Fin k) ℝ E) (p : Row) (hp0 : p 0 = 1) (hpb : Bounded p k)
    (hp : ∀ t, RegularAt p t) (hpp : ∀ j, Function.Periodic (p j) T)
    (hker : ∀ f : E, applyRow k p f.val = 0)
    (g h v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hvp : ∀ t, v (t+T) = (-1:ℝ)^(k-1)*v t)
    (a : ℝ) (G H S Q : Finset ℝ)
    (hS : ∀ t ∈ S, t ∈ Ico a (a+T) ∧ v t = 0 ∧ deriv v t ≠ 0)
    (hQ : ∀ t ∈ Ico a (a+T), applyRow k p v t = 0 → t ∈ Q)
    (hinput : (S.card : ℤ) = ∑ t ∈ G, tangentCredit (N+k) (scalarData g t).1)
    (houtput : (Q.card : ℤ) ≤ ∑ t ∈ H, tangentCredit N (scalarData h t).1) :
    (∑ t ∈ G, tangentCredit (N+k) (scalarData g t).1) ≤
      ∑ t ∈ H, tangentCredit N (scalarData h t).1 := by
  have hc := relative_rolle_card_le k hk E hE T hT hbound hmono B p hp0 hpb hp hpp hker
    v hv hvp a S Q hS hQ
  have hc' : (S.card : ℤ) ≤ Q.card := by exact_mod_cast hc
  rw [← hinput]
  exact hc'.trans houtput

end MixedLoewner.Analytic
