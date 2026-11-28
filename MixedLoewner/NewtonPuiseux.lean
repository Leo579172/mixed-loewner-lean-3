import MixedLoewner.RamifiedFactorization
import MixedLoewner.NewtonStep
import MixedLoewner.AnalyticFactorSplit

/-! # Convergent Newton–Puiseux factorization for monic polynomial families

For a monic polynomial of degree n whose complex coefficients are holomorphic
germs in one parameter, a single ramification t ↦ t^E makes all n roots
holomorphic in t, with multiplicity. The proof is by strong induction on
degree. After centering, a normalized nontrivial Newton face splits into two
coprime lower-degree factors; the coefficient implicit-function theorem lifts
the split. The two recursive ramifications are combined and the translation
and scaling are reversed.
-/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace MixedLoewner.NewtonPuiseux
open RamifiedFactorization

theorem monic_has_roots (n : ℕ) (f : ℂ → ℂ[X])
    (hm : ∀ t, (f t).Monic) (hd : ∀ t, (f t).natDegree = n)
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0) : HasRoots f n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      apply roots_germ_congr _ (roots_monomial 0)
      exact Eventually.of_forall fun t => by
        simpa using (hm t).natDegree_eq_zero_iff_eq_one.mp (hd t)
    have hnpos := Nat.pos_of_ne_zero hn
    let F := NewtonCentering.centered n f
    have hmF (t : ℂ) : (F t).Monic := NewtonCentering.centered_monic n (hm t)
    have hdF (t : ℂ) : (F t).natDegree = n := (NewtonCentering.centered_degree f t n).trans (hd t)
    have haF (i : ℕ) : AnalyticAt ℂ (fun t => (F t).coeff i) 0 :=
      NewtonCentering.centered_coeff_analytic n ha (Eventually.of_forall fun t => (hd t).le) i
    have hcF (t : ℂ) : (F t).nextCoeff = 0 := NewtonCentering.shifted_nextCoeff hnpos (hm t) (hd t)
    apply roots_unshift ha
    rcases NewtonNormalization.newton_step n hnpos F hmF hdF haF hcF with hmono | hstep
    · exact roots_germ_congr hmono (roots_monomial n)
    obtain ⟨E,s,hE,g,hgm,hgd,hga,hgc,hgn,hscale⟩ := hstep
    have hgn' : g 0 ≠ X^(g 0).natDegree := by simpa only [hgd 0] using hgn
    obtain ⟨P,Q,hP,hQ,hcop,_,_,hPn,hQn,hfac⟩ := NewtonCentering.centered_fiber_split
      (hgm 0) (by simpa only [hgd 0] using hnpos) hgc hgn'
    obtain ⟨g₁,g₂,_,_,hm₁,hm₂,hd₁,hd₂,ha₁,ha₂,hprod⟩ :=
      AnalyticFactorSplit.split_family g n hgm hgd hga P Q hP hQ hcop hfac
    have hs₁ := ih P.natDegree (hgd 0 ▸ hPn) g₁ hm₁ hd₁ ha₁
    have hs₂ := ih Q.natDegree (hgd 0 ▸ hQn) g₂ hm₂ hd₂ ha₂
    have heq : P.natDegree + Q.natDegree = n := by
      rw [← natDegree_mul hP.ne_zero hQ.ne_zero, ← hfac, hgd]
    exact roots_unscale hE hscale (heq ▸ roots_mul hprod hs₁ hs₂)

/-- A complete factorization into convergent, possibly repeated holomorphic
branches on one full neighborhood including t=0. The degree fixes the exact
length of the list. -/
theorem convergent_puiseux_factorization (n : ℕ) (f : ℂ → ℂ[X])
    (hm : ∀ t, (f t).Monic) (hd : ∀ t, (f t).natDegree = n)
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = n ∧
      (∀ a ∈ hs, AnalyticAt ℂ a 0) ∧
      ∀ᶠ t in 𝓝 0, f (t^E) = (hs.map (fun h => X-C (h t))).prod :=
  roots_on_full_neighborhood ha (fun t => (hd t).le) (monic_has_roots n f hm hd ha)

end MixedLoewner.NewtonPuiseux
