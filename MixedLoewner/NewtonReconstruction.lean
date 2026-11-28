import MixedLoewner.NewtonPuiseux
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-! Recover holomorphic coefficients and convergent ramified branches from
the first m power sums of a varying multiset of m roots. No continuous
enumeration of that multiset is assumed. -/
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.NewtonReconstruction

def moment (s : Multiset ℂ) (n : ℕ) : ℂ := (s.map (· ^ n)).sum

private theorem newton (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * s.esymm k = (-1 : ℂ)^(k+1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1 : ℂ)^a.1 * s.esymm a.1 * moment s a.2 := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  let v : Fin l.length → ℂ := l.get
  have hlist : Finset.univ.val.map v = (l : Multiset ℂ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have hps (i : ℕ) : MvPolynomial.aeval v (MvPolynomial.psum (Fin l.length) ℂ i) =
      moment (l : Multiset ℂ) i := by
    rw [←hlist]
    simp only [MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X,moment,Multiset.map_map]
    rfl
  have rel := congrArg (MvPolynomial.aeval v : MvPolynomial (Fin l.length) ℂ →ₐ[ℂ] ℂ)
    (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℂ k)
  simpa only [map_mul,map_neg,map_one,map_pow,map_natCast,map_sum,hps,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,hlist] using rel

theorem esymm_analytic {S : ℂ → Multiset ℂ} {m : ℕ}
    (ha : ∀ n, 0<n → n≤m → AnalyticAt ℂ (fun t => moment (S t) n) 0) :
    ∀ k, k ≤ m → AnalyticAt ℂ (fun t => (S t).esymm k) 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkm
    by_cases hk : k = 0
    · subst k
      simpa [Multiset.esymm] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0)
    let A := (Finset.antidiagonal k).filter (fun a => a.1 < k)
    have terms (a : ℕ × ℕ) (h : a ∈ A) : AnalyticAt ℂ
        (fun t => (-1:ℂ)^a.1 * (S t).esymm a.1 * moment (S t) a.2) 0 := by
      obtain ⟨hmem,hl⟩ := Finset.mem_filter.mp h
      have hsum := Finset.mem_antidiagonal.mp hmem
      exact (analyticAt_const.mul (ih a.1 hl (by omega))).mul (ha a.2 (by omega) (by omega))
    have fac : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have eq : (fun t => (S t).esymm k) = fun t =>
        ((k : ℂ)⁻¹ * (-1 : ℂ)^(k+1)) *
          ∑ a ∈ A, (-1:ℂ)^a.1 * (S t).esymm a.1 * moment (S t) a.2 := by
      funext t
      rw [mul_assoc, ←newton, inv_mul_cancel_left₀ fac]
    rw [eq]
    exact analyticAt_const.mul (A.analyticAt_sum terms)

def rootPolynomial (s : Multiset ℂ) : ℂ[X] := (s.map (fun a => X-C a)).prod

theorem rootPolynomial_degree (s : Multiset ℂ) : (rootPolynomial s).natDegree = s.card :=
  Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s

theorem rootPolynomial_monic (s : Multiset ℂ) : (rootPolynomial s).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPolynomial]
  | cons a s ih => simpa [rootPolynomial] using (monic_X_sub_C a).mul ih

/-- Newton identities and Viète's formula make the coefficients of the
Weierstrass polynomial analytic even at collisions of the roots. -/
theorem analytic_coefficients {S : ℂ → Multiset ℂ} {m : ℕ}
    (hc : ∀ᶠ t in 𝓝 0, (S t).card = m)
    (ha : ∀ n, 0<n → n≤m → AnalyticAt ℂ (fun t => moment (S t) n) 0) (i : ℕ) :
    AnalyticAt ℂ (fun t => (rootPolynomial (S t)).coeff i) 0 := by
  by_cases h : i ≤ m
  · apply (analyticAt_const.mul (esymm_analytic ha (m-i) (Nat.sub_le _ _)) :
      AnalyticAt ℂ (fun t => (-1:ℂ)^(m-i) * (S t).esymm (m-i)) 0).congr
    filter_upwards [hc] with t ht
    simpa only [rootPolynomial,ht] using ((S t).prod_X_sub_C_coeff (k:=i) (by rwa [ht])).symm
  · apply (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0).congr
    filter_upwards [hc] with t ht
    exact (coeff_eq_zero_of_natDegree_lt (by rw [rootPolynomial_degree,ht]; omega)).symm

/-- A common ramification splits all zeros whose counting moments meet the
contour criterion. The witnesses recover the multiset, including multiplicity. -/
theorem analytic_roots_of_moments {S : ℂ → Multiset ℂ} {m : ℕ}
    (hc : ∀ᶠ t in 𝓝 0, (S t).card = m)
    (ha : ∀ n, 0<n → n≤m → AnalyticAt ℂ (fun t => moment (S t) n) 0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = m ∧
      (∀ a ∈ hs, AnalyticAt ℂ a 0) ∧
      ∀ᶠ t in 𝓝 0, S (t^E) = (hs.map (fun a => a t) : List ℂ) := by
  classical
  let f (t : ℂ) : ℂ[X] := if (S t).card = m then rootPolynomial (S t) else X^m
  have hg : f =ᶠ[𝓝 0] fun t => rootPolynomial (S t) := hc.mono fun t h => if_pos h
  have hmon (t : ℂ) : (f t).Monic := by
    dsimp only [f]; split
    · exact rootPolynomial_monic _
    · exact monic_X_pow _
  have hdeg (t : ℂ) : (f t).natDegree = m := by simp [f,apply_ite,rootPolynomial_degree]
  have hcoef (j : ℕ) := (analytic_coefficients hc ha j).congr (hg.mono fun t h => congrArg (coeff · j) h.symm)
  obtain ⟨E,hE,hs,hlen,han,heq⟩ := NewtonPuiseux.convergent_puiseux_factorization m f hmon hdeg hcoef
  refine ⟨E,hE,hs,hlen,han,?_⟩
  have ht : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using (continuousAt_id.pow E : ContinuousAt (fun t : ℂ => t^E) 0).tendsto
  filter_upwards [heq,ht.eventually hg] with t h h'
  rw [h'] at h
  have hrs (s : Multiset ℂ) : (rootPolynomial s).roots = s := by
    induction s using Multiset.induction_on with
    | empty => simp [rootPolynomial]
    | cons a s ih =>
      simp only [rootPolynomial, Multiset.map_cons, Multiset.prod_cons]
      change ((X-C a) * rootPolynomial s).roots = _
      rw [roots_mul ((monic_X_sub_C a).mul (rootPolynomial_monic s)).ne_zero,roots_X_sub_C,ih]
      simp
  have H : rootPolynomial (S (t^E)) = rootPolynomial (hs.map (fun a => a t) : List ℂ) := by
    convert h using 1; simp [rootPolynomial,List.map_map,Function.comp_def]
  simpa only [hrs] using congrArg Polynomial.roots H

end MixedLoewner.NewtonReconstruction
