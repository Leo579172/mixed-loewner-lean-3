import MixedLoewner.NewtonPuiseux
import Mathlib.Algebra.Polynomial.Reverse

/-! # Preparation of bounded-degree, possibly nonmonic holomorphic families

Move a nonroot `c` of the special fiber to projective infinity. The resulting
reversed polynomial has unit leading coefficient. This handles roots escaping
to infinity without assuming that the input has fixed degree. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace MixedLoewner.ProjectivePreparation

def translatedReverse (N : ℕ) (c : ℂ) (p : ℂ[X]) := reflect N (taylor c p)

private theorem reverse_shape (N : ℕ) (c : ℂ) (p : ℂ[X]) (hd : p.natDegree ≤ N) :
    (translatedReverse N c p).natDegree ≤ N ∧ (translatedReverse N c p).coeff N = p.eval c := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [translatedReverse,coeff_reflect,revAt_eq_self_of_lt hi]
    apply coeff_eq_zero_of_natDegree_lt
    simpa only [natDegree_taylor] using hd.trans_lt hi
  · simp [translatedReverse,taylor_coeff_zero]

def prepared (N : ℕ) (c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  if p.eval c ≠ 0 ∧ p.natDegree ≤ N then C (p.eval c)⁻¹ * translatedReverse N c p else X^N

private theorem prepared_shape (N : ℕ) (c : ℂ) (p : ℂ[X]) :
    (prepared N c p).Monic ∧ (prepared N c p).natDegree = N := by
  unfold prepared
  split_ifs with h
  · obtain ⟨hd,hc⟩ := reverse_shape N c p h.2
    have hle : (C (p.eval c)⁻¹ * translatedReverse N c p).natDegree ≤ N := by
      rw [natDegree_C_mul (inv_ne_zero h.1)]; exact hd
    have he : (C (p.eval c)⁻¹ * translatedReverse N c p).coeff N = 1 := by simp [hc,h.1]
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle he,
      natDegree_eq_of_le_of_coeff_ne_zero hle (he.trans_ne one_ne_zero)⟩
  · exact ⟨monic_X_pow _,natDegree_X_pow _⟩

private theorem coeff_eval_at {f : ℂ → ℂ[X]} {N : ℕ} (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (c : ℂ) : AnalyticAt ℂ (fun t => (f t).eval c) 0 := by
  simpa only [taylor_coeff_zero] using
    (NewtonCentering.taylor_coeff_analytic (s := fun _ => c) analyticAt_const ha hd 0)

/-- Reversal makes every family with a nonzero special fiber monic in an
appropriate projective coordinate. The coefficient functions stay analytic. -/
theorem prepared_coeff_analytic {f : ℂ → ℂ[X]} {N : ℕ} {c : ℂ}
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (hc : (f 0).eval c ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun t => (prepared N c (f t)).coeff j) 0 := by
  have ev := coeff_eval_at ha hd c
  have ha' := NewtonCentering.taylor_coeff_analytic (s := fun _ => c) analyticAt_const ha hd (revAt N j)
  apply ((ev.inv hc).mul ha').congr
  filter_upwards [ev.continuousAt.eventually_ne hc,hd] with t hne hle
  simp [prepared,hne,hle,coeff_C_mul,translatedReverse]

/-- The input zeros are exactly the roots of the monic model in reciprocal
coordinates. A positive-accuracy neighborhood need only exclude the chosen pole. -/
theorem prepared_zero_iff (N : ℕ) (c : ℂ) (p : ℂ[X]) (hc : p.eval c ≠ 0) (hd : p.natDegree ≤ N)
    (y : ℂ) (hy : y ≠ c) :
    (prepared N c p).eval (y-c)⁻¹ = 0 ↔ p.eval y = 0 := by
  have hne : y-c ≠ 0 := sub_ne_zero.mpr hy
  letI : Invertible (y-c) := invertibleOfNonzero hne
  have h := eval₂_reflect_eq_zero_iff (RingHom.id ℂ) (y-c) N (taylor c p)
    (by simpa only [natDegree_taylor] using hd)
  rw [prepared,if_pos ⟨hc,hd⟩,eval_mul,eval_C,mul_eq_zero]
  change (translatedReverse N c p).eval (⅟ (y-c)) = 0 ↔ (taylor c p).eval (y-c) = 0 at h
  simpa only [invOf_eq_inv,taylor_eval,sub_add_cancel,inv_eq_zero, hc,false_or,translatedReverse] using h

/-- Convergent projective Puiseux labels for all finite zeros of a bounded-degree
polynomial family, even when its leading coefficient vanishes at the origin. -/
theorem projective_puiseux {f : ℂ → ℂ[X]} {N : ℕ} (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (c : ℂ) (hc : (f 0).eval c ≠ 0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = N ∧
      (∀ h ∈ hs, AnalyticAt ℂ h 0) ∧ ∀ᶠ t in 𝓝 0, ∀ y : ℂ,
      (f (t^E)).eval y = 0 ↔ ∃ h ∈ hs, h t ≠ 0 ∧ y = c + (h t)⁻¹ := by
  obtain ⟨E,hE,hs,hlen,hA,hfac⟩ := NewtonPuiseux.convergent_puiseux_factorization N
    (fun t => prepared N c (f t)) (fun t => (prepared_shape N c (f t)).1)
    (fun t => (prepared_shape N c (f t)).2) (prepared_coeff_analytic ha hd hc)
  refine ⟨E,hE,hs,hlen,hA,?_⟩
  have h0 : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using ((continuous_pow E).continuousAt (x := (0:ℂ))).tendsto
  filter_upwards [hfac,h0.eventually hd,h0.eventually ((coeff_eval_at ha hd c).continuousAt.eventually_ne hc)]
    with t ht hD hN
  intro y
  by_cases hy : y = c
  · subst y
    constructor
    · exact fun h => (hN h).elim
    · rintro ⟨a,_,ha,he⟩
      exfalso
      apply ha
      have hm : (a t)⁻¹ = 0 := by linear_combination -he
      simpa using hm
  · have hz := prepared_zero_iff N c (f (t^E)) hN hD y hy
    rw [ht, eval_list_prod,List.map_map] at hz
    rw [← hz,List.prod_eq_zero_iff]
    constructor
    · intro he
      obtain ⟨a,ham,hval⟩ := List.mem_map.mp he
      have hr : (y-c)⁻¹ = a t := sub_eq_zero.mp (by simpa using hval)
      refine ⟨a,ham,hr ▸ inv_ne_zero (sub_ne_zero.mpr hy),?_⟩
      rw [← hr, inv_inv]; ring
    · rintro ⟨a,ham,ha,rfl⟩
      apply List.mem_map.mpr ⟨a,ham,?_⟩
      simp

private theorem product_denominators (xs : List ℂ) (z : ℂ) (hz : z ≠ 0) :
    (xs.map (fun a => 1-z*a)).prod = z^xs.length * (xs.map (fun a => z⁻¹-a)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,ih]
    have h1 : 1-z*a = z*(z⁻¹-a) := by rw [mul_sub,mul_inv_cancel₀ hz]
    rw [h1]; ring

private theorem recover_projective_factors {N : ℕ} {p : ℂ[X]} {c : ℂ} (hc : p.eval c ≠ 0)
    (hd : p.natDegree ≤ N) (xs : List ℂ) (hlen : xs.length = N)
    (hfac : prepared N c p = (xs.map (fun a => X-C a)).prod) :
    p = C (p.eval c) * (xs.map (fun a => 1-C a*(X-C c))).prod := by
  apply Polynomial.funext
  intro y
  simp only [eval_mul,eval_C,eval_list_prod,List.map_map,Function.comp_def,eval_sub,eval_one,eval_X]
  by_cases hy : y = c
  · subst y; simp
  · let z := y-c
    have hz : z ≠ 0 := sub_ne_zero.mpr hy
    letI : Invertible z := invertibleOfNonzero hz
    have hh := eval₂_reflect_mul_pow (RingHom.id ℂ) z N (taylor c p)
      (by simpa only [natDegree_taylor] using hd)
    change (translatedReverse N c p).eval (⅟ z) * z^N = (taylor c p).eval z at hh
    rw [invOf_eq_inv, taylor_eval] at hh
    have hp : z+c=y := sub_add_cancel _ _
    rw [hp] at hh
    have hl := congrArg (fun q : ℂ[X] => q.eval z⁻¹) hfac
    simp only [prepared,if_pos (show p.eval c ≠ 0 ∧ p.natDegree ≤ N from ⟨hc,hd⟩),eval_mul,eval_C,
      eval_list_prod,List.map_map,Function.comp_def,eval_sub,eval_X] at hl
    have hm : (xs.map (fun a => 1-a*(y-c))).prod = (xs.map (fun a => 1-z*a)).prod := by
      congr 1; apply List.map_congr_left; intro a _; dsimp [z]; ring
    rw [hm,product_denominators xs z hz,hlen,← hl,← hh]
    field_simp
    ring

/-- This polynomial identity is stronger than an enumeration of distinct zeros.
Every factor, including repeated factors, occurs with its multiplicity. -/
theorem projective_puiseux_factorization {f : ℂ → ℂ[X]} {N : ℕ}
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (c : ℂ) (hc : (f 0).eval c ≠ 0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), hs.length = N ∧
      (∀ h ∈ hs, AnalyticAt ℂ h 0) ∧ ∀ᶠ t in 𝓝 0,
      f (t^E) = C ((f (t^E)).eval c) * (hs.map (fun h => 1-C (h t)*(X-C c))).prod := by
  obtain ⟨E,hE,hs,hlen,hA,hfac⟩ := NewtonPuiseux.convergent_puiseux_factorization N
    (fun t => prepared N c (f t)) (fun t => (prepared_shape N c (f t)).1)
    (fun t => (prepared_shape N c (f t)).2) (prepared_coeff_analytic ha hd hc)
  refine ⟨E,hE,hs,hlen,hA,?_⟩
  have h0 : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using ((continuous_pow E).continuousAt (x := (0:ℂ))).tendsto
  filter_upwards [hfac,h0.eventually hd,h0.eventually ((coeff_eval_at ha hd c).continuousAt.eventually_ne hc)]
    with t ht hD hN
  let xs := hs.map (fun h => h t)
  simpa [xs,List.map_map,Function.comp_def] using recover_projective_factors hN hD xs (by simp [xs,hlen])
    (by simpa [xs,List.map_map,Function.comp_def] using ht)

end MixedLoewner.ProjectivePreparation
