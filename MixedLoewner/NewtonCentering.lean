import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-! # Centering a monic family and splitting the Newton special fiber

Translation eliminates the coefficient of y^(n-1) by an analytic change of
the dependent variable. A centered monic complex polynomial different from
y^n has at least two distinct roots. Removing one root with its full
multiplicity produces two coprime proper monic factors.
-/
noncomputable section
open Polynomial Filter
open scoped Topology

namespace MixedLoewner.NewtonCentering

/-- The next-to-leading coefficient after a vertical translation. -/
theorem nextCoeff_taylor {p : ℂ[X]} (hp : p.Monic) (r : ℂ) :
    (taylor r p).nextCoeff = p.nextCoeff + (p.natDegree : ℂ) * r := by
  rcases hdeg : p.natDegree with _ | j
  · simp [nextCoeff,hdeg]
  · simp only [nextCoeff,natDegree_taylor,hdeg,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [taylor_coeff]
    have hle := natDegree_hasseDeriv_le p j
    rw [eval_eq_sum_range' (show (hasseDeriv j p).natDegree < 2 by omega)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hasseDeriv_coeff,
      Nat.zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,one_pow,pow_one]
    have ht : p.coeff j.succ = 1 := by simpa only [hdeg] using hp.coeff_natDegree
    rw [Nat.one_add,j.choose_succ_self_right,ht,mul_one]

/-- The analytic vertical shift used for a monic family of fixed positive degree n. -/
def shift (n : ℕ) (f : ℂ → ℂ[X]) (t : ℂ) : ℂ := -((f t).coeff (n-1)) / n

def centered (n : ℕ) (f : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] := taylor (shift n f t) (f t)

theorem shifted_nextCoeff {f : ℂ → ℂ[X]} {t : ℂ} {n : ℕ} (hn : 0 < n)
    (hp : (f t).Monic) (hd : (f t).natDegree = n) : (centered n f t).nextCoeff = 0 := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [centered,nextCoeff_taylor hp,nextCoeff_of_natDegree_pos (hd ▸ hn),hd,shift]
  field_simp
  ring

theorem centered_monic {f : ℂ → ℂ[X]} {t : ℂ} (n : ℕ) (hp : (f t).Monic) :
    (centered n f t).Monic := by
  simpa [centered,taylor_apply,sub_neg_eq_add] using hp.comp_X_sub_C (-(shift n f t))

theorem centered_degree (f : ℂ → ℂ[X]) (t : ℂ) (n : ℕ) :
    (centered n f t).natDegree = (f t).natDegree := natDegree_taylor _ _

theorem centered_eval (f : ℂ → ℂ[X]) (n : ℕ) (t y : ℂ) :
    (centered n f t).eval y = (f t).eval (y + shift n f t) := taylor_eval _ _ _

theorem shift_analytic {f : ℂ → ℂ[X]} (n : ℕ)
    (hf : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0) :
    AnalyticAt ℂ (shift n f) 0 := by
  simpa only [shift,div_eq_mul_inv] using
    ((hf (n-1)).neg.mul (analyticAt_const (v := ((n:ℂ)⁻¹))))

/-- A bounded-degree family retains analytic coefficients after any analytic
translation, including when the original functions represent germs only. -/
theorem taylor_coeff_analytic {f : ℂ → ℂ[X]} {s : ℂ → ℂ} {n : ℕ}
    (hs : AnalyticAt ℂ s 0) (hf : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ n) (i : ℕ) :
    AnalyticAt ℂ (fun t => (taylor (s t) (f t)).coeff i) 0 := by
  let piece (j : ℕ) (t : ℂ) := ((j+i).choose i : ℂ) * (f t).coeff (j+i) * s t^j
  have hsum : AnalyticAt ℂ (fun t => ∑ j ∈ Finset.range (n+1), piece j t) 0 :=
    (Finset.range (n+1)).analyticAt_sum fun j _ => (analyticAt_const.mul (hf (j+i))).mul (hs.pow j)
  apply hsum.congr
  filter_upwards [hd] with t ht
  have hle := natDegree_hasseDeriv_le (f t) i
  rw [taylor_coeff, eval_eq_sum_range' (show (hasseDeriv i (f t)).natDegree < n+1 by omega)]
  simp only [piece,hasseDeriv_coeff]

theorem centered_coeff_analytic {f : ℂ → ℂ[X]} (n : ℕ)
    (hf : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ n) (i : ℕ) :
    AnalyticAt ℂ (fun t => (centered n f t).coeff i) 0 :=
  taylor_coeff_analytic (shift_analytic n hf) hf hd i

theorem centered_fiber_split {p : ℂ[X]} (hp : p.Monic) (hn : 0 < p.natDegree)
    (hc : p.nextCoeff = 0) (hne : p ≠ X^p.natDegree) :
    ∃ P Q : ℂ[X], P.Monic ∧ Q.Monic ∧ IsCoprime P Q ∧
      0 < P.natDegree ∧ 0 < Q.natDegree ∧ P.natDegree < p.natDegree ∧
      Q.natDegree < p.natDegree ∧ p = P*Q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hn).ne'
  let m := p.rootMultiplicity a
  have hm : 0 < m := (rootMultiplicity_pos hp.ne_zero).mpr ha
  obtain ⟨Q,he,hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero a
  let P : ℂ[X] := (X-C a)^m
  have hPm : P.Monic := (monic_X_sub_C a).pow m
  have hfac : p = P*Q := he
  have hQm : Q.Monic := hPm.of_mul_monic_left (hfac ▸ hp)
  have hPd : P.natDegree = m := by simp [P,natDegree_pow]
  have hsum : p.natDegree = P.natDegree + Q.natDegree := by
    rw [hfac,natDegree_mul hPm.ne_zero hQm.ne_zero]
  have hQd : 0 < Q.natDegree := by
    apply Nat.pos_of_ne_zero
    intro hh
    have h1 := hQm.natDegree_eq_zero_iff_eq_one.mp hh
    have he' : p = P := by simpa [h1] using hfac
    have ha0 : a = 0 := by
      rw [he'] at hc
      change ((X-C a)^m).nextCoeff = 0 at hc
      rw [Monic.nextCoeff_pow (monic_X_sub_C a), nextCoeff_X_sub_C, nsmul_eq_mul] at hc
      exact neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hm.ne'))
    apply hne
    rw [he',hPd]
    simp [P,ha0]
  have hcop := (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hnd
  exact ⟨P,Q,hPm,hQm,hcop.pow_left,by omega,hQd,by omega,by omega,hfac⟩

end MixedLoewner.NewtonCentering
