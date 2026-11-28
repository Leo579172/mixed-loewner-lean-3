import MixedLoewner.NewtonNormalization
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Monic

/-! The degree-decreasing Newton step for a centered monic analytic family.
A nonzero lower coefficient in the special fiber is created whenever
the original family is not already a power of the indeterminate as a germ. -/
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.NewtonNormalization

def family (m : ℕ) (a : Fin m → ℂ → ℂ) (t : ℂ) : ℂ[X] :=
  X^m + Polynomial.ofFn m (fun i => a i t)

theorem family_degree (m : ℕ) (a : Fin m → ℂ → ℂ) (t : ℂ) :
    (family m a t).natDegree = m := by
  rw [family,natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using Polynomial.ofFn_degree_lt (fun i => a i t)

theorem family_monic (m : ℕ) (a : Fin m → ℂ → ℂ) (t : ℂ) : (family m a t).Monic := by
  change (family m a t).coeff (family m a t).natDegree = 1
  rw [family_degree]; simp [family]

theorem family_coeff {m : ℕ} (a : Fin m → ℂ → ℂ) (t : ℂ) (j : Fin m) :
    (family m a t).coeff j.val = a j t := by simp [family,j.isLt,j.isLt.ne,j.isLt.ne']

theorem family_eval {m : ℕ} (a : Fin m → ℂ → ℂ) (t y : ℂ) :
    (family m a t).eval y = y^m + ∑ j : Fin m, a j t * y^j.val := by
  simp [family,Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

theorem family_of_coeff {f : ℂ → ℂ[X]} {m : ℕ} (hm : ∀ t, (f t).Monic)
    (hd : ∀ t, (f t).natDegree = m) (t : ℂ) :
    family m (fun i v => (f v).coeff i.val) t = f t := by
  ext j
  rcases lt_trichotomy j m with h | rfl | h
  · exact family_coeff _ _ ⟨j,h⟩
  · have hf := hm t
    change (f t).coeff (f t).natDegree = 1 at hf
    rw [hd] at hf
    simp [family,hf]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [family_degree]; exact h),
      coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact h)]

theorem newton_step (m : ℕ) (hm : 0 < m) (f : ℂ → ℂ[X])
    (hmon : ∀ t, (f t).Monic) (hdeg : ∀ t, (f t).natDegree = m)
    (hana : ∀ j : ℕ, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hcenter : ∀ t, (f t).nextCoeff = 0) :
    (f =ᶠ[𝓝 0] fun _ => X^m) ∨ ∃ (E s : ℕ), 0 < E ∧ ∃ g : ℂ → ℂ[X],
      (∀ t, (g t).Monic) ∧ (∀ t, (g t).natDegree = m) ∧
      (∀ j : ℕ, AnalyticAt ℂ (fun t => (g t).coeff j) 0) ∧
      (g 0).nextCoeff = 0 ∧ g 0 ≠ X^m ∧
      ∀ᶠ t in 𝓝 0, ∀ y : ℂ, (f (t^E)).eval (t^s*y) = t^(s*m)*(g t).eval y := by
  classical
  by_cases h0 : f 0 = X^m
  swap
  · exact Or.inr ⟨1,0,by decide,f,hmon,hdeg,hana,hcenter 0,h0,by simp⟩
  let a (i : Fin m) (t : ℂ) := (f t).coeff i.val
  have hz (i : Fin m) : a i 0 = 0 := by simp [a,h0,i.isLt.ne,i.isLt.ne']
  by_cases hall : ∀ i, a i =ᶠ[𝓝 0] 0
  · left
    filter_upwards [eventually_all.mpr hall] with t ht
    rw [← family_of_coeff hmon hdeg t]
    change family m a t = _
    have az : (fun j => a j t) = 0 := funext ht
    simp [family,az]
  push_neg at hall
  obtain ⟨E,s,hE,_,b,hb,⟨i,hi⟩,hident,hscale⟩ := normalize m a (fun i => hana _) hz hall
  refine Or.inr ⟨E,s,hE,family m b,family_monic m b,family_degree m b,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j < m
    · exact (hb ⟨j,hj⟩).congr (Eventually.of_forall (fun t => (family_coeff b t ⟨j,hj⟩).symm))
    · have eq : (fun t => (family m b t).coeff j) = fun _ : ℂ => (X^m : ℂ[X]).coeff j := by
        funext t
        simp [family,le_of_not_gt hj]
      rw [eq]
      exact analyticAt_const
  · let j : Fin m := ⟨m-1,by omega⟩
    have az : a j =ᶠ[𝓝 0] 0 := Eventually.of_forall fun t => by
      have h := hcenter t
      rwa [nextCoeff_of_natDegree_pos (by rw [hdeg]; exact hm),hdeg] at h
    rw [nextCoeff_of_natDegree_pos (by rw [family_degree]; exact hm),family_degree]
    change (family m b 0).coeff j.val = _
    rw [family_coeff,hident j az]
    rfl
  · intro eq
    apply hi
    have h := congrArg (fun P : ℂ[X] => P.coeff i.val) eq
    simpa [family_coeff,coeff_X_pow,i.isLt.ne,i.isLt.ne'] using h
  · filter_upwards [hscale] with t ht
    intro y
    rw [←family_of_coeff hmon hdeg (t^E),family_eval,family_eval,mul_add,Finset.mul_sum]
    apply congrArg₂ (·+·)
    · simp [mul_pow,pow_mul]
    · apply Finset.sum_congr rfl
      intro i _
      change a i (t^E) * _ = _
      rw [ht i,mul_pow]
      have hw : s*(m-i.val)+s*i.val = s*m := by rw [←Nat.mul_add,Nat.sub_add_cancel i.isLt.le]
      rw [←pow_mul,←hw,pow_add]
      ring

end MixedLoewner.NewtonNormalization
