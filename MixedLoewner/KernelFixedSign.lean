import MixedLoewner.KernelSignChanges
import MixedLoewner.EvenRootSign
import MixedLoewner.RealMassParity

/-!
# Fixed-sign densities and the choice of induction point

The fixed-sign base case and the choice of a sign-changing root in
Lemma 6.2(a,b).  These results use the actual positive integral, not a
hypothesis asserting that its moment is nonzero.
-/
noncomputable section
open Polynomial Finset MeasureTheory
open scoped BigOperators
namespace MixedLoewner.KernelMoment

/-- Odd-root count has the same parity as degree. -/
theorem oddRootSupport_parity (q : ℝ[X]) :
    (oddRootSupport q).card % 2 = q.natDegree % 2 := by
  classical
  rw [← PuiseuxSheets.real_polynomial_parity q, ← Multiset.toFinset_sum_count_eq q.roots,
    Finset.sum_nat_mod]
  apply congrArg (· % 2)
  rw [oddRootSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Polynomial.count_roots]
  by_cases ho : Odd (q.rootMultiplicity x)
  · simp [ho,Nat.odd_iff.mp ho]
  · have hm : q.rootMultiplicity x % 2 = 0 := by
      have h' := mt Nat.odd_iff.mpr ho
      omega
    simp [ho,hm]

/-- A real polynomial with no odd-order real roots has its leading
coefficient's sign away from its zeros. -/
theorem leadingCoeff_mul_eval_nonneg (q : ℝ[X]) (hq : q ≠ 0)
    (hodd : oddRootSupport q = ∅) (x : ℝ) :
    0 ≤ q.leadingCoeff * q.eval x := by
  by_cases hx : q.eval x = 0
  · simp [hx]
  have he (z : ℝ) : Even (q.rootMultiplicity z) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hm := (mem_oddRootSupport q z).mpr ho
    rw [hodd] at hm
    exact not_mem_empty z hm
  have hsg := PolynomialSites.unit_sign_of_other_orders_even q hq x (fun z _ => he z)
  have hunit : PolynomialSites.unitValue q x = q.eval x := by
    simp [PolynomialSites.unitValue,PolynomialSites.reduced,
      Polynomial.rootMultiplicity_eq_zero (show ¬q.IsRoot x from hx)]
  rw [hunit] at hsg
  unfold PolynomialSites.posSign at hsg
  have hiff : (0 < q.eval x) ↔ (0 < q.leadingCoeff) := by simpa using hsg
  by_cases hl : 0 < q.leadingCoeff
  · exact mul_nonneg hl.le (hiff.mpr hl).le
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hl)
      (le_of_not_gt (fun h => hl (hiff.mp h)))

/-- A nonzero fixed-sign polynomial has a nonzero integral against a positive
continuous weight whenever that integral is absolutely convergent. -/
theorem integral_ne_zero_of_no_oddRoots (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) (hq : q ≠ 0)
    (hodd : oddRootSupport q = ∅)
    (hi : Integrable (fun t : ℝ => q.eval t*w t)) :
    (∫ t : ℝ, q.eval t*w t) ≠ 0 := by
  have hx : ∃ x : ℝ, q.eval x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hq (Polynomial.funext (by simpa using h))
  obtain ⟨x,hx⟩ := hx
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hpos : 0 < ∫ t : ℝ, q.leadingCoeff*(q.eval t*w t) :=
    integral_pos_of_integrable_nonneg_nonzero
      (continuous_const.mul (q.continuous.mul hw)) (hi.const_mul q.leadingCoeff)
      (fun t => by
        simpa only [mul_assoc] using mul_nonneg
          (leadingCoeff_mul_eval_nonneg q hq hodd t) (hwpos t).le)
      (mul_ne_zero hl (mul_ne_zero hx (ne_of_gt (hwpos x))))
  rw [integral_const_mul] at hpos
  intro hz
  rw [hz,mul_zero] at hpos
  exact (lt_irrefl _ hpos)

/-- Full zero-sign-change base case of Pólya--Schoenberg, including its
parity correction and multiplicities of the output roots. -/
theorem schoenberg_no_signChanges (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hi : MomentsIntegrable w q n) (hq : q ≠ 0)
    (hodd : oddRootSupport q = ∅) :
    (transform w q n).roots.card ≤ parityCorrection n q := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hscaled : C q.leadingCoeff*q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hl) hq
  have hnonneg (t : ℝ) : 0 ≤ (C q.leadingCoeff*q).eval t := by
    simpa only [eval_mul,eval_C] using leadingCoeff_mul_eval_nonneg q hq hodd t
  have hp := oddRootSupport_parity q
  rw [hodd,card_empty,Nat.zero_mod] at hp
  rcases Nat.even_or_odd n with hn | hn
  · have hroots := transform_roots_eq_zero_of_even w hw hwpos (C q.leadingCoeff*q)
      hn (hi.C_mul _) hscaled hnonneg
    rw [transform_C_mul,Polynomial.roots_C_mul _ hl] at hroots
    simp [hroots,parityCorrection,Nat.even_iff.mp hn,hp.symm]
  · have hroots := transform_card_roots_le_one_of_odd w hw hwpos (C q.leadingCoeff*q)
      hn (hi.C_mul _) hscaled hnonneg
    rw [transform_C_mul,Polynomial.roots_C_mul _ hl] at hroots
    simpa [parityCorrection,Nat.odd_iff.mp hn,hp.symm] using hroots


/-- The induction point can be chosen so that the first nonconstant term at
infinity does not disappear.  This is Lemma 6.2(b), including its separate
single-sign-change argument. -/
theorem exists_signChange_with_nonzero_centered_moment
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ t, 0 < w t)
    (q : ℝ[X]) (hq : q ≠ 0) (hi : MomentsIntegrable w q 1)
    (hS : (oddRootSupport q).Nonempty) :
    ∃ c ∈ oddRootSupport q,
      moment w q 0 = 0 ∨ c*moment w q 0-moment w q 1 ≠ 0 := by
  classical
  by_cases hzero : moment w q 0 = 0
  · obtain ⟨c,hc⟩ := hS
    exact ⟨c,hc,Or.inl hzero⟩
  by_cases hmany : 1 < (oddRootSupport q).card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hmany
    by_cases hma : a*moment w q 0-moment w q 1 = 0
    · refine ⟨b,hb,Or.inr ?_⟩
      intro hmb
      have hprod : (a-b)*moment w q 0 = 0 := by nlinarith
      exact (mul_ne_zero (sub_ne_zero.mpr hab) hzero) hprod
    · exact ⟨a,ha,Or.inr hma⟩
  · obtain ⟨c,hc⟩ := hS
    let r := reducedDensity 1 c q
    have hr : r ≠ 0 := reducedDensity_ne_zero 1 (by norm_num) c q hq
    have herase : (oddRootSupport q).erase c = ∅ := by
      apply Finset.card_eq_zero.mp
      have he := Finset.card_erase_add_one hc
      omega
    have hrodd : oddRootSupport r = ∅ :=
      (reducedDensity_oddRootSupport 1 (by norm_num) c q hq hc).trans herase
    have hir : MomentsIntegrable w r 0 := reducedDensity_integrable w q 0 c hi
    have hni := integral_ne_zero_of_no_oddRoots w hw hwpos r hr hrodd
      (by simpa using hir 0 le_rfl)
    have hm : moment w r 0 = moment w q 1-c*moment w q 0 := by
      simpa [r] using moment_reducedDensity w q 1 0 c hi
    have hnr : moment w r 0 ≠ 0 := by simpa [moment] using hni
    refine ⟨c,hc,Or.inr ?_⟩
    intro hz
    apply hnr
    rw [hm]
    linarith

end MixedLoewner.KernelMoment
