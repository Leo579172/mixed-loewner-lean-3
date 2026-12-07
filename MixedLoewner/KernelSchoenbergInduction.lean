import MixedLoewner.KernelOrderExclusion
import MixedLoewner.PolarMultiplicity
import MixedLoewner.PolarRolleEndpoint

/-!
# The Pólya--Schoenberg induction

The strong induction in Lemma 6.2 first isolates the polynomial polar-Rolle
estimate used in its endpoint step, then instantiates the proved estimate
from `PolarRolleEndpoint`. The final Pólya–Schoenberg theorem and its
parity-sharpened corollary have no additional root-count hypotheses. All
integral, parity, sign-choice, and order-exclusion steps are proved in the
preceding modules.
-/
noncomputable section
open Polynomial
namespace MixedLoewner.KernelMoment

/-- The two coefficients which determine the behavior at infinity in
Lemma 6.2(b,f). -/
theorem transform_top_two_coeff (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) :
    (transform w q (n+1)).coeff (n+1) = moment w q 0 ∧
      (transform w q (n+1)).coeff n = -(n+1 : ℝ)*moment w q 1 := by
  constructor
  · rw [transform_coeff w q le_rfl]
    have hs : (-1 : ℝ)^((n+1)+(n+1)) = 1 := by
      rw [neg_one_pow_eq_pow_mod_two,show ((n+1)+(n+1))%2=0 by omega]
      simp
    simp [hs]
  · rw [transform_coeff w q (Nat.le_succ n)]
    have hs : (-1 : ℝ)^(n+(n+1)) = -1 := by
      rw [neg_one_pow_eq_pow_mod_two,show (n+(n+1))%2=1 by omega]
      simp
    simp [hs,Nat.choose_succ_self_right]


/-- The complete integral induction, with its sole remaining input expressed
as the ordinary polynomial endpoint estimate of Lemma 6.2(e,f). -/
theorem polya_schoenberg_of_polar_rolle
    (hpolar : ∀ (P : ℝ[X]) (m : ℕ) (c : ℝ), 1 ≤ m → P ≠ 0 → P.natDegree ≤ m → P.rootMultiplicity c < m →
      (P.coeff m = 0 ∨ (m : ℝ)*c*P.coeff m + P.coeff (m-1) ≠ 0) →
      (X-C c)*P.derivative-C (m : ℝ)*P ≠ 0 →
      P.roots.card ≤ ((X-C c)*P.derivative-C (m : ℝ)*P).roots.card + 1)
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ t, 0 < w t)
    (q : ℝ[X]) (hq : q ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (hi : MomentsIntegrable w q n) (hP : transform w q n ≠ 0) :
    (transform w q n).roots.card ≤ (oddRootSupport q).card + parityCorrection n q := by
  have main : ∀ V : ℕ, ∀ (w : ℝ → ℝ), Continuous w → (∀ t, 0 < w t) →
      ∀ (q : ℝ[X]), q ≠ 0 → ∀ n : ℕ, 1 ≤ n → MomentsIntegrable w q n →
      transform w q n ≠ 0 → (oddRootSupport q).card + parityCorrection n q = V →
      (transform w q n).roots.card ≤ V := by
    intro V
    induction V using Nat.strong_induction_on with
    | h V ih =>
      intro w hw hwpos q hq n hn hi hP hV
      by_cases hlarge : n ≤ V
      · exact (Polynomial.card_roots' _).trans ((transform_natDegree_le w q n).trans hlarge)
      by_cases hS : oddRootSupport q = ∅
      · have hbase := schoenberg_no_signChanges w hw hwpos q hi hq hS
        exact hbase.trans_eq (by simpa only [hS,Finset.card_empty,zero_add] using hV)
      have hS' : (oddRootSupport q).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have hvpos : 1 ≤ (oddRootSupport q).card := Finset.card_pos.mpr hS'
      have hv : (oddRootSupport q).card < n := by omega
      have hn2 : 2 ≤ n := by omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 0<n)
      have hm : 1 ≤ m := by omega
      obtain ⟨c,hc,hcenter⟩ := exists_signChange_with_nonzero_centered_moment w hw hwpos q hq
        (hi.mono (by omega)) hS'
      let q' := reducedDensity (m+1) c q
      have hq' : q' ≠ 0 := reducedDensity_ne_zero (m+1) (by omega) c q hq
      have hi' : MomentsIntegrable w q' m := reducedDensity_integrable w q m c hi
      have horder := transform_rootMultiplicity_lt_at_signChange w hw hwpos q hq hi hP hv c hc
      have hpolarne := (polar_rootMultiplicity_of_lt (transform w q (m+1)) hP c (m+1) horder).1
      push_cast at hpolarne
      have hidentity : transform w q' m =
          (X-C c)*(transform w q (m+1)).derivative-C (m+1 : ℝ)*transform w q (m+1) :=
        reducedDensity_transform w q m c hi
      have hP' : transform w q' m ≠ 0 := hidentity.trans_ne hpolarne
      have hdecrease := reducedDensity_variationBound m c q hq hc
      have hV' : (oddRootSupport q').card + parityCorrection m q' < V := by
        dsimp only [q']
        omega
      have hbound := ih _ hV' w hw hwpos q' hq' m hm hi' hP' rfl
      have hcoeff := transform_top_two_coeff w q m
      have hendpoint : (transform w q (m+1)).coeff (m+1) = 0 ∨
          (m+1 : ℝ)*c*(transform w q (m+1)).coeff (m+1) +
            (transform w q (m+1)).coeff ((m+1)-1) ≠ 0 := by
        rw [hcoeff.1,Nat.add_sub_cancel_right,hcoeff.2]
        rcases hcenter with hz | hz
        · exact Or.inl hz
        · right
          have hm0 : (m+1 : ℝ) ≠ 0 := by positivity
          have hmul := mul_ne_zero hm0 hz
          convert hmul using 1 <;> ring
      have hend := hpolar (transform w q (m+1)) (m+1) c (by omega) hP
        (transform_natDegree_le w q (m+1)) horder
        (by simpa only [Nat.cast_add,Nat.cast_one] using hendpoint)
        (by simpa only [Nat.cast_add,Nat.cast_one] using hpolarne)
      push_cast at hend
      rw [← hidentity] at hend
      dsimp only [q'] at hbound hend
      omega
  exact main _ w hw hwpos q hq n hn hi hP rfl

/-- Pólya--Schoenberg's real-root bound, Lemma 6.2 of the updated paper.
All roots of the output are counted with multiplicity. -/
theorem polya_schoenberg
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ t, 0 < w t)
    (q : ℝ[X]) (hq : q ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (hi : MomentsIntegrable w q n) (hP : transform w q n ≠ 0) :
    (transform w q n).roots.card ≤ (oddRootSupport q).card + parityCorrection n q := by
  apply polya_schoenberg_of_polar_rolle ?_ w hw hwpos q hq n hn hi hP
  intro P m c hm hp hd ho he _
  exact polar_rolle_endpoint P hp c m hm hd ho he

/-- The parity-sharpened form used in Proposition 13.5. -/
theorem transform_card_roots_le_degreeBound
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ t, 0 < w t)
    (q : ℝ[X]) (hq : q ≠ 0) (n s : ℕ) (hn : 1 ≤ n)
    (hi : MomentsIntegrable w q n) (hP : transform w q n ≠ 0)
    (hdeg : q.natDegree ≤ s) (hparity : n%2=s%2) :
    (transform w q n).roots.card ≤ s :=
  (polya_schoenberg w hw hwpos q hq n hn hi hP).trans
    (variationBound_le_of_degree_le n s q hdeg hparity)

end MixedLoewner.KernelMoment
