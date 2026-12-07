import MixedLoewner.KernelMomentTransform

/-!
# Sign-change counts in the polynomial integral induction

The algebraic sign-change reduction of Lemma 6.2(d), and the parity correction
in Proposition 13.5.  A sign change of a real polynomial is represented by a
real root of odd multiplicity.  Multiplying the density by its chosen linear
factor removes that sign change and leaves every other one unchanged.
-/
noncomputable section
open Polynomial Finset
namespace MixedLoewner.KernelMoment

/-- The real roots at which a polynomial changes sign. -/
def oddRootSupport (q : ℝ[X]) : Finset ℝ := by
  classical
  exact q.roots.toFinset.filter (fun c => Odd (q.rootMultiplicity c))

theorem mem_oddRootSupport (q : ℝ[X]) (c : ℝ) :
    c ∈ oddRootSupport q ↔ Odd (q.rootMultiplicity c) := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨?_,h⟩
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    rw [Polynomial.count_roots]
    exact h.pos

theorem oddRootSupport_card_le_natDegree (q : ℝ[X]) :
    (oddRootSupport q).card ≤ q.natDegree := by
  classical
  exact (Finset.card_le_card (filter_subset _ _)).trans
    ((Multiset.toFinset_card_le q.roots).trans q.card_roots')

theorem reducedDensity_ne_zero (m : ℕ) (hm : m ≠ 0) (c : ℝ) (q : ℝ[X])
    (hq : q ≠ 0) : reducedDensity m c q ≠ 0 := by
  exact mul_ne_zero
    (mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)) (X_sub_C_ne_zero c)) hq

theorem reducedDensity_natDegree (m : ℕ) (hm : m ≠ 0) (c : ℝ) (q : ℝ[X])
    (hq : q ≠ 0) : (reducedDensity m c q).natDegree = q.natDegree + 1 := by
  rw [reducedDensity, mul_assoc, natDegree_C_mul (Nat.cast_ne_zero.mpr hm),
    natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]
  omega

theorem reducedDensity_rootMultiplicity (m : ℕ) (hm : m ≠ 0) (c : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (x : ℝ) :
    (reducedDensity m c q).rootMultiplicity x =
      (if x = c then 1 else 0) + q.rootMultiplicity x := by
  classical
  have hmul : C (m : ℝ)*(X-C c) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)) (X_sub_C_ne_zero c)
  rw [reducedDensity, rootMultiplicity_mul (mul_ne_zero hmul hq),
    rootMultiplicity_mul hmul, rootMultiplicity_C, zero_add,rootMultiplicity_X_sub_C]

/-- The chosen odd root becomes even; no other root changes parity. -/
theorem reducedDensity_oddRootSupport (m : ℕ) (hm : m ≠ 0) (c : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (hc : c ∈ oddRootSupport q) :
    oddRootSupport (reducedDensity m c q) = (oddRootSupport q).erase c := by
  classical
  ext x
  rw [mem_oddRootSupport,mem_erase,mem_oddRootSupport,
    reducedDensity_rootMultiplicity m hm c q hq x]
  by_cases hxc : x = c
  · subst x
    have ho := Nat.odd_iff.mp ((mem_oddRootSupport q c).mp hc)
    simp only [if_pos rfl,ne_eq,not_true_eq_false,false_and,iff_false,Nat.odd_iff]
    simp only [ite_true]
    omega
  · simp [hxc]

/-- One sign change is removed at each nontrivial induction step. -/
theorem reducedDensity_oddRootSupport_card (m : ℕ) (hm : m ≠ 0) (c : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (hc : c ∈ oddRootSupport q) :
    (oddRootSupport (reducedDensity m c q)).card + 1 = (oddRootSupport q).card := by
  rw [reducedDensity_oddRootSupport m hm c q hq hc]
  exact card_erase_add_one hc

/-- The endpoint parity term in Lemma 6.2. -/
def parityCorrection (n : ℕ) (q : ℝ[X]) : ℕ :=
  if n % 2 = q.natDegree % 2 then 0 else 1

/-- The simultaneous exponent reduction and density degree increase keep the
endpoint parity correction unchanged. -/
theorem reducedDensity_parityCorrection (n : ℕ) (c : ℝ) (q : ℝ[X]) (hq : q ≠ 0) :
    parityCorrection n (reducedDensity (n+1) c q) = parityCorrection (n+1) q := by
  rw [parityCorrection,reducedDensity_natDegree _ (by omega) _ _ hq,parityCorrection]
  split_ifs <;> omega

/-- The complete induction parameter decreases by exactly one. -/
theorem reducedDensity_variationBound (n : ℕ) (c : ℝ) (q : ℝ[X])
    (hq : q ≠ 0) (hc : c ∈ oddRootSupport q) :
    (oddRootSupport (reducedDensity (n+1) c q)).card +
        parityCorrection n (reducedDensity (n+1) c q) + 1 =
      (oddRootSupport q).card + parityCorrection (n+1) q := by
  rw [reducedDensity_parityCorrection n c q hq]
  have h := reducedDensity_oddRootSupport_card (n+1) (by omega) c q hq hc
  omega

/-- The final parity improvement in Proposition 13.5. If `n` has the parity
of the desired kernel bound `s`, the possible endpoint correction never
exceeds that bound. -/
theorem variationBound_le_of_degree_le (n s : ℕ) (q : ℝ[X])
    (hq : q.natDegree ≤ s) (hparity : n % 2 = s % 2) :
    (oddRootSupport q).card + parityCorrection n q ≤ s := by
  have h := oddRootSupport_card_le_natDegree q
  unfold parityCorrection
  split_ifs with hp
  · omega
  · have hlt : q.natDegree < s := by
      by_contra hnot
      have he : q.natDegree = s := by omega
      exact hp (he ▸ hparity)
    omega

end MixedLoewner.KernelMoment
