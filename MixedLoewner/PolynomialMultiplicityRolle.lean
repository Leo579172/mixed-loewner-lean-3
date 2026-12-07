import MixedLoewner.CyclicRolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# Polynomial Rolle counting with multiplicities

The polynomial version of Lemma 6.1(a) in the updated manuscript.  In addition
to the multiplicity lost at each prescribed root, one new derivative root is
selected in every consecutive open gap.  The proof keeps these two sets
separate, so multiple roots are counted exactly once with their multiplicity.
-/

noncomputable section
open Set Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.KernelMoment

/-- Consecutive gaps of a finite polynomial zero set contain pairwise distinct
derivative zeros outside the prescribed zero set. -/
theorem polynomial_gap_roots (P : ℝ[X]) (S : Finset ℝ) (hS : S.Nonempty)
    (hz : ∀ x ∈ S, P.eval x = 0) :
    ∃ Q : Finset ℝ, Q.card = S.card - 1 ∧ Disjoint S Q ∧
      ∀ y ∈ Q, P.derivative.eval y = 0 ∧
        ∃ a ∈ S, ∃ b ∈ S, a < y ∧ y < b := by
  classical
  have hcard : S.card = (S.card-1)+1 := (Nat.sub_add_cancel (card_pos.mpr hS)).symm
  let x : Fin ((S.card-1)+1) ↪o ℝ := S.orderEmbOfFin hcard
  obtain ⟨y,hy,hyz⟩ := Analytic.ordered_rolle_samples (S.card-1)
    (fun t => P.eval t) x x.strictMono
    (fun _ => P.continuous.continuousOn)
    (fun i => hz _ (S.orderEmbOfFin_mem hcard i))
  have hyoutside (i : Fin (S.card-1)) : y i ∉ S := by
    intro hm
    have hr : y i ∈ Set.range x := by
      rw [show Set.range x = (S : Set ℝ) from S.range_orderEmbOfFin hcard]
      exact hm
    obtain ⟨j,hj⟩ := hr
    have hleft : i.castSucc < j := x.lt_iff_lt.mp (hj ▸ (hyz i).1.1)
    have hright : j < i.succ := x.lt_iff_lt.mp (hj ▸ (hyz i).1.2)
    have hl : i.val < j.val := hleft
    have hr : j.val < i.val+1 := hright
    omega
  refine ⟨univ.image y, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hy.injective]
  · apply Finset.disjoint_left.mpr
    intro a ha hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact hyoutside i ha
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    refine ⟨?_, x i.castSucc, S.orderEmbOfFin_mem hcard _,
      x i.succ, S.orderEmbOfFin_mem hcard _, (hyz i).1⟩
    simpa only [Polynomial.deriv] using (hyz i).2

/-- The multiplicity form of Rolle for any nonempty finite sample of polynomial
zeros, with the derivative roots kept inside the sample's convex hull. -/
theorem polynomial_multiplicity_rolle_samples (P : ℝ[X]) (hp : P ≠ 0)
    (hd : P.derivative ≠ 0) (S : Finset ℝ) (hS : S.Nonempty)
    (hz : ∀ x ∈ S, P.eval x = 0) :
    ∃ Q : Finset ℝ, Disjoint S Q ∧
      (∀ y ∈ Q, P.derivative.eval y = 0 ∧
        ∃ a ∈ S, ∃ b ∈ S, a < y ∧ y < b) ∧
      (∑ x ∈ S, P.rootMultiplicity x) ≤
        (∑ x ∈ S ∪ Q, P.derivative.rootMultiplicity x) + 1 := by
  classical
  obtain ⟨Q,hcard,hdis,hQ⟩ := polynomial_gap_roots P S hS hz
  refine ⟨Q,hdis,hQ,?_⟩
  have hpos (x : ℝ) (hx : x ∈ S) : 1 ≤ P.rootMultiplicity x :=
    (Polynomial.rootMultiplicity_pos hp).mpr (hz x hx)
  have hold : (∑ x ∈ S, (P.rootMultiplicity x - 1)) ≤
      ∑ x ∈ S, P.derivative.rootMultiplicity x :=
    sum_le_sum (fun x _ => Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x)
  have hnew : Q.card ≤ ∑ x ∈ Q, P.derivative.rootMultiplicity x := by
    calc
      Q.card = ∑ x ∈ Q, 1 := by simp
      _ ≤ _ := sum_le_sum (fun x hx => (Polynomial.rootMultiplicity_pos hd).mpr (hQ x hx).1)
  have hsum := Finset.sum_tsub_distrib S hpos
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  rw [Finset.sum_union hdis]
  have hge : S.card ≤ ∑ x ∈ S, P.rootMultiplicity x := by
    calc
      S.card = ∑ x ∈ S, 1 := by simp
      _ ≤ _ := sum_le_sum hpos
  have hScard : 1 ≤ S.card := card_pos.mpr hS
  omega

/-- Summing any finite set of root multiplicities cannot exceed the full
multiset count of real roots. -/
theorem sum_rootMultiplicity_le_card_roots (P : ℝ[X]) (S : Finset ℝ) :
    (∑ x ∈ S, P.rootMultiplicity x) ≤ P.roots.card := by
  classical
  calc
    _ ≤ ∑ x ∈ S ∪ P.roots.toFinset, P.roots.count x := by
      simp only [Polynomial.count_roots]
      exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = _ := Multiset.sum_count_eq_card
      (fun x hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx))

/-- Polynomial Rolle's theorem, counting every real root with multiplicity. -/
theorem card_roots_le_derivative_card_roots_add_one (P : ℝ[X]) :
    P.roots.card ≤ P.derivative.roots.card + 1 := by
  classical
  by_cases hd : P.derivative = 0
  · have hp := Polynomial.eq_C_of_derivative_eq_zero hd
    rw [hp]
    simp
  by_cases hp : P = 0
  · simp [hp]
  by_cases hS : P.roots.toFinset.Nonempty
  · obtain ⟨Q,hQ,hQz,hbound⟩ := polynomial_multiplicity_rolle_samples P hp hd
      P.roots.toFinset hS (fun x hx => (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hx))
    have hsum : (∑ x ∈ P.roots.toFinset, P.rootMultiplicity x) = P.roots.card := by
      simpa only [Polynomial.count_roots] using Multiset.toFinset_sum_count_eq P.roots
    rw [hsum] at hbound
    exact hbound.trans (Nat.add_le_add_right (sum_rootMultiplicity_le_card_roots _ _) 1)
  · have hz : P.roots = 0 := by
      apply Multiset.eq_zero_iff_forall_not_mem.mpr
      intro x hx
      exact hS ⟨x,Multiset.mem_toFinset.mpr hx⟩
    simp [hz]

end MixedLoewner.KernelMoment
