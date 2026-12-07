import MixedLoewner.ScalarMonodromy

/-! # The local-to-global weighted zero sums

A nonzero value has zero multiplicity credit. Thus the union of the input
and output zero sets may be used as one index set for all local replacements.
The numerical lemmas are the exact low- and high-order weights in §14.4.
-/
noncomputable section
open Set Finset
open scoped BigOperators
namespace MixedLoewner.Analytic
open Crossings

theorem scalar_credit_eq_zero_of_ne {g : ℝ→ℝ} {t : ℝ} (N : ℕ)
    (hJ : Nonempty (ScalarJet g t)) (hne : g t≠0) :
    tangentCredit N (scalarData g t).1=0 := by
  obtain ⟨J⟩ := hJ
  rw [J.data,J.order_zero.mpr hne]
  simp [tangentCredit]

theorem tangentCredit_low (N k m : ℕ) (hm : m≤k) :
    tangentCredit (N+k) m=(m:ℤ) := by
  unfold tangentCredit
  push_cast
  omega

theorem parity_le_tangentCredit (N l : ℕ) (hN : 0<N) (hl : l≤2*N-1) :
    (l%2:ℕ)≤tangentCredit N l := by
  unfold tangentCredit
  have hp : l%2≤l := Nat.mod_le _ _
  have ht : l%2<2 := Nat.mod_lt _ (by decide)
  omega

/-- Adding output-zero centers does not alter the input weighted sum. -/
theorem sum_credit_union_left (g : ℝ→ℝ) (N : ℕ) (G H : Finset ℝ)
    (hJ : ∀t∈G∪H,Nonempty (ScalarJet g t))
    (outside : ∀t∈H,t∉G → g t≠0) :
    (∑t∈G∪H,tangentCredit N (scalarData g t).1)=
      ∑t∈G,tangentCredit N (scalarData g t).1 := by
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro t ht hn
  exact scalar_credit_eq_zero_of_ne N (hJ t ht)
    (outside t ((Finset.mem_union.mp ht).resolve_left hn) hn)

/-- Adding input-zero centers does not alter the output weighted sum. -/
theorem sum_credit_union_right (h : ℝ→ℝ) (N : ℕ) (G H : Finset ℝ)
    (hJ : ∀t∈G∪H,Nonempty (ScalarJet h t))
    (outside : ∀t∈G,t∉H → h t≠0) :
    (∑t∈G∪H,tangentCredit N (scalarData h t).1)=
      ∑t∈H,tangentCredit N (scalarData h t).1 := by
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro t ht hn
  exact scalar_credit_eq_zero_of_ne N (hJ t ht)
    (outside t ((Finset.mem_union.mp ht).resolve_right hn) hn)

/-- The convenient exact-zero-set version of both union identities. -/
theorem sum_credit_union_of_zero_sets (g h : ℝ→ℝ) (M N : ℕ)
    (C : Set ℝ) (G H : Finset ℝ)
    (jg : ∀t∈C,Nonempty (ScalarJet g t)) (jh : ∀t∈C,Nonempty (ScalarJet h t))
    (hG : ∀t,t∈G ↔ t∈C ∧ g t=0) (hH : ∀t,t∈H ↔ t∈C ∧ h t=0) :
    (∑t∈G∪H,tangentCredit M (scalarData g t).1)=
      (∑t∈G,tangentCredit M (scalarData g t).1) ∧
    (∑t∈G∪H,tangentCredit N (scalarData h t).1)=
      ∑t∈H,tangentCredit N (scalarData h t).1 := by
  have inside (t : ℝ) (ht : t∈G∪H) : t∈C := by
    rcases Finset.mem_union.mp ht with ht|ht
    · exact ((hG t).mp ht).1
    · exact ((hH t).mp ht).1
  constructor
  · exact sum_credit_union_left g M G H (fun t ht=>jg t (inside t ht))
      (fun t ht hn hz=>hn ((hG t).mpr ⟨((hH t).mp ht).1,hz⟩))
  · exact sum_credit_union_right h N G H (fun t ht=>jh t (inside t ht))
      (fun t ht hn hz=>hn ((hH t).mpr ⟨((hG t).mp ht).1,hz⟩))

end MixedLoewner.Analytic
