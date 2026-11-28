import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-! Finite separation of any finite family of ramified coefficient series.
An index labels a sheet, so several sheets may carry identical series.
The existence of Puiseux parametrizations for a given germ is separate. -/

namespace MixedLoewner.FiniteContacts

variable {ι K : Type*} [DecidableEq K] (a : ι → ℕ → K)

/-- Two sheets in a packet differ in coefficient number p. -/
def Splits (S : Finset ι) (p : ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, a i p ≠ a j p

def fiber (S : Finset ι) (p : ℕ) (i : ι) : Finset ι :=
  S.filter (fun j => a j p = a i p)

theorem fiber_proper {S : Finset ι} {p : ℕ} (h : Splits a S p) (i : ι) :
    fiber a S p i ⊂ S := by
  have hsub : fiber a S p i ⊆ S := Finset.filter_subset _ _
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  obtain ⟨j, hj, k, hk, hne⟩ := h
  rw [← heq] at hj hk
  exact hne ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)

theorem child_split_later {S : Finset ι} {i : ι} {p q : ℕ}
    (first : ∀ n < p, ¬ Splits a S n) (next : Splits a (fiber a S p i) q) : p < q := by
  obtain ⟨j, hj, k, hk, hne⟩ := next
  obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
  obtain ⟨hkS, hkp⟩ := Finset.mem_filter.mp hk
  rcases lt_trichotomy q p with h | he | h
  · exact False.elim ((first q h) ⟨j, hjS, k, hkS, hne⟩)
  · subst q
    exact False.elim (hne (hjp.trans hkp.symm))
  · exact h

/-- A finite separation at actual first differing coefficients. At a leaf,
all sheet series agree identically. Each child retains all sheets with its
coefficient, including repetitions. -/
inductive Tree : Finset ι → Prop where
  | leaf (S : Finset ι) (identical : ∀ i ∈ S, ∀ j ∈ S, a i = a j) : Tree S
  | fork (S : Finset ι) (p : ℕ) (witness : Splits a S p)
      (first : ∀ n < p, ¬ Splits a S n)
      (children : ∀ i ∈ S, Tree (fiber a S p i)) : Tree S

theorem exists_tree (S : Finset ι) : Tree a S := by
  classical
  by_cases split : ∃ n, Splits a S n
  · let p := Nat.find split
    have hp : Splits a S p := Nat.find_spec split
    apply Tree.fork S p hp (fun n hn => Nat.find_min split hn)
    intro i _
    have hsize : (fiber a S p i).card < S.card := Finset.card_lt_card (fiber_proper a hp i)
    exact exists_tree (fiber a S p i)
  · apply Tree.leaf
    intro i hi j hj
    funext n
    apply Classical.byContradiction
    intro hn
    exact split ⟨n, i, hi, j, hj, hn⟩
termination_by S.card

end MixedLoewner.FiniteContacts
