import MixedLoewner.ManuscriptPolynomialSites

/-! # Measured sums along an actual list of positive polynomial primitives

The newest polynomial is at the head of the list. Common sites are computed
from the list. The finite sum always uses only the present polynomial's real
roots. Thus F2 can start the induction before later polynomials are chosen.
-/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PolynomialSites.PrimitiveChain

open Drift

def head (P : ℝ[X]) (qs : List ℝ[X]) : ℝ[X] := qs.headD P

def kind : List ℝ[X] → ℝ → SiteKind
  | [], _ => .common
  | Q :: qs, a => nextKind (kind qs a) (Q.rootMultiplicity a)

/-- A finite list in the derivative relations of §5, with each integration
constant carried by its polynomial. -/
inductive Positive (P : ℝ[X]) : List ℝ[X] → Prop
  | nil : Positive P []
  | cons {qs : List ℝ[X]} {Q : ℝ[X]} {c : ℝ} :
      Positive P qs → 0 < c → Q.derivative = C c * head P qs → Positive P (Q::qs)

theorem row_properties {P : ℝ[X]} (hp : P ≠ 0) {qs : List ℝ[X]} (chain : Positive P qs) :
    head P qs ≠ 0 ∧ (head P qs).natDegree = P.natDegree + qs.length ∧
      posSign (head P qs).leadingCoeff = posSign P.leadingCoeff ∧
      ∀ a, orderAt (kind qs a) (P.rootMultiplicity a) qs.length ((head P qs).rootMultiplicity a)
        ∧ (kind qs a = .common → posSign (unitValue (head P qs) a) = posSign (unitValue P a)) := by
  induction chain with
  | nil => simp [head, kind, orderAt, hp]
  | @cons qs Q c _ hc hd ih =>
    obtain ⟨hn,deg,sg,loc⟩ := ih
    have hQ : Q ≠ 0 := fun he => mul_ne_zero (C_ne_zero.mpr hc.ne') hn (by simpa [he] using hd.symm)
    obtain ⟨nd,ns⟩ := pure_degree_sign hn hc hd
    refine ⟨hQ, by simp [head]; omega, ns.trans sg, ?_⟩
    intro a
    exact pure_next_order_sign hn hc hd a _ _ _ _ (loc a).1 (loc a).2

/-- On a nonempty list, precisely the common arguments are simultaneous
real zeros of every polynomial in the chain. -/
theorem kind_common (qs : List ℝ[X]) (a : ℝ) :
    kind qs a = .common ↔ ∀ Q ∈ qs, 0 < Q.rootMultiplicity a := by
  induction qs with
  | nil => simp [kind]
  | cons Q qs ih =>
    by_cases hz : Q.rootMultiplicity a = 0
    · rw [List.forall_mem_cons]
      simp only [kind,nextKind,hz,if_pos,reduceCtorEq,Nat.lt_irrefl,false_and]
    · have hpos := Nat.pos_of_ne_zero hz
      rw [List.forall_mem_cons, and_iff_right hpos, ← ih]
      cases h : kind qs a <;> simp [kind, nextKind, hz, h]

def total (P : ℝ[X]) (qs : List ℝ[X]) (charge : ℝ → ℤ) : ℤ :=
  ∑ a ∈ (head P qs).roots.toFinset, weight (kind qs a) (charge a) qs.length

/-- Common and private weights both vanish away from the roots of the
current row. Supports on two successive rows can therefore be united
locally and then reduced back to the new support. -/
theorem sum_on {P : ℝ[X]} {qs : List ℝ[X]} (nonempty : qs ≠ [])
    (S : Finset ℝ) (cover : (head P qs).roots.toFinset ⊆ S) (charge : ℝ → ℤ) :
    (∑ a ∈ S, weight (kind qs a) (charge a) qs.length) = total P qs charge := by
  cases qs with
  | nil => contradiction
  | cons Q qs =>
    apply Eq.symm (sum_subset cover ?_)
    intro a _ ha
    have hz : Q.rootMultiplicity a = 0 := by
      by_contra h
      have hh : a ∈ Q.roots.toFinset := by
        simpa [← Multiset.count_pos, count_roots] using Nat.pos_of_ne_zero h
      exact ha hh
    simp [kind, nextKind, hz, weight]

theorem initial_sum {P G : ℝ[X]} (charge : ℝ → ℤ) (D : ℤ)
    (hF2 : D = 1 + ∑ a ∈ G.roots.toFinset, (charge a - 1)) :
    D = 1 + total P [G] charge := by
  have he (a : ℝ) : kind [G] a = firstKind G a := by simp [kind, nextKind, firstKind]
  simpa only [total,head,List.headD_cons,he,List.length_cons,List.length_nil,Nat.zero_add] using
    first_weight_sum G.roots.toFinset Subset.rfl charge D hF2

/-- Propagate (2) with its canonical support. There is no fixed ambient set
of roots or assumption on the next row. -/
theorem extend {P Q : ℝ[X]} (hp : P ≠ 0) {qs : List ℝ[X]} (chain : Positive P qs)
    (nonempty : qs ≠ []) {c : ℝ} (hc : 0 < c) (hd : Q.derivative = C c * head P qs)
    (charge : ℝ → ℤ) (D : ℤ) (hstart : D ≤ (qs.length : ℤ) + total P qs charge)
    (hexit : ∀ a, kind qs a = .common → Q.rootMultiplicity a = 0 →
      charge a ≤ signedCap (P.rootMultiplicity a) qs.length (posSign (unitValue P a)) (posSign (unitValue Q a))) :
    D ≤ ((qs.length+1 : ℕ) : ℤ) + total P (Q::qs) charge := by
  obtain ⟨hn,_,_,loc⟩ := row_properties hp chain
  let S := (head P qs).roots.toFinset ∪ Q.roots.toFinset
  have start : D ≤ (qs.length : ℤ) + ∑ a ∈ S, weight (kind qs a) (charge a) qs.length := by
    rwa [sum_on nonempty S subset_union_left]
  have step := pure_weight_sum hn hc hd S Subset.rfl (kind qs) P.rootMultiplicity charge qs.length D
    start (fun a _ => (loc a).1) (fun a _ hcom hz => (loc a).2 hcom ▸ hexit a hcom hz)
  have reduce := sum_on (P := P) (qs := Q::qs) (by simp) S subset_union_right charge
  simpa only [← reduce,kind,List.length_cons] using step

end MixedLoewner.PolynomialSites.PrimitiveChain
