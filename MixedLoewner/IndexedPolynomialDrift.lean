import MixedLoewner.PolynomialExterior
import MixedLoewner.ManuscriptPolynomialSites
import MixedLoewner.SignedInduction

/-! # Summation of the drift estimate on the actual real roots

At a distinguishing split the index set consists of genuine abscissas, including
the zeros private to either auxiliary polynomial. The local and exterior jumps
are therefore summed over exactly the same finite set. -/

noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PolynomialSites
open Drift

/-- The drift inequality (3) of §5, summed on one real set containing the
three root supports. Root multiplicities of the drift are paid for by its
ordinary degree. -/
theorem summed_drift_on_roots {A C R : ℝ[X]} {α : ℝ} (hA : A ≠ 0) (hR : R ≠ 0)
    (hd : C.derivative = Polynomial.C α * A + R)
    (caseSplit : α = 0 ∨ 0 < α ∧ R.natDegree < A.natDegree)
    (S : Finset ℝ) (covA : A.roots.toFinset ∪ C.roots.toFinset ⊆ S)
    (covR : C.roots.toFinset ∪ R.roots.toFinset ⊆ S)
    (charge : ℝ → ℤ)
    (localBound : ∀ a ∈ S, charge a ≤ faceJump A C a +
      (R.rootMultiplicity a : ℤ) + faceJump C R a) :
    ∑ a ∈ S, charge a ≤ (R.natDegree : ℤ) + 1 +
      productJump A.natDegree (R.natDegree + 1)
        (posSign A.leadingCoeff) (posSign R.leadingCoeff) := by
  classical
  have hsum := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib] at hsum
  have hcost : ∑ a ∈ S, (R.rootMultiplicity a : ℤ) ≤ (R.natDegree : ℤ) := by
    exact_mod_cast sum_rootMultiplicity_le S R
  have hext := drift_exterior hA hR hd caseSplit S covA covR
  omega

/-- Termination at a nonzero residual polynomial, including the parity
correction in the rank transmitted at infinity. The accumulated budget
`prefix` is precisely the left side of (2) after the earlier pure steps. -/
theorem signed_drift_termination {F A C R : ℝ[X]} {α : ℝ} (hA : A ≠ 0) (hR : R ≠ 0)
    (hd : C.derivative = Polynomial.C α * A + R)
    (caseSplit : α = 0 ∨ 0 < α ∧ R.natDegree < A.natDegree)
    (S : Finset ℝ) (covA : A.roots.toFinset ∪ C.roots.toFinset ⊆ S)
    (covR : C.roots.toFinset ∪ R.roots.toFinset ⊆ S)
    (k mass : ℕ) (D : ℤ) (weightAt : ℝ → ℤ)
    (degree : A.natDegree = F.natDegree + k)
    (parity : mass % 2 = F.natDegree % 2)
    (direction : posSign A.leadingCoeff = posSign F.leadingCoeff)
    (hprefix : D ≤ (k : ℤ) + ∑ a ∈ S, weightAt a)
    (localBound : ∀ a ∈ S, weightAt a ≤ faceJump A C a +
      (R.rootMultiplicity a : ℤ) + faceJump C R a) :
    D ≤ signedCap mass (k + R.natDegree + 1) (posSign F.leadingCoeff)
      (posSign R.leadingCoeff) := by
  have h := summed_drift_on_roots hA hR hd caseSplit S covA covR weightAt localBound
  have hp : (A.natDegree + (R.natDegree + 1)) % 2 =
      (mass + (k + R.natDegree + 1)) % 2 := by omega
  simp only [signedCap, productJump, direction, hp, Nat.cast_add, Nat.cast_one] at h ⊢
  omega

/-- Pointwise (3) on the actual polynomials. The only estimates supplied at a
common zero are the smaller-packet bounds at the two ranks specified by M6. -/
theorem indexed_drift_local {A C R : ℝ[X]} {α : ℝ} (hA : A ≠ 0) (hC : C ≠ 0)
    (hR : R ≠ 0) (hα : 0 ≤ α) (hd : C.derivative = Polynomial.C α * A + R)
    (a : ℝ) (site : Drift.SiteKind) (m k : ℕ) (charge : ℤ)
    (hk : 1 ≤ k) (size : charge ≤ (m : ℤ))
    (hord : match site with
      | .common => A.rootMultiplicity a = m+k
      | .privateZero => 0 < A.rootMultiplicity a
      | .outside => A.rootMultiplicity a = 0)
    (exitAt : site = .common → C.rootMultiplicity a = 0 →
      charge ≤ signedCap m k (posSign (unitValue A a)) (posSign (unitValue C a)))
    (childAt : site = .common → 0 < C.rootMultiplicity a →
      R.rootMultiplicity a < A.rootMultiplicity a →
      charge ≤ signedCap m (k+R.rootMultiplicity a+1)
        (posSign (unitValue A a)) (posSign (unitValue R a))) :
    weight site charge k ≤ faceJump A C a + (R.rootMultiplicity a : ℤ) + faceJump C R a := by
  have tne {p : ℝ[X]} (hp : p ≠ 0) : taylor a p ≠ 0 :=
    fun h => hp (taylor_injective a (h.trans (map_zero _).symm))
  rw [faceJump_eq_productJump hA hC, faceJump_eq_productJump hC hR]
  have h := PolynomialDrift.polynomialPointwise a α A C R site k m charge hα
    (tne hC) (tne hR) hd hk size
  simp only [taylor_order hA, taylor_order hC, taylor_order hR, taylor_sign hA,
    taylor_sign hC, taylor_sign hR] at h
  exact h hord exitAt childAt

/-- The easy degree branch in the drift case includes a comparison polynomial
which vanishes identically. -/
theorem drift_size_termination (p : SignedInduction.Packet) (F A R : ℝ[X])
    (k L : ℕ) (γ : Bool) (size : p.arcs ≤ F.natDegree)
    (degree : A.natDegree = F.natDegree + k) (small : A.natDegree ≤ R.natDegree)
    (budget : k + R.natDegree + 1 ≤ L) :
    p.charge ≤ signedCap p.arcs L p.rightSign γ := by
  apply SignedInduction.cap_of_charge_le
  have := p.sizeBound
  omega

end MixedLoewner.PolynomialSites
