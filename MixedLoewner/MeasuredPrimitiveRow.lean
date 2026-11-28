import MixedLoewner.IndexedPolynomialDrift
import MixedLoewner.ManuscriptMeasuredInduction

/-! # The signed induction on physical child charges

A primitive row carries (2) on every finite set containing its real roots.
This permits auxiliary polynomials with new real roots at the next step.
All assignments below concern the actual child chart at the real site. -/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Drift PolynomialSites

variable {D : MeasuredChart} {Y : ℂ → ℝ} {t : ℝ} {L k : ℕ}
variable {W : MeasuredChart → ℕ → Bool → Prop}

theorem child_arc_le_multiplicity (D : MeasuredChart) (a : ℝ) :
    (D.child a).oddCount ≤ D.face.rootMultiplicity a := by
  have hm := (D.P.odd_mass D.realGerm (D.child a).b (p := D.p+1) (Nat.succ_pos _) (D.child a).tangent).1
  change (D.P.system.oddPacket (D.child a).bc (D.p+1)).card ≤
    (D.P.system.contactPacket (D.child a).bc (D.p+1)).card at hm
  have he : (D.child a).bc = nextCenter D.bc D.p (a:ℂ) := nextCenter_coe D.b D.p a
  rw [he,← D.P.system.child_card D.bc D.p _ D.P.nonzeroUnit,← D.face_map] at hm
  rw [oddCount,he]
  exact hm.trans_eq (eq_rootMultiplicity_map Complex.ofRealHom.injective (p := D.face) a).symm

theorem packet_face_degree (D : MeasuredChart) :
    D.oddCount ≤ D.face.natDegree ∧ D.oddCount%2 = D.face.natDegree%2 := by
  have he := (D.P.real_face D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent).choose_spec.2
  obtain ⟨hs,hp⟩ := D.P.odd_mass D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent
  exact ⟨hs.trans_eq he.symm,hp.trans (congrArg (·%2) he.symm)⟩

/-- The induction hypothesis or the small-child bound supplies the estimate
with the root multiplicity and the right sign occurring in (3). -/
theorem grant_at_multiplicity
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (grants : D.ChildGrants W Y t L) (a : ℝ) (j : ℕ) (s : Bool) (hj : 0<j)
    (budget : j≤L) (assign : j<(D.child a).oddCount → W (D.child a) j s) :
    (D.child a).measure Y t ≤ signedCap (D.face.rootMultiplicity a) j
      (posSign (unitValue D.face a)) s := by
  have h : (D.child a).SliceCap Y t j s := by
    by_cases few : (D.child a).oddCount ≤ j
    · let pkt := (D.child a).packet t Y unit
      exact SignedInduction.cap_of_charge_le pkt j s (pkt.sizeBound.trans (by exact_mod_cast few))
    · exact grants a j s hj budget (lt_of_not_ge few) (assign (lt_of_not_ge few))
  have hp := D.child_arc_parity a
  change (D.child a).oddCount % 2 = D.face.rootMultiplicity a % 2 at hp
  have hp' : ((D.child a).oddCount+j)%2 = (D.face.rootMultiplicity a+j)%2 := by omega
  simpa only [SliceCap,signedCap,productJump,D.child_face_unit,hp'] using h

/-- The information retained after `k` positive primitive comparisons. -/
structure PrimitiveRow (D : MeasuredChart) (Y : ℂ → ℝ) (t : ℝ) (k : ℕ) (A : ℝ[X])
    (kind : ℝ → SiteKind) : Prop where
  nonzero : A ≠ 0
  degree : A.natDegree = D.face.natDegree+k
  sign : posSign A.leadingCoeff = posSign D.face.leadingCoeff
  order : ∀ a, orderAt (kind a) (D.face.rootMultiplicity a) k (A.rootMultiplicity a)
  side : ∀ a, kind a = .common → posSign (unitValue A a) = posSign (unitValue D.face a)
  bound : ∀ S : Finset ℝ, A.roots.toFinset ⊆ S →
    D.measure Y t ≤ (k : ℤ) + ∑ a ∈ S, weight (kind a) ((D.child a).measure Y t) k

/-- Nonzero drift branch of the proper-split proof. All exits are physical
rank assignments at their child, needed only when its size exceeds that rank. -/
theorem PrimitiveRow.drift {A C R : ℝ[X]} {α : ℝ} {kind : ℝ → SiteKind} {w : Bool}
    (row : PrimitiveRow D Y t k A kind)
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (grants : D.ChildGrants W Y t L) (hk : 0<k)
    (hR : R≠0) (hα : 0≤α) (hd : C.derivative=Polynomial.C α*A+R)
    (budget : k+R.natDegree+1≤L) (lead : k+R.natDegree+1=L → posSign R.leadingCoeff=w)
    (exitAt : C≠0 → ∀ a, kind a=.common → C.rootMultiplicity a=0 → k<(D.child a).oddCount →
      W (D.child a) k (posSign (unitValue C a)))
    (childAt : ∀ a, kind a=.common → 0<C.rootMultiplicity a →
      R.rootMultiplicity a<A.rootMultiplicity a → k+R.rootMultiplicity a+1<(D.child a).oddCount →
      W (D.child a) (k+R.rootMultiplicity a+1) (posSign (unitValue R a))) :
    D.SliceCap Y t L w := by
  classical
  let pkt := D.packet t Y unit
  by_cases small : A.natDegree ≤ R.natDegree
  · exact drift_size_termination pkt D.face A R k L w D.packet_face_degree.1 row.degree small budget
  have cases' : α=0 ∨ 0<α ∧ R.natDegree<A.natDegree := by
    by_cases hz : α=0
    · exact Or.inl hz
    · exact Or.inr ⟨lt_of_le_of_ne hα (Ne.symm hz),lt_of_not_ge small⟩
  have hcD : C.derivative ≠ 0 := by
    rcases cases' with ha|⟨ha,hh⟩
    · simpa [hd,ha] using hR
    · have hdeg : (Polynomial.C α*A).natDegree=A.natDegree :=
        natDegree_C_mul_of_mul_ne_zero (mul_ne_zero ha.ne' (leadingCoeff_ne_zero.mpr row.nonzero))
      intro zeroD
      have heq : Polynomial.C α*A = -R := eq_neg_of_add_eq_zero_left (hd ▸ zeroD)
      have hn := congrArg natDegree heq
      rw [hdeg,natDegree_neg] at hn
      omega
  have hC : C≠0 := fun hc => hcD (by simp [hc])
  let S := (A.roots.toFinset ∪ C.roots.toFinset) ∪ R.roots.toFinset
  have ac : A.roots.toFinset ∪ C.roots.toFinset ⊆ S := subset_union_left
  have cr : C.roots.toFinset ∪ R.roots.toFinset ⊆ S :=
    union_subset (subset_union_right.trans ac) subset_union_right
  apply SignedInduction.relax_rank pkt _ L _ w budget lead
  apply signed_drift_termination row.nonzero hR hd cases' S ac cr k D.oddCount
    (D.measure Y t) (fun a => weight (kind a) ((D.child a).measure Y t) k)
    row.degree D.packet_face_degree.2 row.sign (row.bound S (subset_union_left.trans ac))
  intro a _
  have hsize := ((D.child a).packet t Y unit).sizeBound
  apply indexed_drift_local row.nonzero hC hR hα hd a (kind a) (D.face.rootMultiplicity a) k
    ((D.child a).measure Y t) hk
    (hsize.trans (by exact_mod_cast D.child_arc_le_multiplicity a)) (row.order a)
  · intro common hc
    rw [row.side a common]
    exact grant_at_multiplicity unit grants a k _ hk (by omega) (exitAt hC a common hc)
  · intro common hc hr
    rw [row.side a common]
    have mult : R.rootMultiplicity a ≤ R.natDegree := by simpa using sum_rootMultiplicity_le ({a} : Finset ℝ) R
    exact grant_at_multiplicity unit grants a _ _ (by omega) (by omega) (childAt a common hc hr)

end MixedLoewner.PuiseuxSheets.MeasuredChart
