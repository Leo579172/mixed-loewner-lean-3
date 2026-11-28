import MixedLoewner.MeasuredPrimitiveRow
import MixedLoewner.ManuscriptPolynomialSites

/-! # Initial, positive primitive, and constant steps on measured chart rows

All child estimates are derived from the smaller-packet induction hypothesis
or from size and parity. The rank witnesses use the physical child at each
actual real zero.
-/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Drift PolynomialSites
variable {D : MeasuredChart} {Y : ℂ → ℝ} {t : ℝ} {L k : ℕ}
variable {W : MeasuredChart → ℕ → Bool → Prop}

theorem PrimitiveRow.first {G : ℝ[X]} {α : ℝ} (hα : 0 < α) (hd : G.derivative = C α * D.face)
    (hF2 : D.measure Y t = 1 + ∑ a ∈ G.roots.toFinset, ((D.child a).measure Y t - 1)) :
    PrimitiveRow D Y t 1 G (firstKind G) := by
  have hn : G ≠ 0 := fun he => mul_ne_zero (C_ne_zero.mpr hα.ne') D.face_ne (by simpa [he] using hd.symm)
  obtain ⟨deg,sg⟩ := pure_degree_sign D.face_ne hα hd
  exact ⟨hn,deg,sg,fun a => (first_order_sign D.face_ne hα hd a).1,
    fun a => (first_order_sign D.face_ne hα hd a).2,
    fun S cover => (first_weight_sum S cover (fun a => (D.child a).measure Y t) (D.measure Y t) hF2).le⟩

theorem PrimitiveRow.pure {A C' : ℝ[X]} {α : ℝ} {kind : ℝ → SiteKind}
    (row : PrimitiveRow D Y t k A kind)
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (grants : D.ChildGrants W Y t L) (hk : 0 < k) (budget : k ≤ L)
    (hα : 0 < α) (hd : C'.derivative = C α * A)
    (exitAt : ∀ a, kind a = .common → C'.rootMultiplicity a = 0 → k < (D.child a).oddCount →
      W (D.child a) k (posSign (unitValue C' a))) :
    PrimitiveRow D Y t (k+1) C' (fun a => nextKind (kind a) (C'.rootMultiplicity a)) := by
  classical
  have hn : C' ≠ 0 := fun he => mul_ne_zero (C_ne_zero.mpr hα.ne') row.nonzero (by simpa [he] using hd.symm)
  obtain ⟨deg,sg⟩ := pure_degree_sign row.nonzero hα hd
  have loc (a : ℝ) := pure_next_order_sign row.nonzero hα hd a _ _ _ _ (row.order a) (row.side a)
  refine ⟨hn,by rw [deg,row.degree]; omega,sg.trans row.sign,fun a => (loc a).1,fun a => (loc a).2,?_⟩
  intro S cover
  let T := A.roots.toFinset ∪ S
  have cov : A.roots.toFinset ∪ C'.roots.toFinset ⊆ T := union_subset subset_union_left (cover.trans subset_union_right)
  have hl := pure_weight_sum row.nonzero hα hd T cov kind D.face.rootMultiplicity
    (fun a => (D.child a).measure Y t) k (D.measure Y t) (row.bound T subset_union_left)
    (fun a _ => row.order a) (fun a _ hcom hz => by
      rw [row.side a hcom]
      exact grant_at_multiplicity unit grants a k _ hk budget (exitAt a hcom hz))
  have he := sum_subset (show S ⊆ T from subset_union_right)
    (f := fun a => weight (nextKind (kind a) (C'.rootMultiplicity a)) ((D.child a).measure Y t) (k+1))
    (fun a _ ha => by
      have hz : C'.rootMultiplicity a = 0 := by
        by_contra h
        apply ha
        apply cover
        simpa [← Multiset.count_pos, count_roots] using Nat.pos_of_ne_zero h
      simp [nextKind, hz, weight])
  rwa [← he] at hl

theorem PrimitiveRow.stop {A : ℝ[X]} {kind : ℝ → SiteKind} {s w : Bool}
    (row : PrimitiveRow D Y t k A kind)
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (grants : D.ChildGrants W Y t L) (hk : 0 < k) (budget : k ≤ L) (lead : k = L → s = w)
    (childAt : ∀ a, kind a = .common → k < (D.child a).oddCount → W (D.child a) k s) :
    D.SliceCap Y t L w := by
  let c : ℝ := if s then 1 else -1
  have hc : c ≠ 0 := by cases s <;> norm_num [c]
  have sign : posSign c = s := by cases s <;> norm_num [c,posSign]
  let S := A.roots.toFinset
  have hclose := constant_stop row.nonzero hc S Subset.rfl kind D.face.rootMultiplicity
    (fun a => (D.child a).measure Y t) k (D.measure Y t) (row.bound S Subset.rfl)
    (fun a _ => row.order a) (fun a _ hcom => by
      rw [row.side a hcom,sign]
      exact grant_at_multiplicity unit grants a k s hk budget (childAt a hcom))
  rw [row.degree,row.sign,sign] at hclose
  have parity := D.packet_face_degree.2
  have mod_eq : (D.face.natDegree+k)%2=(D.oddCount+k)%2 := by omega
  apply SignedInduction.relax_rank (D.packet t Y unit) k L s w budget lead
  simpa only [packet, signedCap,productJump,Nat.add_zero,mod_eq] using hclose

end MixedLoewner.PuiseuxSheets.MeasuredChart
