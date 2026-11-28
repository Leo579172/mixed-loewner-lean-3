import MixedLoewner.MeasuredSplit
import MixedLoewner.EvenRootSign

/-! # Proper measured children and transport of signed packets across common real coefficients -/
noncomputable section
open Filter Polynomial Complex Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites

private theorem contact_congr {s b c : ℕ → ℂ} {p : ℕ} (h : ∀ j<p, b j=c j) :
    contact s b p = contact s c p := by
  have le {b c : ℕ → ℂ} (he : ∀ j<p, b j=c j) : contact s b p ≤ contact s c p := by
    by_contra! hlt
    have hcp := hlt.trans_le (contact_le s b p)
    exact differ_at_contact hcp ((agree_before hlt).trans (he _ hcp))
  exact le_antisymm (le h) (le fun j hj => (h j hj).symm)

theorem System.contactFace_congr {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) {b c : ℕ → ℂ} (p : ℕ)
    (he : ∀ j<p, b j=c j) : S.contactFace b p = S.contactFace c p := by
  have hc (i : Fin S.sheets.length) : contact (S.coefficients i) b p = contact (S.coefficients i) c p :=
    contact_congr he
  have hconst : S.outsideConstant b p = S.outsideConstant c p := by
    unfold System.outsideConstant
    simp_rw [hc]
    apply Finset.prod_congr rfl
    intro i hi
    have hk := lt_of_le_of_ne (contact_le (S.coefficients i) c p) (mem_filter.mp hi).2
    rw [he _ hk]
  simp only [System.contactFace,hconst,System.contactPacket,hc]

theorem System.packet_mono {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) (b : ℕ → ℂ) {p q : ℕ} (hp : p≤q) :
    S.oddPacket b q ⊆ S.oddPacket b p := by
  intro i hi
  obtain ⟨hc,ho⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(S.mem_packet _ _ _).mpr (fun j hj => (S.mem_packet _ _ _).mp hc j (hj.trans_le hp)),ho⟩

namespace MeasuredChart
variable (D : MeasuredChart)

def child (a : ℝ) : MeasuredChart where
  F := D.F
  P := D.P
  realGerm := D.realGerm
  b := nextCenter D.b D.p a
  p := D.p+1
  positive := D.positive.trans (Nat.lt_succ_self _)
  tangent := by simp [nextCenter,(by have := D.positive; omega : 0 ≠ D.p),D.tangent]

theorem child_face_unit (a : ℝ) : (D.child a).face.leadingCoeff = unitValue D.face a := by
  have he := (D.child a).face_map
  change _ = C _ * D.P.system.contactFace (fun j => ((nextCenter D.b D.p a j : ℝ):ℂ)) (D.p+1) at he
  rw [nextCenter_coe] at he
  exact D.P.system.unit_child D.P.nonzeroUnit D.bc D.p a D.face_map he

theorem child_arc_parity (a : ℝ) :
    (D.P.system.oddPacket (D.child a).bc (D.p+1)).card%2 = D.face.rootMultiplicity a%2 := by
  have hm := (D.P.odd_mass D.realGerm (D.child a).b (p := D.p+1) (Nat.succ_pos _) (D.child a).tangent).2
  change (D.P.system.oddPacket (D.child a).bc (D.p+1)).card%2 =
    (D.P.system.contactPacket (D.child a).bc (D.p+1)).card%2 at hm
  have he : (D.child a).bc = nextCenter D.bc D.p (a:ℂ) := nextCenter_coe D.b D.p a
  rw [he,← D.P.system.child_card D.bc D.p _ D.P.nonzeroUnit,← D.face_map] at hm
  rw [he]
  exact hm.trans (congrArg (·%2) (eq_rootMultiplicity_map ofRealHom.injective (p := D.face) a).symm)

theorem child_same_sign (a : ℝ)
    (only : ∀ i ∈ D.P.system.oddPacket D.bc D.p, D.P.system.coefficients i D.p = (a:ℂ)) :
    posSign (D.child a).face.leadingCoeff = posSign D.face.leadingCoeff := by
  rw [D.child_face_unit]
  apply unit_sign_of_other_orders_even D.face D.face_ne
  intro z hz
  have empty : D.P.system.oddPacket (D.child z).bc (D.p+1) = ∅ := by
    have he : (D.child z).bc = nextCenter D.bc D.p (z:ℂ) := nextCenter_coe D.b D.p z
    rw [he,D.P.system.odd_child]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hz (ofReal_injective (he.symm.trans (only i hi)))
  have h := D.child_arc_parity z
  rw [empty,Finset.card_empty] at h
  exact Nat.even_iff.mpr h.symm

end MeasuredChart
end MixedLoewner.PuiseuxSheets
