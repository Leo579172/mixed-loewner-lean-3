import MixedLoewner.ArcCharges

/-! # Signed induction packets measured directly on physical Puiseux sheets -/
noncomputable section
open Complex Filter Finset Polynomial Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open Crossings

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.UnitCharges (S : System f n) (w : Fin S.sheets.length → ℤ) : Prop :=
  ∀ i, S.realSheet i → (S.oddRep i → w i = 1 ∨ w i = -1) ∧ (¬S.oddRep i → w i=0)

theorem GermPair.physical_unit_charges (A : GermPair) (Y : ℂ → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.Q.system.UnitCharges
      (A.Q.system.sliceWeight t (A.sliceField Y t)) := by
  filter_upwards [A.Q.slice_orders A.realOutputGerm] with t ht
  intro i hi
  let S := A.Q.system
  let m := (S.identicalSheets i).card
  let g := A.sliceField Y t
  let y := (S.sheets.get i (t:ℂ)).re
  have horder : RealOrderAt (fun x => (g x).re) m y := by simpa only [g,GermPair.sliceField,A.common] using ht i hi
  obtain ⟨ho,he⟩ := charge_of_real_order g m y horder
  constructor
  · rintro ⟨_,hrep,hm⟩
    simpa only [System.sliceWeight,hrep,if_true] using ho hm
  · intro hn
    by_cases hrep : A.Q.system.representative i = i
    · have hm : ¬Odd m := fun hh => hn ⟨hi,hrep,hh⟩
      simpa only [System.sliceWeight,hrep,if_true] using he hm
    · simp [System.sliceWeight,hrep]

private theorem sum_units {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℤ)
    (hw : ∀ i ∈ s, w i=1 ∨ w i= -1) :
    (∑ i ∈ s,w i) ≤ (s.card:ℤ) ∧ (∑ i ∈ s,w i)%2 = (s.card:ℤ)%2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hle,hmod⟩ := ih fun j hj => hw j (mem_insert_of_mem hj)
    rcases hw i (mem_insert_self _ _) with h | h <;>
      rw [sum_insert hi,card_insert_of_not_mem hi,Int.natCast_succ,h] <;> omega

theorem System.sum_oddPacket (S : System f n) {w : Fin S.sheets.length → ℤ} (hw : S.UnitCharges w)
    (b : ℕ → ℂ) (p : ℕ) :
    (∑ i ∈ S.oddPacket b p, w i) = ∑ i ∈ S.realPacket b p, w i := by
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  · intro i hi
    obtain ⟨hr,ho⟩ := mem_sdiff.mp hi
    exact (hw i (mem_filter.mp hr).2).2 (fun h => ho (mem_filter.mpr ⟨(mem_filter.mp hr).1,h⟩))
  · intro _ _
    rfl

/-- Both numerical packet conditions, size and parity, follow from the
signs of precisely the nonzero crossings. -/
def System.measuredPacket (S : System f n) {w : Fin S.sheets.length → ℤ} (hw : S.UnitCharges w)
    (b : ℕ → ℂ) (p : ℕ) (right : Bool) : SignedInduction.Packet :=
  let s := S.oddPacket b p
  let info := sum_units s w (fun i hi => (hw i (mem_filter.mp hi).2.1).1 (mem_filter.mp hi).2)
  ⟨s.card,∑ i ∈ S.realPacket b p, w i,right,S.sum_oddPacket hw b p ▸ info.1,S.sum_oddPacket hw b p ▸ info.2⟩

/-- The actual projected child contributes the required mass-parity site. -/
def PreparedGerm.measuredSite {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hR : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0)
    {w : Fin P.system.sheets.length → ℤ} (hw : P.system.UnitCharges w)
    (b : ℕ → ℝ) {p : ℕ} (hp : 0<p) (hb : b 0=0) (a : ℝ) (right : Bool) : SignedInduction.Site := by
  let B := nextCenter b p a
  let mass := (P.system.contactPacket (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1)).card
  let packet := P.system.measuredPacket hw (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1) right
  have hB : B 0=0 := by simp [B,nextCenter,hp.ne,hb]
  have he := P.odd_mass hR B (p := p+1) (Nat.succ_pos _) hB
  dsimp only [B] at he
  rw [nextCenter_coe] at he
  exact ⟨packet,mass,he.1,he.2.symm⟩

end MixedLoewner.PuiseuxSheets
