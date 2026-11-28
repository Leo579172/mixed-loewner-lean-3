import MixedLoewner.PhysicalSheetCharges
import MixedLoewner.FiniteContacts

/-! # First separation of actual distinct odd real sheets

Even contacts and copies of the same real germ are removed before choosing
a separation. Different surviving labels therefore have different convergent
series, and every child at the first splitting coefficient is strictly smaller.
-/
noncomputable section
open Filter Polynomial Complex Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.oddRep (S : System f n) (i : Fin S.sheets.length) :=
  S.realSheet i ∧ S.representative i = i ∧ Odd (S.identicalSheets i).card

def System.oddPacket (S : System f n) (b : ℕ → ℂ) (p : ℕ) :=
  (S.contactPacket b p).filter S.oddRep

theorem System.odd_child (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ) :
    S.oddPacket (nextCenter b p a) (p+1) =
      (S.oddPacket b p).filter (fun i => S.coefficients i p = a) := by
  ext i
  simp [System.oddPacket,S.child_packet,and_assoc,and_left_comm,and_comm]

theorem System.odd_distinct (S : System f n) {i j} (hi : S.oddRep i) (hj : S.oddRep j) :
    S.coefficients i = S.coefficients j ↔ i=j :=
  ⟨fun h => hi.2.1.symm.trans ((S.rep_congr h).trans hj.2.1),fun h => h ▸ rfl⟩

private theorem no_split_before (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    ∀ j < p, ¬ FiniteContacts.Splits S.coefficients (S.oddPacket b p) j := by
  rintro j hj ⟨i,hi,k,hk,hn⟩
  exact hn (((S.mem_packet _ _ _).mp (mem_filter.mp hi).1 j hj).trans
    ((S.mem_packet _ _ _).mp (mem_filter.mp hk).1 j hj).symm)

/-- Real center, first nontrivial coefficient, identical incoming odd packet,
and strict decrease of the number of sign-changing germs in every child. -/
theorem System.first_odd_split (S : System f n) (b : ℕ → ℝ) (p : ℕ)
    (hn : 1 < (S.oddPacket (fun j => (b j:ℂ)) p).card) :
    let bc := fun j => (b j:ℂ)
    ∃ (B : ℕ → ℝ) (q : ℕ), p ≤ q ∧ (∀ j<p, B j=b j) ∧
      (∀ j<q, ¬ FiniteContacts.Splits S.coefficients (S.oddPacket bc p) j) ∧
      FiniteContacts.Splits S.coefficients (S.oddPacket bc p) q ∧
      S.oddPacket (fun j => (B j:ℂ)) q = S.oddPacket bc p ∧
      ∀ a : ℂ, (S.oddPacket (nextCenter (fun j => (B j:ℂ)) q a) (q+1)).card <
        (S.oddPacket bc p).card := by
  let bc := fun j => (b j:ℂ)
  let U := S.oddPacket bc p
  obtain ⟨i,hi,k,hk,hne⟩ := Finset.one_lt_card.mp hn
  have hi' := (mem_filter.mp hi).2
  have hk' := (mem_filter.mp hk).2
  have hseq := (S.odd_distinct hi' hk').not.mpr hne
  have hs : ∃ q, FiniteContacts.Splits S.coefficients U q := by
    by_contra! hh
    apply hseq
    funext j
    by_contra he
    exact hh j ⟨i,hi,k,hk,he⟩
  let q := Nat.find hs
  have hq := Nat.find_spec hs
  have hlt (j : ℕ) (hj : j<q) : ¬FiniteContacts.Splits S.coefficients U j := Nat.find_min hs hj
  have hpq : p ≤ q := le_of_not_gt fun hh => no_split_before S bc p q hh hq
  let B (j : ℕ) := (S.coefficients i j).re
  have hb (j : ℕ) : (B j:ℂ)=S.coefficients i j :=
    conj_eq_iff_re.mp (conj_eq_iff_im.mpr (S.real_coeff i hi'.1 j))
  have pref (j : ℕ) (hj : j<p) : B j=b j :=
    congrArg Complex.re ((S.mem_packet _ _ _).mp (mem_filter.mp hi).1 j hj)
  have hU : S.oddPacket (fun j => (B j:ℂ)) q = U := by
    ext r
    simp only [U,System.oddPacket,mem_filter,S.mem_packet]
    apply and_congr_left
    intro hr
    constructor
    · intro he j hj
      rw [he j (hj.trans_le hpq),pref j hj]
    · intro he j hj
      rw [hb]
      by_contra hne'
      exact hlt j hj ⟨r,mem_filter.mpr ⟨(S.mem_packet _ _ _).mpr he,hr⟩,i,hi,hne'⟩
  refine ⟨B,q,hpq,pref,hlt,hq,hU,fun a => ?_⟩
  rw [S.odd_child,hU]
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩)
  intro he
  obtain ⟨i',h1,j',h2,h3⟩ := hq
  rw [← he] at h1 h2
  exact h3 ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)

end MixedLoewner.PuiseuxSheets
