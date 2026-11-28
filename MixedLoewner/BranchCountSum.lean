import MixedLoewner.SheetDepth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Counting sheets from their slice points and multiplicities -/

namespace Finset

/-- Two finite collections have the same cardinality when they determine the
same set of values and the multiplicities agree at each value. -/
theorem card_eq_of_fiber_counts {α β γ : Type*} [DecidableEq γ]
    {A : Finset α} {B : Finset β} {f : α → γ} {g : β → γ}
    (image_eq : A.image f = B.image g)
    (fiber_eq : ∀ y ∈ A.image f,
      (A.filter (fun i => f i = y)).card = (B.filter (fun j => g j = y)).card) :
    A.card = B.card := by
  calc
    A.card = ∑ y ∈ A.image f, (A.filter (fun i => f i = y)).card :=
      card_eq_sum_card_image f A
    _ = ∑ y ∈ A.image f, (B.filter (fun j => g j = y)).card := sum_congr rfl fiber_eq
    _ = B.card := by rw [image_eq, ← card_eq_sum_card_image g B]

end Finset

namespace MixedLoewner.PuiseuxSheets
open Polynomial

/-- At a slice on which different germs give different ordinates, the fiber
through a real sheet consists exactly of all copies of its germ. -/
theorem System.realPacket_fiber_eq_identicalSheets {f : ℂ → ℂ[X]} {n : ℕ}
    (S : System f n) {b : ℕ → ℂ} {p : ℕ} {i : Fin S.sheets.length}
    (hi : i ∈ S.realPacket b p) {γ : Type*} [DecidableEq γ] (v : Fin S.sheets.length → γ)
    (hv : ∀ j ∈ S.realPacket b p, v j = v i ↔ S.coefficients j = S.coefficients i) :
    (S.realPacket b p).filter (fun j => v j = v i) = S.identicalSheets i := by
  classical
  ext j
  constructor
  · rintro hj
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv j hr).mp he⟩
  · intro hj
    have he := (Finset.mem_filter.mp hj).2
    have hr : j ∈ S.realPacket b p := by
      obtain ⟨hpi, hri⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨(S.mem_packet _ _ _).mpr ?_, (S.realSheet_iff _).mpr ?_⟩
      · intro k hk
        exact (congrFun he k).trans ((S.mem_packet _ _ _).mp hpi k hk)
      · intro k
        rw [congrFun he k]
        exact S.real_coeff i hri k
    exact Finset.mem_filter.mpr ⟨hr, (hv j hr).mpr he⟩

end MixedLoewner.PuiseuxSheets
