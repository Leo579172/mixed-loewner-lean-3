import MixedLoewner.CyclicRolle

/-! # Disjoint gap roots in finite and cyclic Rolle counting -/
noncomputable section
open Set
namespace MixedLoewner.Analytic

/-- No member of a finite ordered set lies strictly between consecutive
members of its canonical increasing enumeration. -/
theorem not_mem_of_between_orderEmbOfFin (S : Finset ℝ) {n : ℕ}
    (hcard : S.card = n+1) (i : Fin n) {y : ℝ}
    (hy : y ∈ Ioo (S.orderEmbOfFin hcard i.castSucc)
      (S.orderEmbOfFin hcard i.succ)) : y ∉ S := by
  intro hm
  have hr : y ∈ Set.range (S.orderEmbOfFin hcard) := by
    rw [S.range_orderEmbOfFin hcard]
    exact hm
  obtain ⟨j,hj⟩ := hr
  have hleft : i.castSucc < j := (S.orderEmbOfFin hcard).lt_iff_lt.mp (hj ▸ hy.1)
  have hright : j < i.succ := (S.orderEmbOfFin hcard).lt_iff_lt.mp (hj ▸ hy.2)
  have hl : i.val < j.val := hleft
  have hr : j.val < i.val+1 := hright
  omega

/-- Finite Rolle with every newly selected root outside the input sample. -/
theorem finite_rolle_samples_disjoint (f : ℝ → ℝ) {a b : ℝ} (n : ℕ)
    (hc : ContinuousOn f (Icc a b)) (S : Finset ℝ)
    (hcard : S.card = n+1)
    (hS : ∀ x ∈ S, x ∈ Icc a b ∧ f x = 0) :
    ∃ Q : Finset ℝ, Q.card = n ∧ Disjoint S Q ∧
      ∀ y ∈ Q, y ∈ Ioo a b ∧ deriv f y = 0 := by
  classical
  let x : Fin (n+1) ↪o ℝ := S.orderEmbOfFin hcard
  have hm (i : Fin (n+1)) : x i ∈ S := S.orderEmbOfFin_mem hcard i
  have hx (i : Fin (n+1)) : x i ∈ Icc a b := (hS _ (hm i)).1
  obtain ⟨y,hy,hyz⟩ := ordered_rolle_samples n f x x.strictMono
    (fun i => hc.mono (Icc_subset_Icc (hx _).1 (hx _).2))
    (fun i => (hS _ (hm i)).2)
  refine ⟨Finset.univ.image y,?_,?_,?_⟩
  · simp [Finset.card_image_of_injective _ hy.injective]
  · apply Finset.disjoint_left.mpr
    intro z hz hQ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ
    exact not_mem_of_between_orderEmbOfFin S hcard i (hyz i).1 hz
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨(hx _).1.trans_lt (hyz i).1.1,
      (hyz i).1.2.trans_le (hx _).2⟩,(hyz i).2⟩

/-- The cyclic version, retaining disjointness from the prescribed input
zeros as well as avoidance of the distinguished endpoint. -/
theorem cyclic_rolle_samples_disjoint (f : ℝ → ℝ) {a T : ℝ}
    (hc : ContinuousOn f (Icc a (a+T)))
    (hperiod : f (a+T) = f a) (S : Finset ℝ) (ha : a ∈ S)
    (hS : ∀ x ∈ S, x ∈ Ico a (a+T) ∧ f x = 0) :
    ∃ Q : Finset ℝ, Q.card = S.card ∧ Disjoint S Q ∧
      ∀ y ∈ Q, y ∈ Ioo a (a+T) ∧ deriv f y = 0 := by
  classical
  have hnot : a+T ∉ S := fun h => lt_irrefl _ ((hS _ h).1.2)
  obtain ⟨Q,hQ,hd,hz⟩ := finite_rolle_samples_disjoint f S.card hc (insert (a+T) S)
    (by simp [hnot]) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨⟨(hS _ ha).1.1.trans (hS _ ha).1.2.le,le_rfl⟩,
          hperiod.trans (hS _ ha).2⟩
      · exact ⟨⟨(hS _ hx).1.1,(hS _ hx).1.2.le⟩,(hS _ hx).2⟩)
  exact ⟨Q,hQ,hd.mono_left (Finset.subset_insert _ _),hz⟩

end MixedLoewner.Analytic
