import MixedLoewner.AngularPackets

/-! # Counting the roots in the inward part of each boundary disk -/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

private def inwardList (xs : List ℂ) (u : ℂ) (r : ℝ) : ℕ :=
  (xs.filter (fun z => decide (‖z‖ < 1 ∧ dist z u < r))).length

/-- Roots strictly on the physical side |w|<1 of the disk around u. -/
def inwardRoots (P : Polynomial ℂ) (u : ℂ) (r : ℝ) : ℕ := inwardList P.roots.toList u r

private theorem list_packet_partition {Q : Polynomial ℂ} (W : AngularPacketWindow Q) (xs : List ℂ)
    (cover : ∀ z ∈ xs, W.inner ≤ ‖z‖ → ‖z‖ < 1 → ∃ u ∈ boundaryRoots Q, dist z u < W.rad) :
    (xs.filter (fun z => decide (‖z‖ < 1))).length =
      (xs.filter (fun z => decide (‖z‖ < W.inner))).length +
      ∑ u ∈ boundaryRoots Q, inwardList xs u W.rad := by
  classical
  induction xs with
  | nil => simp [inwardList]
  | cons z xs ih =>
    have ht := ih (fun w hw => cover w (List.mem_cons_of_mem _ hw))
    let Δ := fun u : ℂ => if ‖z‖ < 1 ∧ dist z u < W.rad then 1 else (0:ℕ)
    have hstep (u : ℂ) : inwardList (z::xs) u W.rad = inwardList xs u W.rad + Δ u := by
      by_cases h : ‖z‖ < 1 ∧ dist z u < W.rad <;> simp [inwardList,Δ,h]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    by_cases hsmall : ‖z‖ < W.inner
    · have hnone : ∑ u ∈ boundaryRoots Q, Δ u = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hn : ¬(‖z‖ < 1 ∧ dist z u < W.rad) :=
          fun h => (lt_asymm hsmall) (W.disk_outside_inner hu h.2.le)
        simp [Δ,hn]
      simp [hnone,hsmall,hsmall.trans W.inner_lt,ht,Nat.add_assoc]; omega
    · by_cases hin : ‖z‖ < 1
      · obtain ⟨u,hu,hzu⟩ := cover z (by simp) (le_of_not_gt hsmall) hin
        have hone : ∑ v ∈ boundaryRoots Q, Δ v = 1 := by
          rw [Finset.sum_eq_single u]
          · simp [Δ,hin,hzu]
          · intro v hv hne
            have hn : ¬dist z v < W.rad := fun hzv =>
              hne (W.disjoint_at hv hu hzv hzu)
            simp [Δ,hn]
          · exact fun h => (h hu).elim
        simp [hone,hsmall,hin,ht,Nat.add_assoc]
      · simp [Δ,hin,hsmall,ht]

theorem enclosed_packet_partition {Q : Polynomial ℂ} (W : AngularPacketWindow Q) (P : Polynomial ℂ)
    (cover : ∀ z ∈ P.roots, W.inner ≤ ‖z‖ → ‖z‖ < 1 →
      ∃ u ∈ boundaryRoots Q, dist z u < W.rad) :
    enclosed P 1 = enclosed P W.inner + ∑ u ∈ boundaryRoots Q, inwardRoots P u W.rad := by
  exact list_packet_partition W _ (fun z hz => cover z (by simpa using hz))

end MixedLoewner.Analytic
