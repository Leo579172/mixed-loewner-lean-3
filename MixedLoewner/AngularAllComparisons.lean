import MixedLoewner.AngularZeroComparisons

/-! A comparison that applies to analytic profiles with zero components. -/
noncomputable section
open Set Filter Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

/-- At every point of U the nonzero middle germ has positive order and
the lower germ has at least that order. Every such point gains one turn.
All other sites together have nonnegative contribution. -/
theorem all_winding_comparison {F G H a r : ℝ → ℝ} (p : PeriodPair F G) (q : PeriodPair G H)
    {j k : ℤ} (wp : p.Winds j) (wq : q.Winds k)
    (fseam : F=0 ∨ (F 0 ≠ 0 ∧ F (2*π) ≠ 0))
    (gseam : G=0 ∨ (G 0 ≠ 0 ∧ G (2*π) ≠ 0))
    (hseam : H=0 ∨ (H 0 ≠ 0 ∧ H (2*π) ≠ 0))
    (adj : G=0 → F≠0 ∧ H≠0)
    (ha : AnalyticOnNhd ℝ a (Icc 0 (2*π))) (hr : AnalyticOnNhd ℝ r (Icc 0 (2*π)))
    (pos : ∀ t ∈ Icc 0 (2*π), 0 < r t)
    (rec : ∀ t ∈ Ioo 0 (2*π), F =ᶠ[𝓝 t] deriv G+a*G-r*H)
    (U : Finset ℝ) (force : ∀ t ∈ U, t ∈ Ioo 0 (2*π) ∧ G t=0 ∧
      ∃ (g : ScalarJet G t) (h : ScalarJet H t), g.order ≤ h.order) : (U.card:ℤ) ≤ j-k := by
  classical
  rcases gseam with rfl|⟨g₀,g₁⟩
  · obtain ⟨nf,nh⟩ := adj rfl
    have sf := fseam.resolve_left nf
    have sh := hseam.resolve_left nh
    have eq := zero_middle_comparison p q wp wq sf.1 sf.2 sh.1 sh.2 hr pos
      (fun t ht => by simpa using rec t ht)
    have empty : U=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro t ht
      obtain ⟨_,_,g,_,_⟩ := force t ht
      exact g.not_flat Filter.EventuallyEq.rfl)
    simp [empty,eq]
  rcases hseam with rfl|⟨h₀,_⟩
  · obtain ⟨X,mX,eq⟩ := zero_lower_comparison p q wp wq g₀ g₁
      (fseam.imp_right (fun h => ⟨0,left_mem_Icc.mpr two_pi_pos.le,h.1⟩))
      ha (fun t ht => by simpa using rec t ht)
    have sub : U ⊆ X := fun t ht => (mX t).mpr ⟨(force t ht).1,(force t ht).2.1⟩
    rw [eq]; exact_mod_cast Finset.card_le_card sub
  have hn : ∃ t ∈ Icc 0 (2*π), H t ≠ 0 := ⟨0,left_mem_Icc.mpr two_pi_pos.le,h₀⟩
  rcases fseam with rfl|⟨f₀,_⟩
  · have er (t : ℝ) (ht : t ∈ Ioo 0 (2*π)) : r*H =ᶠ[𝓝 t] deriv G+a*G := by
      filter_upwards [rec t ht] with y hy
      exact (sub_eq_zero.mp hy.symm).symm
    obtain ⟨eq,ord⟩ := zero_upper_comparison p q wp wq g₀ g₁ hn ha hr pos er
    have empty : U=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro t ht
      obtain ⟨hi,hz,g,h,cmp⟩ := force t ht
      have h' := ord t hi hz
      simp only [g.data,h.data] at h'
      change h.order+1=g.order at h'
      omega)
    simp [empty,eq]
  · obtain ⟨T,mT,hT⟩ := positive_winding_comparison p q wp wq g₀ g₁
      ⟨0,left_mem_Icc.mpr two_pi_pos.le,f₀⟩ hn ha hr pos rec
    have sub : U ⊆ T := by
      intro t ht
      obtain ⟨hi,hz,g,h,cmp⟩ := force t ht
      exact (mT t).mpr ⟨hi,hz,by simpa [g.data,h.data] using cmp⟩
    exact (Int.ofNat_le.mpr (Finset.card_le_card sub)).trans hT

end MixedLoewner.Crossings
