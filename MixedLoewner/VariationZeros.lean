import MixedLoewner.AngularRolle

/-! # Alternating physical samples force distinct real zeros -/
noncomputable section
open Set
namespace MixedLoewner.Crossings

def ZeroCap (W : ℝ → ℝ) (l r : ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ Icc l r ∧ W x = 0) → s.card ≤ k

theorem zeroCap_of_rolle {W : ℝ → ℝ} {l r : ℝ} (k : ℕ)
    (hc : ∀ j < k, ContinuousOn (iteratedDeriv j W) (Icc l r))
    (hn : ∀ x ∈ Icc l r, iteratedDeriv k W x ≠ 0) : ZeroCap W l r k :=
  fun s hs => Analytic.angular_zeros_card_le ordConnected_Icc k W hc hn s hs

private theorem sign_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (h : f a * f b < 0) : ∃ t ∈ Ioo a b, f t = 0 := by
  have h' : 0 ∈ f '' Icc a b := by
    rcases mul_neg_iff.mp h with hh|hh
    · exact intermediate_value_Icc' hab.le hc ⟨hh.2.le,hh.1.le⟩
    · exact intermediate_value_Icc hab.le hc ⟨hh.1.le,hh.2.le⟩
  obtain ⟨t,ht,he⟩ := h'
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (by rintro rfl; simp [he] at h),
    lt_of_le_of_ne ht.2 (by rintro rfl; simp [he] at h)⟩,he⟩

theorem alternating_samples {W : ℝ → ℝ} {l r : ℝ} {k n : ℕ}
    (hc : ContinuousOn W (Icc l r)) (cap : ZeroCap W l r k)
    (t : Fin (n+1) → ℝ) (ht : StrictAnti t) (hmem : ∀ i, t i ∈ Icc l r)
    (hs : ∀ i : Fin n, W (t i.succ) * W (t i.castSucc) < 0) : n ≤ k := by
  classical
  have hit (i : Fin n) := sign_zero (ht (Fin.castSucc_lt_succ i))
    (hc.mono (Icc_subset_Icc (hmem i.succ).1 (hmem i.castSucc).2)) (hs i)
  choose x hx he using hit
  have hanti : StrictAnti x := by
    intro i j hij
    exact (hx j).2.trans ((ht.antitone (show i.succ ≤ j.castSucc by exact hij)).trans_lt (hx i).1)
  let Z := Finset.univ.image x
  have hZ : Z.card = n := by simp [Z,Finset.card_image_of_injective _ hanti.injective]
  rw [←hZ]
  apply cap
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨(hmem _).1.trans (hx i).1.le,(hx i).2.le.trans (hmem _).2⟩,he i⟩

/-- A sample of each alternating sign, including the right endpoint when
it continues the alternation, costs a separate root. -/
theorem signed_samples_bound {W : ℝ → ℝ} {l r σ : ℝ} {k n : ℕ}
    (hc : ContinuousOn W (Icc l r)) (cap : ZeroCap W l r k) (t : Fin (n+1) → ℝ)
    (ht : StrictAnti t) (hm : ∀ i, t i ∈ Ioo l r) (hsg : ∀ i, 0 < (σ * (-1:ℝ)^i.val)*W (t i))
    (hn : W r ≠ 0) : n ≤ k ∧ (n=k → 0 < σ*W r) := by
  have hop (i : Fin n) : W (t i.succ) * W (t i.castSucc) < 0 := by
    have hb := mul_pos (hsg i.succ) (hsg i.castSucc)
    dsimp only [Fin.val_succ,Fin.coe_castSucc] at hb
    rw [pow_succ] at hb
    by_contra! hh
    nlinarith [mul_nonneg (sq_nonneg (σ*(-1:ℝ)^i.val)) hh]
  refine ⟨alternating_samples hc cap t ht (fun i => Ioo_subset_Icc_self (hm i)) hop,?_⟩
  intro he
  by_contra! hneg
  have h0 := hsg 0
  simp at h0
  have hbad : W (t 0) * W r < 0 := by
    rcases mul_pos_iff.mp h0 with ⟨sp,zp⟩|⟨sn,zn⟩
    · exact mul_neg_of_pos_of_neg zp (lt_of_not_ge (fun hp => (not_lt_of_ge hneg) (mul_pos sp (lt_of_le_of_ne hp hn.symm))))
    · exact mul_neg_of_neg_of_pos zn (lt_of_not_ge (fun hp => (not_lt_of_ge hneg) (mul_pos_of_neg_of_neg sn (lt_of_le_of_ne hp hn))))
  let u : Fin (n+2) → ℝ := Fin.cons r t
  have hu : StrictAnti u := Fin.strictAnti_iff_succ_lt.mpr (fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hm 0).2
    · exact ht (Fin.castSucc_lt_succ j))
  have hum (i : Fin (n+2)) : u i ∈ Icc l r := by
    refine Fin.cases ?_ (fun j => Ioo_subset_Icc_self (hm j)) i
    exact ⟨(hm 0).1.le.trans (hm 0).2.le,le_rfl⟩
  have huop (i : Fin (n+1)) : W (u i.succ)*W (u i.castSucc) < 0 := by
    refine Fin.cases hbad (fun j => ?_) i
    exact hop j
  have := alternating_samples hc cap u hu hum huop
  omega

end MixedLoewner.Crossings
