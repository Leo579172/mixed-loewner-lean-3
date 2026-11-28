import MixedLoewner.SheetPartition

/-! # Uniform finite resolution in the real direction

After a finite level every nonempty real-centered prefix consists of a
single real analytic germ, repeated with its full multiplicity.
-/
noncomputable section
open Filter Complex Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

variable {f : ℂ → ℂ[X]} {n : ℕ}

theorem System.realSheet_iff (S : System f n) (i : Fin S.sheets.length) :
    S.realSheet i ↔ ∀ j, (S.coefficients i j).im = 0 := by
  refine ⟨S.real_coeff i,?_⟩
  intro h
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [ht.eventually (S.convergent i).eventually_hasSum] with r hr
  have him := Complex.hasSum_im hr
  simp only [zero_add,FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← ofReal_pow,im_ofReal_mul] at him
  have h0 (j : ℕ) : ((S.expansion i).coeff j).im = 0 := h j
  simp [h0,HasSum] at him
  exact him.symm

def System.identicalSheets (S : System f n) (i : Fin S.sheets.length) :=
  Finset.univ.filter fun j => S.coefficients j = S.coefficients i

theorem System.finite_real_resolution (S : System f n) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ b : ℕ → ℝ, ∀ i ∈ S.contactPacket (fun j => (b j:ℂ)) p,
      S.realSheet i ∧ S.contactPacket (fun j => (b j:ℂ)) p = S.identicalSheets i := by
  let I := Fin S.sheets.length
  have pairs (i j : I) : ∀ᶠ p : ℕ in atTop,
      (∀ k < p, S.coefficients i k = S.coefficients j k) → S.coefficients i = S.coefficients j := by
    by_cases h : S.coefficients i = S.coefficients j
    · exact Eventually.of_forall fun _ _ => h
    have hdiff : ∃ k, S.coefficients i k ≠ S.coefficients j k := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨k,hk⟩ := hdiff
    exact (eventually_gt_atTop k).mono fun p hp hh => False.elim (hk (hh k hp))
  have real (i : I) : ∀ᶠ p : ℕ in atTop,
      (∀ k < p, (S.coefficients i k).im = 0) → S.realSheet i := by
    by_cases h : S.realSheet i
    · exact Eventually.of_forall fun _ _ => h
    rw [S.realSheet_iff] at h
    push_neg at h
    obtain ⟨k,hk⟩ := h
    exact (eventually_gt_atTop k).mono fun p hp hh => False.elim (hk (hh k hp))
  have both := (eventually_all.mpr (fun i : I => eventually_all.mpr (pairs i))).and
    (eventually_all.mpr real)
  obtain ⟨N,hN⟩ := eventually_atTop.mp both
  refine ⟨N,fun p hp b i hi => ?_⟩
  have hbi := (S.mem_packet _ _ _).mp hi
  obtain ⟨hpair,hreal⟩ := hN _ hp
  refine ⟨hreal i (fun k hk => by simp [hbi k hk]),?_⟩
  ext j
  simp only [System.identicalSheets,mem_filter,mem_univ,true_and,S.mem_packet]
  constructor
  · exact fun hj => hpair j i (fun k hk => (hj k hk).trans (hbi k hk).symm)
  · intro hj k hk
    exact (congrFun hj k).trans (hbi k hk)

theorem System.depth_bound_of_real_multiplicity (S : System f n) (d : ℕ)
    (cap : ∀ i, S.realSheet i → (S.identicalSheets i).card ≤ d) :
    ∃ N : ℕ, ∀ (b : ℕ → ℝ) p, d < (S.contactPacket (fun j => (b j:ℂ)) p).card → p < N := by
  obtain ⟨N,hN⟩ := S.finite_real_resolution
  refine ⟨N,fun b p hp => ?_⟩
  by_contra! hn
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hp)
  obtain ⟨hr,he⟩ := hN p hn b i hi
  exact (not_lt_of_ge (he ▸ cap i hr)) hp

end MixedLoewner.PuiseuxSheets
