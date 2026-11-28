import MixedLoewner.OddSheetTree

/-! # Parity of a Puiseux packet on the real axis

Nonreal coefficient exits occur in conjugate pairs because the true
prepared face is a real polynomial up to its specified unit. Repeating
over the finite separating depth transfers parity to the actual real
germs, including their multiplicities.
-/
noncomputable section
open Filter Polynomial Complex Finset Classical
open scoped Topology ComplexConjugate
namespace MixedLoewner.PuiseuxSheets

theorem real_polynomial_parity (g : ℝ[X]) : g.roots.card%2 = g.natDegree%2 := by
  let q := g.map ofRealHom
  have conjq : q.map (starRingEnd ℂ) = q := by
    rw [show q = g.map ofRealHom from rfl,Polynomial.map_map]
    congr 1
    ext r
    simp
  have roots : q.roots.filter (fun z : ℂ => z.im=0) = g.roots.map ofRealHom := by
    ext z
    by_cases h : z.im=0
    · have hz := conj_eq_iff_re.mp (conj_eq_iff_im.mpr h)
      rw [← hz,Multiset.count_filter]
      simp only [ofReal_im,ite_true]
      rw [show (z.re:ℂ) = ofRealHom z.re from rfl,Multiset.count_map_eq_count' _ _ ofRealHom.injective,
        count_roots,count_roots]
      exact (eq_rootMultiplicity_map ofRealHom.injective _).symm
    · rw [Multiset.count_filter,if_neg h,Multiset.count_eq_zero.mpr]
      intro hz
      obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp hz
      exact h (by simp [←hr])
  have hraw := count_conjugate_pairs q.roots (roots_conj conjq)
  have hd : q.roots.card = g.natDegree  := by
    simpa using (natDegree_eq_card_roots (IsAlgClosed.splits q)).symm.trans
      (natDegree_map_eq_of_injective ofRealHom.injective g)
  rw [roots,Multiset.card_map,hd] at hraw
  omega

theorem PreparedGerm.real_packet_parity {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hR : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) (b : ℕ → ℝ) {p : ℕ}
    (hp : 0<p) (hb : b 0=0) :
    let bc := fun j => (b j:ℂ)
    (P.system.realPacket bc p).card%2 = (P.system.contactPacket bc p).card%2 := by
  let S := P.system
  obtain ⟨N,hN⟩ := S.finite_real_resolution
  have all (fuel : ℕ) : ∀ (B : ℕ → ℝ) (k : ℕ), 0<k → B 0=0 → N-k ≤ fuel →
      (S.realPacket (fun j => (B j:ℂ)) k).card%2 = (S.contactPacket (fun j => (B j:ℂ)) k).card%2 := by
    induction fuel with
    | zero =>
      intro B k _ _ h
      have hk : N≤k := by omega
      have he : S.realPacket (fun j => (B j:ℂ)) k = S.contactPacket (fun j => (B j:ℂ)) k :=
        Finset.filter_true_of_mem (fun i hi => (hN k hk B i hi).1)
      rw [he]
    | succ fuel ih =>
      intro B k hk hB hfuel
      let bc := fun j => (B j:ℂ)
      obtain ⟨g,hg,hdeg⟩ := P.real_face hR B hk hB
      have hsum := S.sum_real_roots bc k P.nonzeroUnit hg (fun _ => (1:ℕ))
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at hsum
      have child (a : ℝ) : (S.realPacket (nextCenter bc k (a:ℂ)) (k+1)).card%2 =
          g.rootMultiplicity a%2 := by
        have h0 : nextCenter B k a 0=0 := by simp [nextCenter,hk.ne,hB]
        have hi := ih (nextCenter B k a) (k+1) (by omega) h0 (by omega)
        rw [nextCenter_coe] at hi
        rw [← S.child_card bc k (a:ℂ) P.nonzeroUnit,← hg] at hi
        exact hi.trans (congrArg (·%2) (eq_rootMultiplicity_map ofRealHom.injective (p := g) a).symm)
      have he : (∑ a ∈ g.roots.toFinset, (S.realPacket (nextCenter bc k (a:ℂ)) (k+1)).card)%2 =
          (∑ a ∈ g.roots.toFinset, g.rootMultiplicity a)%2 := by
        rw [Finset.sum_nat_mod,Finset.sum_nat_mod (s := g.roots.toFinset) (f := fun a => g.rootMultiplicity a)]
        exact congrArg (·%2) (Finset.sum_congr rfl fun a _ => child a)
      have roots : (∑ a ∈ g.roots.toFinset, g.rootMultiplicity a) = g.roots.card := by
        simpa [Polynomial.count_roots] using Multiset.toFinset_sum_count_eq g.roots
      change (S.realPacket bc k).card%2 = _
      rw [← hsum,he,roots,real_polynomial_parity,hdeg]
  exact all (N-p) b p hp hb le_rfl

theorem System.odd_real_parity {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) (b : ℕ → ℂ) (p : ℕ) :
    (S.oddPacket b p).card%2 = (S.realPacket b p).card%2 := by
  let R := S.realPacket b p
  let I := R.image S.representative
  have transport {i j : Fin S.sheets.length} (hi : i ∈ R) (he : S.coefficients j = S.coefficients i) :
      j ∈ R := by
    apply mem_filter.mpr
    refine ⟨(S.mem_packet _ _ _).mpr (fun k hk => (congrFun he k).trans ((S.mem_packet _ _ _).mp
      (mem_filter.mp hi).1 k hk)),(S.realSheet_iff j).mpr ?_⟩
    exact fun k => (congrArg Complex.im (congrFun he k)).trans (S.real_coeff i (mem_filter.mp hi).2 k)
  have representatives {j : Fin S.sheets.length} (hj : j ∈ I) : j ∈ R ∧ S.representative j=j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨transport hi (S.rep_series i),S.rep_congr (S.rep_series i)⟩
  have fiber {j : Fin S.sheets.length} (hj : j ∈ I) :
      R.filter (fun i => S.representative i=j) = S.identicalSheets j := by
    ext i
    constructor
    · intro hx
      have he := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,(S.rep_series i).symm.trans (congrArg S.coefficients he)⟩
    · intro hx
      have h := (mem_filter.mp hx).2
      have hj' := representatives hj
      exact mem_filter.mpr ⟨transport hj'.1 h,(S.rep_congr h).trans hj'.2⟩
  have count : (∑ j ∈ I, (S.identicalSheets j).card) = R.card := by
    calc
      _ = ∑ j ∈ I, (R.filter (fun i => S.representative i=j)).card :=
        sum_congr rfl fun _ h => congrArg Finset.card (fiber h).symm
      _ = _ := by
        simpa using (Finset.sum_fiberwise_of_maps_to (fun i (hi : i ∈ R) => mem_image_of_mem S.representative hi)
          (fun _ => (1:ℕ)))
  have odd : S.oddPacket b p = I.filter (fun i => Odd (S.identicalSheets i).card) := by
    ext i
    constructor
    · intro h
      obtain ⟨hm,hr,hi,ho⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨hm,hr⟩,hi⟩,ho⟩
    · intro h
      obtain ⟨hm,ho⟩ := mem_filter.mp h
      obtain ⟨hr,hi⟩ := representatives hm
      exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,hi,ho⟩
  change _ = R.card%2
  rw [odd,← count,Finset.sum_nat_mod]
  apply congrArg (·%2)
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ho : Odd (S.identicalSheets i).card
  · simp [ho,Nat.odd_iff.mp ho]
  · have he := mt Nat.odd_iff.mpr ho
    simp [ho,show (S.identicalSheets i).card%2=0 by omega]

/-- The contact multiplicity is congruent to, and dominates, the number
of genuinely sign-changing real arc germs. -/
theorem PreparedGerm.odd_mass {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hR : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) (b : ℕ → ℝ) {p : ℕ}
    (hp : 0<p) (hb : b 0=0) :
    let bc := fun j => (b j:ℂ)
    (P.system.oddPacket bc p).card ≤ (P.system.contactPacket bc p).card ∧
    (P.system.oddPacket bc p).card%2 = (P.system.contactPacket bc p).card%2 :=
  ⟨card_le_card (filter_subset _ _),(P.system.odd_real_parity _ _).trans (P.real_packet_parity hR b hp hb)⟩

end MixedLoewner.PuiseuxSheets
