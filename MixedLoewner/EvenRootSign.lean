import MixedLoewner.FaceUnitTransport

/-! # Right sign when only one real site can have odd multiplicity -/
noncomputable section
open Polynomial Filter Finset Classical Set
open scoped Topology
namespace MixedLoewner.PolynomialSites

private theorem rootless_sign (q : ℝ[X]) (hq : q≠0) (hr : q.roots=0) (a : ℝ) :
    posSign (q.eval a) = posSign q.leadingCoeff := by
  have hval (x : ℝ) : q.eval x ≠ 0 := by
    intro xz
    have hx := (Polynomial.mem_roots hq).mpr xz
    simp [hr] at hx
  by_cases hz : q.natDegree=0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
    simp
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hz)
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq) with hn|hp
  · have he := (q.tendsto_atBot_of_leadingCoeff_nonpos hd hn.le).eventually (eventually_lt_atBot (0:ℝ))
    obtain ⟨y,hy,hya⟩ := (he.and (eventually_ge_atTop a)).exists
    have ht : ¬ 0<q.eval a := by
      intro pos
      obtain ⟨z,_,hz⟩ := intermediate_value_Icc' hya q.continuous.continuousOn (show 0 ∈ Icc (q.eval y) (q.eval a) from ⟨hy.le,pos.le⟩)
      exact hval z hz
    simp [posSign,ht,not_lt_of_gt hn]
  · have he := (q.tendsto_atTop_of_leadingCoeff_nonneg hd hp.le).eventually (eventually_gt_atTop (0:ℝ))
    obtain ⟨y,hy,hya⟩ := (he.and (eventually_ge_atTop a)).exists
    have ht : 0 < q.eval a := by
      by_contra! hx
      obtain ⟨z,_,hz⟩ := intermediate_value_Icc hya q.continuous.continuousOn (show 0 ∈ Icc (q.eval a) (q.eval y) from ⟨hx,hy.le⟩)
      exact hval z hz
    simp [posSign,ht,hp]

theorem unit_sign_of_other_orders_even (g : ℝ[X]) (hg : g ≠ 0) (a : ℝ)
    (he : ∀ z : ℝ, z≠a → Even (g.rootMultiplicity z)) :
    posSign (unitValue g a) = posSign g.leadingCoeff := by
  obtain ⟨q,hf,_,hr⟩ := exists_prod_multiset_X_sub_C_mul g
  have hq : q≠0 := by
    intro h
    simp [h] at hf
    exact hg hf.symm
  have hlc : q.leadingCoeff=g.leadingCoeff := by
    simpa only [leadingCoeff_mul,(monic_multisetProd_X_sub_C g.roots).leadingCoeff,one_mul] using congrArg leadingCoeff hf
  let K := g.roots.toFinset
  let J := K.erase a
  let U := ∏ z ∈ J, (X-C z)^g.rootMultiplicity z
  have hprod : (g.roots.map (fun z => X-C z)).prod = (X-C a)^g.rootMultiplicity a*U := by
    rw [Finset.prod_multiset_map_count]
    simp only [Polynomial.count_roots]
    by_cases ha : a∈K
    · exact (Finset.mul_prod_erase K (fun z => (X-C z)^g.rootMultiplicity z) ha).symm
    · have hm : g.rootMultiplicity a=0 := by
        rw [← Polynomial.count_roots,Multiset.count_eq_zero]
        exact fun h => ha (Multiset.mem_toFinset.mpr h)
      rw [hm,pow_zero,one_mul]
      change (∏ z ∈ K, _) = (∏ z ∈ K.erase a, _)
      rw [Finset.erase_eq_of_not_mem ha]
  have hu : 0 < U.eval a := by
    simp only [U,Polynomial.eval_prod,eval_pow,eval_sub,eval_X,eval_C]
    exact Finset.prod_pos fun z hz => (he z (Finset.ne_of_mem_erase hz)).pow_pos
      (sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hz)))
  have hum : reduced g a = U*q := by
    apply mul_left_cancel₀ (pow_ne_zero (g.rootMultiplicity a) (X_sub_C_ne_zero a))
    rw [show (X-C a)^g.rootMultiplicity a*reduced g a=g from g.pow_mul_divByMonic_rootMultiplicity_eq a,← mul_assoc,←hprod,hf]
  have hsign : posSign ((U.eval a)*(q.eval a)) = posSign (q.eval a) := by
    unfold posSign
    by_cases h : 0 < q.eval a
    · simp [h,mul_pos hu h]
    · simp [h,not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt h))]
  rw [unitValue,hum,eval_mul,hsign,rootless_sign q hq hr,hlc]

end MixedLoewner.PolynomialSites
