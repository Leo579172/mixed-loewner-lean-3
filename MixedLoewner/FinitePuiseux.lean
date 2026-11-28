import MixedLoewner.ProjectivePreparation

/-! # Removing the common vanishing order of a bounded-degree family -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace MixedLoewner.FinitePuiseux

theorem extract_common_order {f : ℂ → ℂ[X]} {N : ℕ}
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (hn : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ (k : ℕ) (g : ℂ → ℂ[X]), g 0 ≠ 0 ∧ (∀ t, (g t).natDegree ≤ N) ∧
      (∀ j, AnalyticAt ℂ (fun t => (g t).coeff j) 0) ∧ ∀ᶠ t in 𝓝 0, f t = C (t^k)*g t := by
  classical
  let a (i : Fin (N+1)) (t : ℂ) := (f t).coeff i
  have hA (i : Fin (N+1)) : AnalyticAt ℂ (a i) 0 := ha _
  let d (i : Fin (N+1)) := (hA i).order.toNat
  let S := Finset.univ.filter (fun i : Fin (N+1) => (hA i).order ≠ ⊤)
  have mem (i : Fin (N+1)) : i ∈ S ↔ (hA i).order ≠ ⊤ := by simp [S]
  have hs : S.Nonempty := by
    by_contra H
    have hz (i : Fin (N+1)) : a i =ᶠ[𝓝 0] 0 :=
      (hA i).order_eq_top_iff.mp (by by_contra hi; exact H ⟨i,(mem i).mpr hi⟩)
    apply hn
    filter_upwards [eventually_all.mpr hz,hd] with t ht hd
    apply Polynomial.ext
    intro j
    by_cases hj : j < N+1
    · exact (ht ⟨j,hj⟩).trans (coeff_zero _).symm
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).trans (coeff_zero _).symm
  obtain ⟨i0,hi0,hmin⟩ := S.exists_min_image d hs
  let k := d i0
  have part (i : Fin (N+1)) : ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      (i = i0 → b 0 ≠ 0) ∧ ∀ᶠ t in 𝓝 0, a i t = t^k*b t := by
    by_cases hi : i ∈ S
    · obtain ⟨v,hv,hv0,he⟩ := (hA i).order_ne_top_iff.mp ((mem i).mp hi)
      refine ⟨fun t => t^(d i-k)*v t, (analyticAt_id.pow _).mul hv,?_,?_⟩
      · rintro rfl; simpa [k] using hv0
      · filter_upwards [he] with t ht
        have hid : k+(d i-k) = d i := Nat.add_sub_of_le (hmin i hi)
        simpa only [← mul_assoc,← pow_add,hid,sub_zero,smul_eq_mul,d] using ht
    · refine ⟨0,analyticAt_const,fun hh => (hi (hh ▸ hi0)).elim, ?_⟩
      have htop : (hA i).order = ⊤ := Classical.byContradiction (fun hh => hi ((mem i).mpr hh))
      simpa using (hA i).order_eq_top_iff.mp htop
  choose b hb h0 hrep using part
  let g (t : ℂ) := ofFn (N+1) (fun i => b i t)
  refine ⟨k,g,?_,fun t => Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _),?_,?_⟩
  · intro he
    apply h0 i0 rfl
    simpa only [g,ofFn_coeff_eq_val_of_lt _ i0.isLt,coeff_zero] using congrArg (fun p : ℂ[X] => p.coeff i0) he
  · intro j
    by_cases hj : j < N+1
    · simpa only [g,ofFn_coeff_eq_val_of_lt _ hj] using hb ⟨j,hj⟩
    · simp only [g,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj)]; exact analyticAt_const
  · filter_upwards [eventually_all.mpr hrep,hd] with t ht hd
    ext j
    rw [coeff_C_mul]
    by_cases hj : j < N+1
    · simpa only [g,ofFn_coeff_eq_val_of_lt _ hj,a] using ht ⟨j,hj⟩
    · simp only [g,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj),mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Every nonzero bounded-degree holomorphic polynomial germ has an exact
projective linear factorization after ramification, with its common parameter
power, holomorphic unit, and all root multiplicities recorded. -/
theorem full_projective_factorization {f : ℂ → ℂ[X]} {N : ℕ}
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (f t).natDegree ≤ N) (hn : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ (E k : ℕ) (c : ℂ) (u : ℂ → ℂ) (hs : List (ℂ → ℂ)), 0 < E ∧
      c ≠ 0 ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ hs.length = N ∧
      (∀ h ∈ hs, AnalyticAt ℂ h 0) ∧ ∀ᶠ t in 𝓝 0,
      f (t^E) = C (t^k * u t) * (hs.map (fun h => 1-C (h t)*(X-C c))).prod := by
  obtain ⟨k,g,hg0,hgD,hA,hg⟩ := extract_common_order ha hd hn
  obtain ⟨c,hc⟩ := (insert (0:ℂ) (g 0).roots.toFinset).exists_not_mem
  have hc0 : c ≠ 0 := fun h => hc (Finset.mem_insert.mpr (Or.inl h))
  have hcG : (g 0).eval c ≠ 0 := fun he => hc (Finset.mem_insert.mpr (Or.inr
    (Multiset.mem_toFinset.mpr ((mem_roots hg0).mpr he))))
  obtain ⟨E,hE,hs,hlen,hh,hfac⟩ := ProjectivePreparation.projective_puiseux_factorization hA
    (Eventually.of_forall hgD) c hcG
  have he0 : (0:ℂ)^E = 0 := zero_pow hE.ne'
  have hpow : AnalyticAt ℂ (fun t : ℂ => t^E) 0 := analyticAt_id.pow E
  have hU : AnalyticAt ℂ (fun t => (g t).eval c) 0 := by
    simpa only [taylor_coeff_zero] using NewtonCentering.taylor_coeff_analytic
      (s := fun _ => c) analyticAt_const hA (Eventually.of_forall hgD) 0
  refine ⟨E,E*k,c,fun t => (g (t^E)).eval c,hs,hE,hc0,hU.comp_of_eq hpow he0,
    by simpa only [he0] using hcG,hlen,hh,?_⟩
  have hT : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by simpa only [he0] using hpow.continuousAt.tendsto
  filter_upwards [hT.eventually hg,hfac] with t ht hf
  calc
    f (t^E) = C ((t^E)^k) * g (t^E) := ht
    _ = C ((t^E)^k) * (C ((g (t^E)).eval c) * _) := congrArg (C ((t^E)^k) * ·) hf
    _ = _ := by rw [← mul_assoc,← C_mul,← pow_mul]

end MixedLoewner.FinitePuiseux
