import MixedLoewner.PhysicalSheetCharges

/-! # Exact localization of each real child on a small physical slice -/
noncomputable section
open Complex Polynomial Filter Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

private theorem real_parameter : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

theorem System.child_window {f : ℂ → ℂ[X]} {n : ℕ} (S : System f n) (b : ℕ → ℂ) (p : ℕ) (a : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ ≤ R → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      i ∈ S.contactPacket (nextCenter b p a) (p+1) ↔
        ‖centerSum b p (t:ℂ) + (t:ℂ)^p*a-S.sheets.get i (t:ℂ)‖ < t^p*δ := by
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : Fin S.sheets.length,
      S.coefficients i p ≠ a → δ < ‖a-S.coefficients i p‖ := by
    apply eventually_all.mpr
    intro i
    by_cases hi : S.coefficients i p = a
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact ((gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hi)))).filter_mono
        nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨R,hR,hsep⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and small).exists
  refine ⟨R,hR,fun δ hδ hd => eventually_all.mpr fun i => ?_⟩
  let k := contact (S.coefficients i) b p
  let G := normalizedFactor (S.sheets.get i) b p k
  have ht : Tendsto (fun t : ℝ => ((t:ℂ),a)) (𝓝[>] 0) (𝓝 (0,a)) :=
    real_parameter.prodMk_nhds tendsto_const_nhds
  have lim : Tendsto (fun t : ℝ => ‖G ((t:ℂ),a)‖) (𝓝[>] 0) (𝓝 ‖G (0,a)‖) :=
    ((normalizedFactor_analytic (S.convergent i) b p k a).continuousAt.tendsto.comp ht).norm
  have hfac (t : ℝ) (hpos : 0 < t) :
      ‖centerSum b p (t:ℂ)+(t:ℂ)^p*a-S.sheets.get i (t:ℂ)‖ < t^p*δ ↔
        ‖G ((t:ℂ),a)‖ < t^(p-k)*δ := by
    have hk : k ≤ p := contact_le _ _ _
    have he : k+(p-k)=p := by omega
    rw [factor_identity (S.convergent i),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    conv_lhs => rhs; rw [← he,pow_add,mul_assoc]
    exact mul_lt_mul_left (pow_pos hpos k)
  have h0 : G (0,a) = if k=p then a-S.coefficients i p else b k-S.coefficients i k :=
    normalizedFactor_zero (S.convergent i) b p a
  have mem : i ∈ S.contactPacket (nextCenter b p a) (p+1) ↔ k=p ∧ S.coefficients i p=a := by
    rw [S.child_packet,Finset.mem_filter]
    simp only [System.contactPacket,mem_filter,mem_univ,true_and,k]
  by_cases hk : k=p
  · rw [if_pos hk] at h0
    by_cases hc : S.coefficients i p=a
    · have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖G ((t:ℂ),a)‖ < δ :=
        lim.eventually_lt_const (by simpa [h0,hc] using hδ)
      filter_upwards [ev,self_mem_nhdsWithin] with t h hp
      rw [mem,hfac t hp]
      simpa [hk,hc] using h
    · have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, δ < ‖G ((t:ℂ),a)‖ :=
        lim.eventually_const_lt (by simpa [h0] using hd.trans_lt (hsep i hc))
      filter_upwards [ev,self_mem_nhdsWithin] with t h hp
      rw [mem,hfac t hp]
      simp [hk,hc,h.le]
  · rw [if_neg hk] at h0
    have hlt : k < p := lt_of_le_of_ne (contact_le _ _ _) hk
    have hn : 0 < ‖G (0,a)‖ := by
      rw [h0]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (differ_at_contact hlt)))
    have hlim : Tendsto (fun t : ℝ => t^(p-k)*δ) (𝓝[>] 0) (𝓝 0) := by
      have hnt := (continuousAt_id.pow (p-k) : ContinuousAt (fun t : ℝ => t^(p-k)) 0).tendsto
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using (hnt.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).mul_const δ
    filter_upwards [hlim.eventually_lt lim hn,self_mem_nhdsWithin] with t h hp
    rw [mem,hfac t hp]
    simp [hk,h.le]

private theorem growing_window {P : ℂ × ℂ → Prop} {c w : ℝ → ℝ}
    (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hP : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), P z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y-c t| < w t → P ((t:ℂ),(y:ℂ)) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hP
  have ht := real_parameter.eventually (Metric.ball_mem_nhds (0:ℂ) hr)
  have hlo := (hc.abs.add hw).eventually_lt_const (by simpa using hr)
  filter_upwards [ht,hlo] with t h1 h2
  intro y hy
  apply hsub
  have hbound : |y| < r := by
    have h := abs_add_le (y-c t) (c t)
    rw [sub_add_cancel] at h
    linarith
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨h1,by simpa [Complex.norm_real,Real.norm_eq_abs] using hbound⟩

theorem PreparedGerm.child_window_sites {F : ℂ × ℂ → ℂ} (P : PreparedGerm F) (b : ℕ → ℝ)
    {p : ℕ} (hp : 0<p) (hb : b 0=0) (a : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ,
      y ∈ P.system.sliceSites (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1) t ↔
      |y-(realCenter b p t+t^p*a)| < t^p*δ ∧ F ((t:ℂ)^P.e,(y:ℂ))=0 := by
  let S := P.system
  let bc := fun j => (b j:ℂ)
  obtain ⟨R,hR,hwin⟩ := S.child_window bc p (a:ℂ)
  refine ⟨R,hR,fun δ hδ hd => ?_⟩
  have hC0 : realCenter b p 0=0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [realCenter,Finset.sum_range_succ',pow_succ,hb]
  have cl : Tendsto (fun t : ℝ => realCenter b p t + t^p*a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => realCenter b p t + t^p*a) := by unfold realCenter; fun_prop
    simpa [hC0,zero_pow hp.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have wl : Tendsto (fun t : ℝ => t^p*δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^p*δ) := by fun_prop
    simpa [zero_pow hp.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hu := P.analyticUnit.continuousAt.eventually_ne P.nonzeroUnit
  have hv := growing_window cl wl (P.factorization.and hu)
  filter_upwards [S.good_slices,hwin δ hδ hd,hv] with t good hwin' hunit
  intro y
  have hnorm (i : Fin S.sheets.length) (hh : S.sheets.get i (t:ℂ) = (y:ℂ)) :
      ‖centerSum bc p (t:ℂ)+(t:ℂ)^p*(a:ℂ)-S.sheets.get i (t:ℂ)‖ = |y-(realCenter b p t+t^p*a)| := by
    rw [hh,← ofReal_realCenter]
    simp only [← ofReal_pow,← ofReal_mul,← ofReal_add,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  constructor
  · intro hy
    obtain ⟨i,hip,hiy⟩ := mem_image.mp hy
    have hr := (good.2 i).mpr (mem_filter.mp hip).2
    have he : S.sheets.get i (t:ℂ) = (y:ℂ) := Complex.ext hiy (by simpa using hr)
    have win := (hwin' i).mp (mem_filter.mp hip).1
    rw [hnorm i he] at win
    refine ⟨win,?_⟩
    obtain ⟨hfa,_⟩ := hunit y win
    have hz : (0:ℂ) ∈ P.roots.map (fun h => (y:ℂ)-h (t:ℂ)) :=
      List.mem_map.mpr ⟨S.sheets.get i,List.get_mem P.roots i,by simp [he]⟩
    simpa [List.prod_eq_zero hz] using hfa
  · rintro ⟨win,hzero⟩
    obtain ⟨hfa,hun⟩ := hunit y win
    have hprod := (mul_eq_zero.mp (hfa.symm.trans hzero)).resolve_left hun
    obtain ⟨h,hh,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
    have his : S.sheets.get i (t:ℂ) = (y:ℂ) := (congrFun hi (t:ℂ)).trans (sub_eq_zero.mp he).symm
    have hr := (good.2 i).mp (by simp [his])
    rw [← hnorm i his] at win
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨(hwin' i).mpr win,hr⟩,congrArg Complex.re his⟩

/-- Same exact interval in the chart coordinate v; the zero condition
is now stated on the original real Cartesian restriction. -/
theorem PreparedGerm.child_chart_sites {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : 0<p) (hb : b 0=0) (a : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : ℝ,
      realCenter b p t+t^p*v ∈ P.system.sliceSites (nextCenter (fun j => (b j:ℂ)) p (a:ℂ)) (p+1) t ↔
      v ∈ Set.Ioo (a-δ) (a+δ) ∧
        realInput F (Characteristic.polyChart (realCenter b p) P.e p (t,v))=0 := by
  obtain ⟨R,hR,hw⟩ := P.child_window_sites b hp hb a
  refine ⟨R,hR,fun δ hδ hd => ?_⟩
  have hC0 : realCenter b p 0=0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [realCenter,Finset.sum_range_succ',pow_succ,hb]
  have cl : Tendsto (fun t : ℝ => realCenter b p t + t^p*a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => realCenter b p t + t^p*a) := by unfold realCenter; fun_prop
    simpa [hC0,zero_pow hp.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have wl : Tendsto (fun t : ℝ => t^p*δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^p*δ) := by fun_prop
    simpa [zero_pow hp.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hcont : Tendsto (fun z : ℂ × ℂ => (z.1.re^P.e,z.2.re)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    have hc : Continuous (fun z : ℂ × ℂ => (z.1.re^P.e,z.2.re)) := by fun_prop
    simpa [zero_pow P.positive.ne'] using (hc.continuousAt (x := (0,0))).tendsto
  have real := growing_window cl wl (hcont.eventually hreal)
  filter_upwards [hw δ hδ hd,real,self_mem_nhdsWithin] with t hwin hreal' ht
  intro v
  let y := realCenter b p t + t^p*v
  have hpos := pow_pos (show 0<t from ht) p
  have he : |y-(realCenter b p t+t^p*a)| < t^p*δ ↔ v ∈ Set.Ioo (a-δ) (a+δ) := by
    have hdiff : y-(realCenter b p t+t^p*a)=t^p*(v-a) := by dsimp [y]; ring
    rw [hdiff,abs_mul,abs_of_pos hpos,mul_lt_mul_left hpos,abs_lt]
    exact ⟨fun h => ⟨by linarith [h.1],by linarith [h.2]⟩,fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  rw [hwin,he]
  apply and_congr_right
  intro hv
  have him : (F ((t:ℂ)^P.e,(y:ℂ))).im = 0 := by
    simpa [embedPair] using hreal' y (he.mpr hv)
  have rhs : realInput F (Characteristic.polyChart (realCenter b p) P.e p (t,v)) =
      (F ((t:ℂ)^P.e,(y:ℂ))).re := by
    unfold realInput
    rw [map_real_center]
    simp [chartMap,embedPair,y,ofReal_realCenter]
  rw [rhs]
  exact ⟨fun h => congrArg Complex.re h, fun h => Complex.ext h him⟩

end MixedLoewner.PuiseuxSheets
