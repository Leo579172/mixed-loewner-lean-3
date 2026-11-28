import MixedLoewner.SignedChartWeight
import MixedLoewner.RawTrace

/-! # The actual weight of a zero-trace fitted input

A nonzero angular profile of the projected differential field determines the
order of a fitted input with zero vertical traces. All characteristic
cofactors then have a common primitive as their initial angular profile. -/

noncomputable section
open Filter Set
open scoped Topology
namespace MixedLoewner.Characteristic

private theorem boundary_eq_of_equal_weight {A D : ℝ × ℝ → ℝ} {v : ℝ} {k : ℤ}
    (ha : AnalyticAt ℝ A (0,v)) (hd : AnalyticAt ℝ D (0,v))
    (he : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), 0 < z.1 → z.1^k*A z = z.1^k*D z) :
    (fun a => A (0,a)) =ᶠ[𝓝 v] (fun a => D (0,a)) := by
  have hnear : Tendsto (fun a : ℝ => ((0,a):ℝ × ℝ)) (𝓝 v) (𝓝 (0,v)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hnear.eventually ha.eventually_analyticAt,hnear.eventually hd.eventually_analyticAt,
    hnear.eventually (eventually_eventually_nhds.mpr he)] with a hA hD hh
  have ht : Tendsto (fun t : ℝ => (t,a)) (𝓝[>] 0) (𝓝 (0,a)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hA.continuousAt.tendsto.comp ht) (hD.continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually hh,self_mem_nhdsWithin] with t h ht
  exact mul_left_cancel₀ (zpow_ne_zero _ (ne_of_gt ht)) (h ht)

private theorem boundary_zero_of_lower_weight {A D : ℝ × ℝ → ℝ} {v : ℝ} {k l : ℤ}
    (hkl : k < l) (ha : AnalyticAt ℝ A (0,v)) (hd : AnalyticAt ℝ D (0,v))
    (he : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), 0 < z.1 → z.1^k*A z = z.1^l*D z) :
    ∀ᶠ a in 𝓝 v, A (0,a) = 0 := by
  let m := (l-k).toNat
  have hm : (m:ℤ)=l-k := Int.toNat_of_nonneg (by omega)
  have hm0 : m ≠ 0 := by omega
  let E (z : ℝ × ℝ) := z.1^m*D z
  have hE : AnalyticAt ℝ E (0,v) := (analyticAt_fst.pow m).mul hd
  have h := boundary_eq_of_equal_weight ha hE (k:=k) (by
    filter_upwards [he] with z hh
    intro hz
    rw [hh hz]
    change z.1^l*D z=z.1^k*(z.1^m*D z)
    rw [← mul_assoc,← zpow_natCast z.1 m,← zpow_add₀ hz.ne',hm]
    congr 2; omega)
  filter_upwards [h] with a ha
  simpa [E,zero_pow hm0] using ha

/-- A zero-trace input having any joint analytic chart has weight exactly
h+ds if its full characteristic derivative has nonzero angular profile at
weight h. The first d angular data and the dth derivative are determined. -/
theorem raw_fit_weight {d e s h : ℕ} (he : 0 < e) (hes : e < s)
    (c : Fin d → ℝ) {B b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0) (h0 : b' 0 = 0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {A P : ℝ × ℝ → ℝ} (hA : AnalyticAt ℝ A (0,0)) (hP : AnalyticAt ℝ P (0,0))
    (hF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hraw : Carries B e s 0 0 F A) (hprojected : Carries B e s h 0 (characteristicH c F) P)
    (hPn : ¬ (∀ᶠ a in 𝓝 0, P (0,a)=0))
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0)) = 0) :
    ∃ G : ℝ × ℝ → ℝ, AnalyticAt ℝ G (0,0) ∧ Carries B e s (h+d*s) 0 F G ∧
      (∀ j < d, iteratedDeriv j (fun a => G (0,a)) 0=0) ∧
      iteratedDeriv d (fun a => G (0,a)) =ᶠ[𝓝 0] (fun a => P (0,a)) := by
  obtain ⟨n,hn,G,hG,hAG,hstop⟩ := ChartDivision.radial_initial_through hA (h+d*s+1)
  have hfit : Carries B e s n 0 F G := by
    filter_upwards [hraw,hAG] with z hr hg
    intro hz
    simpa only [pow_zero,one_mul,hg] using hr hz
  have jets := raw_boundary_zero_jets hF hG hfit traces
  let cs := (Finset.univ : Finset (Fin d)).toList.map c
  have hlen : cs.length=d := by simp [cs,Finset.length_toList]
  let k : ℤ := (n:ℤ)-(d:ℤ)*s
  let Q := signedDerived e s b' cs k G
  have hQ : AnalyticAt ℝ Q (0,0) := signedDerived_analytic hG hb cs e s k
  have hsigned : SignedCarries B e s k 0 (characteristicH c F) Q := by
    have hnat : k+(cs.length:ℤ)*s=(n:ℤ) := by simp [k,hlen]
    have hres := signed_directions_normalized he hes hb hB hG hF cs k (by
      rw [hnat]
      simpa only [SignedCarries,Carries,zpow_natCast] using hfit)
    simpa only [cs,List.map_map,Function.comp_def,characteristicH,Q] using hres
  have hQP : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0<z.1 → z.1^k*Q z=z.1^(h:ℤ)*P z := by
    filter_upwards [hsigned,hprojected] with z hq hp hz
    simpa only [zpow_natCast] using (hq hz).symm.trans (hp hz)
  have hk_le : k ≤ (h:ℤ) := by
    by_contra! hlt
    exact hPn (boundary_zero_of_lower_weight hlt hP hQ (hQP.mono fun z hz hpos => (hz hpos).symm))
  have hk_le' : n ≤ h+d*s := by
    change (n:ℤ)-(d:ℤ)*s ≤ (h:ℤ) at hk_le
    exact_mod_cast (show (n:ℤ) ≤ h+(d:ℤ)*s by linarith)
  have hGn := hstop.resolve_left (by omega)
  have hG0 : AnalyticAt ℝ (fun a => G (0,a)) 0 := hG.comp (analyticAt_const.prod analyticAt_id)
  have hdn := nonzero_dth_of_zero_jets hG0 jets hGn
  have hfiber : (fun a => Q (0,a)) =ᶠ[𝓝 0] iteratedDeriv d (fun a => G (0,a)) := by
    have hn' : ∀ᶠ a in 𝓝 0, AnalyticAt ℝ G (0,a) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hG.eventually_analyticAt
    filter_upwards [hn'] with a ha
    simpa only [Q,hlen] using signedDerived_boundary hes hb h0 cs k ha
  have hk : k = (h:ℤ) := by
    apply le_antisymm hk_le
    by_contra! hlt
    have hzero := boundary_zero_of_lower_weight hlt hQ hP hQP
    exact hdn ((hfiber.and hzero).mono fun a hh => hh.1.symm.trans hh.2)
  have hn_eq : n=h+d*s := by
    have hcast : (n:ℤ)=h+(d:ℤ)*s := by change (n:ℤ)-(d:ℤ)*s = h at hk; linarith
    exact_mod_cast hcast
  refine ⟨G,hG,hn_eq ▸ hfit,jets,hfiber.symm.trans ?_⟩
  exact boundary_eq_of_equal_weight hQ hP (k:=k) (by simpa only [hk] using hQP)

/-- All omitted-characteristic derivatives have the same analytic initial
primitive, obtained from the raw input and its vanishing traces. -/
theorem raw_fit_common_primitive {d e s h : ℕ} (hd : 0 < d) (he : 0 < e) (hes : e < s)
    (c : Fin d → ℝ) {B b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0) (h0 : b' 0 = 0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {A P : ℝ × ℝ → ℝ} (hA : AnalyticAt ℝ A (0,0)) (hP : AnalyticAt ℝ P (0,0))
    (hF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hraw : Carries B e s 0 0 F A) (hprojected : Carries B e s h 0 (characteristicH c F) P)
    (hPn : ¬ (∀ᶠ a in 𝓝 0, P (0,a)=0))
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0)) = 0) :
    ∃ (g : Fin d → ℝ × ℝ → ℝ) (J : ℝ → ℝ), AnalyticAt ℝ J 0 ∧ J 0 = 0 ∧
      deriv J =ᶠ[𝓝 0] (fun a => P (0,a)) ∧ ∀ i,
      AnalyticAt ℝ (g i) (0,0) ∧ Carries B e s (h+s) 0 (cofactor c i F) (g i) ∧
      (fun a => g i (0,a)) =ᶠ[𝓝 0] J := by
  obtain ⟨G,hG,hfit,jets,hder⟩ := raw_fit_weight he hes c hb h0 hB hA hP hF hraw hprojected hPn traces
  have hds : h+s+(d-1)*s=h+d*s := by
    cases d with
    | zero => omega
    | succ n => simp [Nat.succ_mul]; omega
  obtain ⟨g,hg⟩ := common_cofactor_profiles he hes c hb h0 hB hG hF (k:=h+s) (by rwa [hds])
  let f := fun a => G (0,a)
  let J := iteratedDeriv (d-1) f
  have hf : AnalyticAt ℝ f 0 := hG.comp (analyticAt_const.prod analyticAt_id)
  refine ⟨g,J,?_,jets (d-1) (by omega),?_,hg⟩
  · simpa only [J,iteratedDeriv_eq_iterate] using hf.iterated_deriv (d-1)
  · have hh : deriv J=iteratedDeriv d f := by
      rw [show d=(d-1)+1 by omega,iteratedDeriv_succ]
    rw [hh]
    exact hder

end MixedLoewner.Characteristic
