import MixedLoewner.LowRankSpectrum

/-! # Intrinsic orders of retained ranks

Only the finite cutoff family is compared, so uniqueness invokes the
row bound `d+R`; it does not require constructing discarded ranks.
-/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem cutoff_unique_bounded {d r e M : ℕ} (hr : r≤d) (he : 0<e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) (E : ℝ) (hE : (M:ℝ)≤E) (bound : ∀ j : Fin d, mixedOrder d r j ≤ M)
    (H K K' : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0=1)
    (hK : ∀ i, AnalyticAt ℝ (K i) 0) (hK' : ∀ i, AnalyticAt ℝ (K' i) 0)
    (hi : ∀ j<d-r, inputTrace v j e E H K =ᶠ[𝓝 0] inputTrace v j e E H K')
    (ho : ∀ j<r, nextOutput v w j e E H K =ᶠ[𝓝 0] nextOutput v w j e E H K') :
    ∀ i, K i =ᶠ[𝓝 0] K' i := by
  apply analytic_trace_unique hr he v w hv hw _ E (fun j => (Nat.cast_le.mpr (bound j)).trans hE)
    H K K' hH h₀ hK hK'
  intro j
  change mixedRow v w r e E H K j =ᶠ[𝓝 0] mixedRow v w r e E H K' j
  by_cases hj : j.val<d-r
  · simpa only [row_input _ _ _ _ _ j hj] using hi j.val hj
  · have hl := j.isLt
    simpa only [row_output _ _ _ _ _ j (le_of_not_gt hj)] using ho (j.val-(d-r)) (by omega)


theorem carriesRetainedRank_order {d e k m n R : ℕ} (hR : R < d) (r : Fin R) (he : 0<e) (hk : e*(d+R)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (ψ : Fin d → ℝ → ℝ)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) {a b : ℝ} (hb : b≠0)
    (A : CarriesRetainedRank v w ψ r e k m B a) (D : CarriesRetainedRank v w ψ r e k n B b) :
    m≤n ∧ (a≠0 → m=n ∧ a=b) := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((d+R:ℕ):ℝ)≤E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]; exact_mod_cast hk
  obtain ⟨U,K,φ,au,ak,pu,iu,ou,pk,ga⟩ := A
  obtain ⟨U',K',φ',au',ak',pu',iu',ou',pk',gb⟩ := D
  have ue (i) : U i =ᶠ[𝓝 0] U' i := by
    apply analytic_germ_of_right (au i) (au' i)
    filter_upwards [pu i,pu' i,self_mem_nhdsWithin] with t ht ht' hpos
    exact mul_left_cancel₀ (pow_ne_zero k (ne_of_gt hpos)) (ht.symm.trans ht')
  have inputEq (j) : inputTrace v j e E H U =ᶠ[𝓝 0] inputTrace v j e E H U' := by
    filter_upwards [eventually_all.mpr (fun i => normalizedIterate_congr (H:=H i) (ue i) e E j)] with t h
    simp [inputTrace,h]
  have bound (T : Fin (R+1)) (j : Fin d) : mixedOrder d T.val j ≤ d+R := by
    have ht := T.isLt; have hj := j.isLt; unfold mixedOrder; split <;> omega
  have ke (T : Fin (R+1)) := cutoff_unique_bounded (r:=T.val) (by omega) he v w hv hw E hE (bound T) H (K T) (K' T)
    (fun i => (centerMultiplier_analytic hB _ _).1) (fun i => (centerMultiplier_analytic hB _ _).2)
    (ak T) (ak' T) (fun j hj => ((iu T j hj).trans (inputEq j)).trans (iu' T j hj).symm)
    (fun j hj => (ou T j hj).trans (ou' T j hj).symm)
  have waveEq (i) : φ i =ᶠ[𝓝[>] 0] φ' i := by
    apply characteristicAbscissa_cancel he hB (v i)
    filter_upwards [pk i,pk' i,nhdsWithin_le_nhds (ke r.castSucc i),nhdsWithin_le_nhds (ke r.succ i)] with t h h' hr hsucc
    simp only [Function.comp_apply,h,h',hr,hsucc]
  obtain ⟨G,hG⟩ := ga 1 (by decide)
  obtain ⟨Q,hQ⟩ := gb 1 (by decide)
  let line := fun t : ℝ => (t,(1:ℝ))
  have hl : AnalyticAt ℝ line 0 := analyticAt_id.prod analyticAt_const
  have ht := hl.continuousAt.tendsto
  have ce := companion_chart_congr he (Nat.lt_succ_self e) v w hB φ φ' waveEq 1
  have coh : (fun t : ℝ => t^(k+m-e*d+1*r.val)*G (line t)) =ᶠ[𝓝[>] 0]
      fun t => t^(k+n-e*d+1*r.val)*Q (line t) := by
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (hG 1).2.2),nhdsWithin_le_nhds (ht.eventually (hQ 1).2.2),
      nhdsWithin_le_nhds (ht.eventually ce),self_mem_nhdsWithin] with t h q eq' hpos
    exact ((h hpos).symm.trans (eq' hpos)).trans (q hpos)
  have hf : (r.val.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r.val
  have valG : G (line 0)=a/(r.val.factorial:ℝ) := by simpa [line] using (hG 1).2.1
  have valQ : Q (line 0)=b/(r.val.factorial:ℝ) := by simpa [line] using (hQ 1).2.1
  obtain ⟨le,nonzero⟩ := measured_order ((hG 1).1.comp_of_eq hl rfl) ((hQ 1).1.comp_of_eq hl rfl)
    (by change Q (line 0) ≠ 0; rw [valQ]; exact div_ne_zero hb hf) coh
  have hr := r.isLt
  have base := (Nat.mul_le_mul_left e (by omega : d≤d+R)).trans hk
  refine ⟨by omega,fun ha => ?_⟩
  obtain ⟨height,sign⟩ := nonzero (by change G (line 0) ≠ 0; rw [valG]; exact div_ne_zero ha hf)
  refine ⟨by omega,?_⟩
  change G (line 0)=Q (line 0) at sign
  rw [valG,valQ] at sign
  exact (div_left_inj' hf).mp sign

end
end MixedLoewner.RamifiedTrace
