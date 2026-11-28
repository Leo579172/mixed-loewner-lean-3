import MixedLoewner.PhysicalRankM5
import MixedLoewner.CompanionSum
import MixedLoewner.SurvivingRank

/-! # Intrinsic order and signed coefficient of an actual physical rank -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Every cutoff of a prescribed family of input amplitudes is unique as
an analytic germ, including the endpoints. -/
theorem cutoff_unique {d r e : ℕ} (hr : r≤d) (he : 0<e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ)≤E)
    (H K K' : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0=1)
    (hK : ∀ i, AnalyticAt ℝ (K i) 0) (hK' : ∀ i, AnalyticAt ℝ (K' i) 0)
    (hi : ∀ j<d-r, inputTrace v j e E H K =ᶠ[𝓝 0] inputTrace v j e E H K')
    (ho : ∀ j<r, nextOutput v w j e E H K =ᶠ[𝓝 0] nextOutput v w j e E H K') :
    ∀ i, K i =ᶠ[𝓝 0] K' i := by
  have bound (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt; unfold mixedOrder; split <;> omega
  apply analytic_trace_unique hr he v w hv hw _ E (fun j => (Nat.cast_le.mpr (bound j)).trans hE)
    H K K' hH h₀ hK hK'
  intro j
  change mixedRow v w r e E H K j =ᶠ[𝓝 0] mixedRow v w r e E H K' j
  by_cases hj : j.val<d-r
  · simpa only [row_input _ _ _ _ _ j hj] using hi j.val hj
  · have hl := j.isLt
    simpa only [row_output _ _ _ _ _ j (le_of_not_gt hj)] using ho (j.val-(d-r)) (by omega)

/-- Matching ordinary wave germs have identical full complementary fields
on each fine angular chart. No differentiability assumption is necessary
for this germ-congruence assertion. -/
theorem companion_chart_congr {d e q : ℕ} (he : 0<e) (hq : e<q) (v w : Fin d → ℝ)
    {b : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (φ ψ : Fin d → ℝ → ℝ)
    (eqW : ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i) (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 → let z:=polyChart (centerHeight b e) e q p
      characteristicY v w (kernel v φ) z = characteristicY v w (kernel v ψ) z := by
  have loc (i : Fin d) : ∀ᶠ x in 𝓝[>] (0:ℝ), φ i =ᶠ[𝓝 x] ψ i := by
    have ne := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (eqW i))
    filter_upwards [nhdsWithin_le_nhds ne,self_mem_nhdsWithin] with x near hx
    filter_upwards [near,lt_mem_nhds (show 0<x from hx)] with y h hy
    exact h hy
  filter_upwards [eventually_all.mpr (fun i => fine_abscissa_eventually he hq hb (v i) a (loc i))] with p hp ht
  let z := polyChart (centerHeight b e) e q p
  have eqK : kernel v φ =ᶠ[𝓝 z] kernel v ψ := by
    filter_upwards [eventually_all.mpr fun i => (coord (v i)).continuous.continuousAt.tendsto.eventually (hp i ht)] with u hu
    simp only [kernel,waves,hu]
  unfold characteristicY
  apply Finset.sum_congr rfl
  intro i _
  rw [(directions_congr_germ eqK _).eq_of_nhds]

/-- Two mode extractions of the same rank of the same fitted kernel agree
on the true order and coefficient whenever the second coefficient is a unit.
In particular a zero prediction remains a lower bound, while a nonzero
prediction fixes both the order and the sign independently of the extraction. -/
theorem carriesRank_order {d e k m n : ℕ} (r : Fin d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (ψ : Fin d → ℝ → ℝ)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) {a b : ℝ} (hb : b≠0)
    (A : CarriesRank v w ψ r e k m B a) (D : CarriesRank v w ψ r e k n B b) :
    m≤n ∧ (a≠0 → m=n ∧ a=b) := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((2*d-1:ℕ):ℝ)≤E := by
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
  have ke (R : Fin (d+1)) := cutoff_unique (r:=R.val) (by omega) he v w hv hw E hE H (K R) (K' R)
    (fun i => (centerMultiplier_analytic hB _ _).1) (fun i => (centerMultiplier_analytic hB _ _).2)
    (ak R) (ak' R) (fun j hj => ((iu R j hj).trans (inputEq j)).trans (iu' R j hj).symm)
    (fun j hj => (ou R j hj).trans (ou' R j hj).symm)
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
  have base := (Nat.mul_le_mul_left e (by omega : d≤2*d-1)).trans hk
  refine ⟨by omega,fun ha => ?_⟩
  obtain ⟨height,sign⟩ := nonzero (by change G (line 0) ≠ 0; rw [valG]; exact div_ne_zero ha hf)
  refine ⟨by omega,?_⟩
  change G (line 0)=Q (line 0) at sign
  rw [valG,valQ] at sign
  exact (div_left_inj' hf).mp sign

end
end MixedLoewner.RamifiedTrace
