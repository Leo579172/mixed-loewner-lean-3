import MixedLoewner.WaveGerms

/-! # Recombining a finite collection of physical pure modes on each angular chart -/
open Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- On every fine angular chart the characteristic abscissa tends to zero
through positive values whenever the radial parameter is positive. -/
theorem fine_abscissa_eventually {e q : ℕ} (he : 0 < e) (hq : e < q)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (c a : ℝ) {P : ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → P (coord c (polyChart (centerHeight B e) e q z)) := by
  let C := polyChart (centerHeight B e) e q
  have hC : AnalyticAt ℝ C (0,a) := polyChart_center_analytic hB e q a
  have hC0 : C (0,a)=0 := by simp [C,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : q≠0)]
  have hc : Tendsto (fun z => coord c (C z)) (𝓝 (0,a)) (𝓝 0) := by
    simpa only [hC0,map_zero] using (coord c).continuous.continuousAt.tendsto.comp hC.continuousAt.tendsto
  have hb : AnalyticAt ℝ (fun z : ℝ × ℝ => B z.1) (0,a) := hB.comp_of_eq analyticAt_fst rfl
  have hu : AnalyticAt ℝ (waveChartUnit B c e q) (0,a) :=
    (analyticAt_const.add ((analyticAt_const.mul analyticAt_fst).mul hb)).add
        ((analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_snd)
  have h₀ : 0 < waveChartUnit B c e q (0,a) := by simp [waveChartUnit,zero_pow (by omega : q-e ≠ 0)]
  filter_upwards [hc.eventually (eventually_nhdsWithin_iff.mp hp),hu.continuousAt.eventually (lt_mem_nhds h₀)] with z h hunit hz
  apply h
  change 0 < coord c (C z)
  have hpow : z.1^q = z.1^e*z.1^(q-e) := by rw [← pow_add]; congr 1; omega
  have fac : coord c (C z)=z.1^e*waveChartUnit B c e q z := by
    simp only [coord_apply,C,polyChart,centerHeight,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add,
      hpow,waveChartUnit,pow_succ]
    ring
  rw [fac]
  exact mul_pos (pow_pos hz _) hunit

private theorem iterated_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ) (x : ℝ)
    (h : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    iteratedDeriv n (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = 0 := by
      induction j with
      | zero => rfl
      | succ j hj => simp [iteratedDeriv_succ,hj]
    rw [hz]
    rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change iteratedDeriv n (f i + fun y => ∑ j ∈ s, f j y) x = _
    rw [iteratedDeriv_add (h i (Finset.mem_insert_self _ _)).contDiffAt
      (Finset.analyticAt_sum _ (fun j hj => h j (Finset.mem_insert_of_mem hj))).contDiffAt,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

/-- An equality of ordinary positive germs is an equality of their full
complementary fields on the fine chart, after all characteristic derivatives. -/
theorem companion_chart_sum {d e q : ℕ} {ι : Type*} [Fintype ι]
    (he : 0 < e) (hq : e < q) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (φ : Fin d → ℝ → ℝ) (ψ : ι → Fin d → ℝ → ℝ)
    (identity : ∀ i, φ i =ᶠ[𝓝[>] 0] fun x => ∑ r, ψ r i x)
    (regular : ∀ r i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (ψ r i) x) (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
      let z := polyChart (centerHeight B e) e q p
      characteristicY v w (kernel v φ) z = ∑ r, characteristicY v w (kernel v (ψ r)) z := by
  classical
  have atpoint (i : Fin d) : ∀ᶠ x in 𝓝[>] (0:ℝ),
      AnalyticAt ℝ (φ i) x ∧ (∀ r, AnalyticAt ℝ (ψ r i) x) ∧
      iteratedDeriv d (φ i) x = ∑ r, iteratedDeriv d (ψ r i) x := by
    have ne := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (identity i))
    filter_upwards [nhdsWithin_le_nhds ne,eventually_all.mpr (fun r => regular r i),self_mem_nhdsWithin] with x near hx hp
    have eq' : φ i =ᶠ[𝓝 x] fun y => ∑ r, ψ r i y := by
      filter_upwards [near,lt_mem_nhds (show 0<x from hp)] with y h hy
      exact h hy
    exact ⟨(Finset.analyticAt_sum _ fun r _ => hx r).congr eq'.symm,hx,
      (eq'.iteratedDeriv_eq d).trans (iterated_derivative_sum Finset.univ (fun r => ψ r i) d x (fun r _ => hx r))⟩
  filter_upwards [eventually_all.mpr (fun i => fine_abscissa_eventually he hq hB (v i) a (atpoint i))] with p ht hp
  let z := polyChart (centerHeight B e) e q p
  change characteristicY v w (kernel v φ) z = ∑ r, characteristicY v w (kernel v (ψ r)) z
  rw [characteristicY_kernel _ _ hv _ _ (fun i => (ht i hp).1)]
  simp_rw [show ∀ r, characteristicY v w (kernel v (ψ r)) z =
      ∑ i, w i * iteratedDeriv d (ψ r i) (coord (v i) z) from fun r =>
        characteristicY_kernel _ _ hv _ _ (fun i => (ht i hp).2.1 r)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [(ht i hp).2.2, Finset.mul_sum]

end
end MixedLoewner.RamifiedTrace
