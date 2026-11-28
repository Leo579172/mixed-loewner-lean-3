import MixedLoewner.OrdinaryWave

/-! # Pulling a Puiseux wave back to a transverse analytic chart -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace

def waveChartUnit (B : ℝ → ℝ) (c : ℝ) (e p : ℕ) (z : ℝ × ℝ) :=
  1+c*z.1*B z.1+c*z.1^(p-e)*z.2

def waveChartProfile (B V : ℝ → ℝ) (c : ℝ) (e p k : ℕ) (z : ℝ × ℝ) :=
  let u := waveChartUnit B c e p z ^ (e:ℝ)⁻¹
  u^k * V (z.1 * u)

/-- Jointly analytic transverse normalization, even at the ramification point. -/
theorem waveChartProfile_analytic {B V : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hV : AnalyticAt ℝ V 0)
    (c a : ℝ) {e p : ℕ} (he : 0 < e) (hp : e < p) (k : ℕ) :
    AnalyticAt ℝ (waveChartProfile B V c e p k) (0,a) ∧
    waveChartProfile B V c e p k (0,a) = V 0 ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0 < z.1 →
      let x := z.1^e+c*(z.1^(e+1)*B z.1+z.1^p*z.2)
      (x^(e:ℝ)⁻¹)^k * V (x^(e:ℝ)⁻¹) = z.1^k * waveChartProfile B V c e p k z := by
  let U := waveChartUnit B c e p
  let u (z : ℝ × ℝ) := U z ^ (e:ℝ)⁻¹
  have hfd : AnalyticAt ℝ (fun z : ℝ × ℝ => B z.1) (0,a) := hB.comp_of_eq analyticAt_fst rfl
  have hU : AnalyticAt ℝ U (0,a) :=
    (analyticAt_const.add ((analyticAt_const.mul analyticAt_fst).mul hfd)).add
      ((analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_snd)
  have hU0 : U (0,a) = 1 := by simp [U,waveChartUnit,zero_pow (by omega : p-e ≠ 0)]
  have hu0 : u (0,a) = 1 := by simp [u,hU0]
  have hpos : 0 < U (0,a) := hU0.symm ▸ zero_lt_one
  have hnear := hU.continuousAt.eventually (lt_mem_nhds hpos)
  have halog : AnalyticAt ℝ (fun z => Real.exp (Real.log (U z)*(e:ℝ)⁻¹)) (0,a) :=
    analyticAt_rexp.comp (((analyticAt_log hpos).comp hU).mul analyticAt_const)
  have hu : AnalyticAt ℝ u (0,a) := halog.congr (hnear.mono fun z hz => (Real.rpow_def_of_pos hz _).symm)
  refine ⟨(hu.pow k).mul (hV.comp_of_eq (analyticAt_fst.mul hu) (by simp)), ?_, ?_⟩
  · change (u (0,a))^k * V (0*u (0,a)) = _
    simp [hu0]
  · filter_upwards [hnear] with z hz ht
    have hx : z.1^e+c*(z.1^(e+1)*B z.1+z.1^p*z.2) = z.1^e * U z := by
      have hpow : z.1^p = z.1^e * z.1^(p-e) := by rw [← pow_add,Nat.add_sub_of_le hp.le]
      simp only [U,waveChartUnit,pow_succ,hpow]; ring
    dsimp only
    rw [hx,Real.mul_rpow (pow_nonneg ht.le e) hz.le,Real.pow_rpow_inv_natCast ht.le he.ne']
    change (z.1*u z)^k * V (z.1*u z) = z.1^k * ((u z)^k * V (z.1*u z))
    rw [mul_pow,mul_assoc]

end MixedLoewner.RamifiedTrace
