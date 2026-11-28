import MixedLoewner.KernelFitChart
import MixedLoewner.EffectiveDegree
import MixedLoewner.PowerSeriesJet

/-! # The admissible trace normalization from Taylor degree

Pulling an analytic function of order M back under the radial dilation
x ↦ x·v gives a factor x^M jointly in analytic direction parameters.
Vertical differentiation lowers the Taylor degree by its order, giving
all input rows for the rank-zero characteristic fit on the ramified center. -/

noncomputable section
open Complex Filter Set FormalMultilinearSeries
open scoped Topology
namespace MixedLoewner.Characteristic
open RamifiedTrace

private theorem factor_scalar_series {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {M : ℕ} (hp : HasFPowerSeriesAt f p 0) (hz : ∀ n < M, p.coeff n=0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 0, f x=x^M*g x := by
  let q := ((Function.swap dslope 0)^[M]) f
  have hq := hp.has_fpower_series_iterate_dslope_fslope M
  refine ⟨q,hq.analyticAt,?_⟩
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp,hasFPowerSeriesAt_iff'.mp hq] with t ht hq'
  obtain ⟨y,hy,hs⟩ := ht.exists_hasSum_smul_of_apply_eq_zero hz
  simp only [FormalMultilinearSeries.coeff_iterate_fslope] at hq'
  have h := hq'.unique hs
  simpa [q,sub_zero,smul_eq_mul,← h] using hy.symm

theorem analytic_radial_dilation {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} {M : ℕ}
    (hp : HasFPowerSeriesAt U p 0) (hz : ∀ n<M, ∀ w : ℂ, p n (fun _ => w)=0)
    {q : ℝ → ℂ} (hq : AnalyticAt ℝ q 0) :
    ∃ G : ℝ × ℝ → ℝ, AnalyticAt ℝ G (0,0) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), U (z.1 • q z.2)=z.1^M*G z := by
  let F (z : ℝ × ℝ) := U (z.1 • q z.2)
  have hq' : AnalyticAt ℝ (fun z : ℝ × ℝ => q z.2) (0,0) := hq.comp_of_eq analyticAt_snd rfl
  have hf : AnalyticAt ℝ F (0,0) := hp.analyticAt.comp_of_eq (analyticAt_fst.smul hq') (zero_smul _ _)
  apply ChartDivision.analytic_divide_from_slices hf M
  apply Eventually.of_forall
  intro a
  let b (n : ℕ) := p n (fun _ => q a)
  let l (t : ℝ) := t • q a
  have hl : Tendsto l (𝓝 0) (𝓝 0) := by
    simpa [l] using ((tendsto_id (x:=𝓝 (0:ℝ))).smul_const (q a))
  have hs : HasFPowerSeriesAt (fun t : ℝ => F (t,a)) (ofScalars ℝ b) 0 := by
    apply represents_iff.mpr
    filter_upwards [hl.eventually hp.eventually_hasSum] with t ht
    simp only [zero_add] at ht
    convert ht using 1
    funext n
    have hh := (p n).map_smul_univ (fun _ => t) (fun _ => q a)
    simpa [b,l,smul_eq_mul,mul_comm] using hh.symm
  apply factor_scalar_series hs
  simpa only [coeff_ofScalars] using (fun n hn => hz n hn (q a) : ∀ n<M, b n=0)

def verticalSeries (p : FormalMultilinearSeries ℝ ℂ ℝ) : ℕ → FormalMultilinearSeries ℝ ℂ ℝ
  | 0 => p
  | n+1 => (ContinuousLinearMap.apply ℝ ℝ I).compFormalMultilinearSeries (verticalSeries p n).derivSeries

theorem vertical_has_series {F : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt F p 0) (j : ℕ) :
    HasFPowerSeriesAt (verticalDerivs j F) (verticalSeries p j) 0 := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r,(ContinuousLinearMap.apply ℝ ℝ I).comp_hasFPowerSeriesOnBall hr.fderiv⟩

theorem verticalSeries_zero {p : FormalMultilinearSeries ℝ ℂ ℝ} {n j : ℕ}
    (hz : p (n+j)=0) : verticalSeries p j n=0 := by
  induction j generalizing n with
  | zero => simpa [verticalSeries] using hz
  | succ j ih =>
    have hh := (verticalSeries p j).derivSeries_eq_zero (ih (n:=n+1) (by rw [show n+1+j=n+(j+1) by omega]; exact hz))
    ext v
    simp [verticalSeries,ContinuousLinearMap.compFormalMultilinearSeries_apply,hh]

/-- For a Taylor input with no terms of degree below M, all physical vertical
trace rows have the exact required analytic divisibility by t^(e(M−j)). -/
theorem admissible_input_rows {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} {M : ℕ}
    (hp : HasFPowerSeriesAt U p 0) (hz : ∀ n<M, p n=0)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (e : ℕ) (he : 0<e) (j : ℕ) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), verticalDerivs j U (centerPoint e B t)=t^(e*M-e*j)*R t := by
  let q (t : ℝ) := (1:ℂ)+(t*B t) • I
  have hq : AnalyticAt ℝ q 0 := analyticAt_const.add ((analyticAt_id.mul hB).smul analyticAt_const)
  have hj := vertical_has_series hp j
  have hz' (n : ℕ) (hn : n<M-j) (w : ℂ) : verticalSeries p j n (fun _ => w)=0 := by
    rw [verticalSeries_zero (hz (n+j) (by omega))]; rfl
  obtain ⟨G,hG,hg⟩ := analytic_radial_dilation hj hz' hq
  let l (t : ℝ) := (t^e,t)
  have hl : AnalyticAt ℝ l 0 := (analyticAt_id.pow e).prod analyticAt_id
  have hl0 : l 0=(0,0) := by simp [l,zero_pow he.ne']
  refine ⟨G ∘ l,hG.comp_of_eq hl hl0,?_⟩
  filter_upwards [(hl0 ▸ hl.continuousAt.tendsto).eventually hg] with t ht
  have hh : t^e • q t=centerPoint e B t := by
    apply Complex.ext
    · simp only [q,centerPoint,add_re,smul_re,one_re,I_re,smul_eq_mul,mul_one,mul_zero,add_zero]
    · simp only [q,centerPoint,add_im,smul_im,one_im,I_im,smul_eq_mul,mul_one,zero_add,pow_succ]; ring
  simpa only [l,hh,←pow_mul,Nat.mul_sub,Function.comp_apply] using ht


open MixedLoewner.Analytic

private theorem zero_mixed_input (bs : List ℂ) : mixed bs (fun _ => 0) = fun _ => 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    funext z
    simp [mixed,ih,factor,dz,dbar]

/-- Remove all homogeneous terms killed before the effective degree. This
leaves the actual mixed output unchanged as a germ and simultaneously
supplies every admissibly normalized vertical trace of that representative. -/
theorem admissible_rows_of_effective_degree {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    {bs : List ℂ} {M e : ℕ} (hp : HasFPowerSeriesAt U p 0) (heff : EffectiveDegree p bs M)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (he : 0 < e) :
    let U' := U-p.partialSum M
    AnalyticAt ℝ U' 0 ∧ mixed bs (asComplex U') =ᶠ[𝓝 0] mixed bs (asComplex U) ∧
    ∀ j : ℕ, ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), verticalDerivs j U' (centerPoint e B t)=t^(e*M-e*j)*R t := by
  let q := p-PowerSeriesJet.truncate p M
  let U' := U-p.partialSum M
  have hq : HasFPowerSeriesAt U' q 0 := hp.sub (PowerSeriesJet.hasFPowerSeriesAt_partialSum p M)
  have hzero (n : ℕ) (hn : n<M) : q n=0 := by simp [q,PowerSeriesJet.truncate,hn]
  refine ⟨hq.analyticAt,?_,admissible_input_rows hq hzero hB e he⟩
  let pc := ofRealCLM.compFormalMultilinearSeries p
  let qc := ofRealCLM.compFormalMultilinearSeries q
  have hnon := (effectiveDegree_output_order heff).2.1
  have eqn (n : ℕ) (w : ℂ) :
      mixedSeries bs qc n (fun _ => w)=mixedSeries bs pc n (fun _ => w) := by
    by_cases hn : n+bs.length<M
    · have hz : qc (n+bs.length)=0 := by
        ext v; simp [qc,ContinuousLinearMap.compFormalMultilinearSeries_apply,hzero _ hn]
      have ht := mixed_homogeneous_component qc (n+bs.length) bs w
      simp only [hz,ContinuousMultilinearMap.zero_apply,zero_mixed_input,not_lt.mpr (Nat.le_add_left _ _),
        if_false,Nat.add_sub_cancel] at ht
      have hf : n+bs.length-bs.length=n := by omega
      exact (congrArg (fun k => mixedSeries bs qc k (fun _ => w)) hf.symm).trans
        (ht.symm.trans (hnon n (by omega) w).symm)
    · have hc : qc (n+bs.length)=pc (n+bs.length) := by
        simp [q,qc,pc,ContinuousLinearMap.compFormalMultilinearSeries_apply,PowerSeriesJet.truncate,hn]
      rw [mixedSeries_congr bs n hc]
  have h₁ := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hq) bs
  have h₂ := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs
  filter_upwards [h₁.eventually_hasSum,h₂.eventually_hasSum] with z ha hb
  simpa only [zero_add] using ha.unique (hb.congr_fun (fun n => eqn n z))

end MixedLoewner.Characteristic
