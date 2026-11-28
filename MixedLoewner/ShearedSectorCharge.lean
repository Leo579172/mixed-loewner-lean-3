import MixedLoewner.ShearedSectorEndpoints
import MixedLoewner.PreparedTangentShear
import MixedLoewner.CrossingHomotopy
import MixedLoewner.AffineChartCharges

/-! A shear fixing the central ray preserves its signed charge. The path of
tilted transverse segments avoids the isolated zero, and its two endpoints
avoid the projection zero set on every sufficiently narrow window. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic Crossings

private theorem chartCharge_eqOn {f g : ℝ→ℂ} {r : ℝ}
    (e : EqOn f g (Ioo (-r) r)) : chartCharge f r = chartCharge g r := by
  classical
  have sets : {t : ℝ | t∈Ioo (-r) r ∧ (f t).re=0} = {t : ℝ | t∈Ioo (-r) r ∧ (g t).re=0} := by
    ext t
    exact and_congr_right fun ht => by rw [e ht]
  have sites : realCrossingSites f r=realCrossingSites g r := by simp only [realCrossingSites,sets]
  unfold chartCharge
  rw [sites]
  apply Finset.sum_congr rfl
  intro t ht
  have tin : t∈Ioo (-r) r := by
    unfold realCrossingSites at ht
    split at ht
    · rename_i hf
      exact (hf.mem_toFinset.mp ht).1
    · contradiction
  have eq := e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds tin)
  apply crossingCharge_scaled_germ (scale:=1) (μ:=1) zero_lt_one zero_lt_one
  · simpa only [one_mul] using eq.mono (fun x hx => congrArg Complex.re hx)
  · simp only [eq.self_of_nhds,one_mul]

/-- Germ-equivalent planar fields give identical charges on each fixed
physical window, for every sufficiently small positive radius. -/
theorem eventually_sector_charge_congr {F G : ℂ → ℂ} (he : F =ᶠ[𝓝 0] G) (r : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, chartCharge (physicalSector F ρ) r = chartCharge (physicalSector G ρ) r := by
  filter_upwards [eventually_sector_germ he r] with ρ h
  exact chartCharge_eqOn fun _ ht => h _ (Ioo_subset_Icc_self ht)

private theorem tiltVector_ne_zero (τ s v : ℝ) : tiltVector τ s v ≠ 0 := by
  intro h
  have hv : v=0 := congrArg Complex.im h
  simpa [tiltVector,hv] using congrArg Complex.re h

private theorem tiltVector_analytic (τ s x : ℝ) : AnalyticAt ℝ (tiltVector τ s) x := by
  change AnalyticAt ℝ (fun v : ℝ => (⟨1+s*τ*v,v⟩ : ℂ)) x
  simp_rw [Complex.mk_eq_add_mul_I]
  apply AnalyticAt.add
  · exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  · exact ((Complex.ofRealCLM.analyticAt _) : AnalyticAt ℝ (fun v : ℝ => (v:ℂ)) x).mul analyticAt_const

/-- For an analytic planar field with nontrivial real projection and no
zeros near the punctured origin, a transverse shear preserves the signed
crossing charge; the aperture is chosen before the positive radius. -/
theorem eventually_chartCharge_tangentShear {F : ℂ→ℂ} (hF : AnalyticAt ℝ F 0)
    (hn : ¬(fun z => (F z).re) =ᶠ[𝓝 0] 0) (hi : ∀ᶠ z in 𝓝 (0:ℂ), z≠0 → F z≠0) (τ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector F ρ) r = chartCharge (physicalSector (F ∘ tangentShear τ) ρ) r := by
  have endp := sheared_endpoints ((Complex.reCLM.analyticAt _).comp hF) hn τ
  have pos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_id.mono_right (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have neg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) := by
    have hh : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) := by simpa using (tendsto_neg_nhdsGT (a:=(0:ℝ)))
    exact hh.mono_right (nhdsWithin_mono 0 (fun x hx => ne_of_lt hx))
  filter_upwards [pos.eventually endp,neg.eventually endp,self_mem_nhdsWithin] with r ep em hr
  let K := Icc (0:ℝ) 1 ×ˢ Icc (-r) r
  let z (ρ : ℝ) (w : ℝ×ℝ) := (ρ:ℂ)*tiltVector τ w.1 w.2
  have cont : Continuous (Function.uncurry z) :=
    (continuous_ofReal.comp continuous_fst).mul ((tiltVector_cont τ).comp continuous_snd)
  have reg : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ w∈K, AnalyticAt ℝ F (z ρ w) ∧ (z ρ w≠0 → F (z ρ w)≠0) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro w _
    have lim : Tendsto (Function.uncurry z) (𝓝 (0,w)) (𝓝 0) := by simpa only [Function.uncurry,z,Complex.ofReal_zero,zero_mul] using cont.continuousAt.tendsto (x:=(0,w))
    exact lim.eventually (hF.eventually_analyticAt.and hi)
  filter_upwards [ep,em,reg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ρ hR hL hreg hρ
  let H (s v : ℝ) := F (z ρ (s,v))
  have hc : ContinuousOn (Function.uncurry H) K := by
    intro w hw
    exact ((hreg w hw).1.continuousAt.comp (cont.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
  have nz (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (v : ℝ) (hv : v∈Icc (-r) r) : H s v ≠ 0 :=
    (hreg (s,v) ⟨hs,hv⟩).2 (mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hρ)) (tiltVector_ne_zero τ s v))
  have hle : -r≤r := by have : 0<r := hr; linarith
  have fin (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : {v : ℝ | v∈Ioo (-r) r ∧ (H s v).re=0}.Finite := by
    have regS : AnalyticOnNhd ℝ (H s) (Icc (-r) r) := by
      intro v hv
      have line : AnalyticAt ℝ (fun t => (ρ:ℂ)*tiltVector τ s t) v := analyticAt_const.mul (tiltVector_analytic τ s v)
      exact (hreg (s,v) ⟨hs,hv⟩).1.comp (f:=fun t => (ρ:ℂ)*tiltVector τ s t) line
    obtain ⟨S,hS⟩ := real_analytic_projection_zeros hle regS (hR s hs)
    have eq : {v : ℝ | v∈Ioo (-r) r ∧ (H s v).re=0}=(S:Set ℝ) := Set.ext fun v => (hS v).symm
    rw [eq]; exact S.finite_toSet
  have sites (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (v : ℝ) :
      v∈realCrossingSites (H s) r ↔ v∈Ioo (-r) r ∧ (H s v).re=0 := by
    rw [realCrossingSites,dif_pos (fin s hs),Set.Finite.mem_toFinset]
    rfl
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have eq := charge_sums_homotopy (H:=H) (realCrossingSites (H 0) r) (realCrossingSites (H 1) r)
    hle hc nz hL hR (sites 0 h0) (sites 1 h1)
  have e0 : H 0=physicalSector F ρ := by
    funext v; apply congrArg F
    apply Complex.ext <;> simp [z,tiltVector]
  have e1 : H 1=physicalSector (F ∘ tangentShear τ) ρ := by
    funext v; apply congrArg F
    apply Complex.ext <;> simp [z,tiltVector] <;> ring
  change chartCharge (H 0) r = chartCharge (H 1) r at eq
  rwa [e0,e1] at eq

end MixedLoewner.Characteristic
