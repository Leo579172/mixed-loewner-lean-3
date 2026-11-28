import MixedLoewner.CartesianExtension
import MixedLoewner.PuiseuxReality

/-! Uniform distance from the real axis to the holomorphic sheets of an
isolated real zero, with an explicit finite power loss on a positive ray.
This supplies the root factor part of the isolated-zero inequality. -/
noncomputable section
open Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

private theorem rightRealPowerLower {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0)
    (hn : ∀ᶠ x : ℝ in 𝓝[>] 0, a x ≠ 0) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, c*x^n ≤ |a x| := by
  have hfinite : ha.order ≠ ⊤ := by
    intro eq
    have he : ∀ᶠ x : ℝ in 𝓝[>] 0, a x = 0 := (ha.order_eq_top_iff.mp eq).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,h1,h2⟩ := (hn.and he).exists
    exact h1 h2
  obtain ⟨u,hu,hu0,hdecomp⟩ := ha.order_ne_top_iff.mp hfinite
  have h0 := abs_pos.mpr hu0
  have hbd : ∀ᶠ x in 𝓝 (0:ℝ), |u 0|/2 < |u x| :=
    hu.continuousAt.abs.eventually_const_lt (by linarith)
  refine ⟨ha.order.toNat,|u 0|/2,by positivity,?_⟩
  filter_upwards [hbd.filter_mono nhdsWithin_le_nhds,hdecomp.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x)] with x h he hx
  change 0 < x at hx
  simp only [zero_sub,sub_zero,he,smul_eq_mul,abs_mul,abs_pow,abs_of_pos hx]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right h.le (pow_nonneg hx.le ha.order.toNat)

/-- A holomorphic sheet through the origin taking only nonreal values for positive
parameters stays a power distance from every real number, uniformly. -/
theorem sheetPowerLower {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hn : ∀ᶠ t : ℝ in 𝓝[>] 0, (a (t:ℂ)).im ≠ 0) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ,
      c*t^n ≤ ‖(y:ℂ)-a (t:ℂ)‖ := by
  have hreal : AnalyticAt ℝ (fun t : ℝ => (a (t:ℂ)).im) 0 :=
    (Complex.imCLM.analyticAt _).comp
      ((ha.restrictScalars (𝕜:=ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))
  obtain ⟨n,c,hc,hb⟩ := rightRealPowerLower hreal hn
  refine ⟨n,c,hc,hb.mono ?_⟩
  intro t h y
  exact h.trans (by simpa using (Complex.abs_im_le_norm ((y:ℂ)-a (t:ℂ))))

theorem sheetProductPowerLower (hs : List (ℂ → ℂ))
    (ha : ∀ a ∈ hs, AnalyticAt ℂ a 0)
    (hn : ∀ a ∈ hs, ∀ᶠ t : ℝ in 𝓝[>] 0, (a (t:ℂ)).im ≠ 0) :
    ∃ (n : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ,
      c*t^n ≤ ‖(hs.map (fun a => (y:ℂ)-a (t:ℂ))).prod‖ := by
  induction hs with
  | nil => exact ⟨0,1,by norm_num,by simp⟩
  | cons a hs ih =>
    obtain ⟨n,c,hc,h⟩ := sheetPowerLower (ha a (by simp)) (hn a (by simp))
    obtain ⟨m,b,hb,h'⟩ := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hn z (by simp [hz]))
    refine ⟨n+m,c*b,mul_pos hc hb,?_⟩
    filter_upwards [h,h',(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t ht ht' hp
    intro y
    simp only [List.map_cons,List.prod_cons,norm_mul,pow_add]
    calc
      _ = (c*t^n)*(b*t^m) := by ring
      _ ≤ _ := mul_le_mul (ht y) (ht' y) (mul_nonneg hb.le (pow_nonneg hp.le _)) (norm_nonneg _)

/-- A real parameter slice of a Cartesian holomorphic extension cannot have a
real zero on a sheet through the origin when the real field has an isolated zero. -/
theorem sheet_nonreal_of_isolation {f : ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hi : IsolatedZero f)
    (hres : ∀ᶠ z : ℂ in 𝓝 0, F ((z.re:ℂ),(z.im:ℂ)) = f z) {E : ℕ} (hE : 0 < E)
    {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0)
    (hz : ∀ᶠ t : ℂ in 𝓝 0, F (t^E,a t) = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (a (t:ℂ)).im ≠ 0 := by
  let P (t : ℝ) : ℂ := (t:ℂ)^E + ((a (t:ℂ)).re : ℂ)*I
  have c : ContinuousAt P 0 := by fun_prop (disch := simpa using ha.continuousAt)
  have p0 : P 0 = 0 := by simp [P,ha0,zero_pow hE.ne']
  have cp : Tendsto P (𝓝 0) (𝓝 0) := p0 ▸ c.tendsto
  have co : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto
  obtain ⟨r,hr,hn⟩ := hi.2
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ‖P t‖ < r := c.norm.eventually_lt_const (by simpa [p0] using hr)
  filter_upwards [(cp.eventually hres).filter_mono nhdsWithin_le_nhds,
    (co.eventually hz).filter_mono nhdsWithin_le_nhds,small.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t ht hroot hs hp
  intro him
  have pr : (P t).re = t^E := by simp [P,←Complex.ofReal_pow]
  have pi : (P t).im = (a (t:ℂ)).re := by simp [P,←Complex.ofReal_pow]
  have he : (((a (t:ℂ)).re:ℂ)) = a (t:ℂ) := by apply Complex.ext <;> simp [him]
  rw [pr,pi,Complex.ofReal_pow,he,hroot] at ht
  apply hn (P t) _ hs ht.symm
  exact norm_pos_iff.mpr fun h => (pow_pos hp E).ne' (pr ▸ (show (P t).re=0 by simp [h]))

end MixedLoewner.Analytic
