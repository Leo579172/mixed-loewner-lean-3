import MixedLoewner.SheetPowerLower

/-! A prepared Cartesian polynomial packet controls one cone of real points
near an isolated zero. The ramification is kept explicit. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.Analytic

theorem vertical_germ_nonzero {f : ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hi : IsolatedZero f)
    (hres : ∀ᶠ z : ℂ in 𝓝 0, F ((z.re:ℂ),(z.im:ℂ)) = f z) :
    ¬ ∀ᶠ y : ℂ in 𝓝 0, F (0,y) = 0 := by
  intro h
  have co : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto
  have ca : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝 0) (𝓝 0) := by
    simpa using (co.mul (tendsto_const_nhds (x:=I)))
  obtain ⟨r,hr,hn⟩ := hi.2
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, F (0,(t:ℂ)) = 0 ∧
      F ((((t:ℂ)*I).re:ℂ),(((t:ℂ)*I).im:ℂ)) = f ((t:ℂ)*I) ∧ 0 < t ∧ t < r :=
    (co.eventually h).filter_mono nhdsWithin_le_nhds |>.and
      ((ca.eventually hres).filter_mono nhdsWithin_le_nhds |>.and
        ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)))
  obtain ⟨t,hh,he,hp,ht⟩ := ev.exists
  apply hn ((t:ℂ)*I) (by simpa [norm_mul,abs_of_pos hp]) (by simpa [norm_mul,abs_of_pos hp])
  simpa [hh] using he.symm

theorem ramified_cone_of_preparation {f : ℂ → ℂ} {F : ℂ × ℂ → ℂ} (hi : IsolatedZero f)
    (hres : ∀ᶠ z : ℂ in 𝓝 0, F ((z.re:ℂ),(z.im:ℂ)) = f z)
    (E : ℕ) (hE : 0<E) (hs : List (ℂ → ℂ)) (ha : ∀ a ∈ hs, AnalyticAt ℂ a 0)
    (ha0 : ∀ a ∈ hs, a 0 = 0) (hz : ∀ a ∈ hs, ∀ᶠ t : ℂ in 𝓝 0, F (t^E,a t)=0)
    {C r : ℝ} (hC : 0<C) (hr : 0<r)
    (hb : ∀ᶠ t : ℂ in 𝓝 0, ∀ y : ℂ, ‖y‖ ≤ r →
      C * ‖(hs.map (fun a => y-a t)).prod‖ ≤ ‖F (t^E,y)‖) :
    ∃ (n : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y| ≤ t^E →
      c*t^n ≤ ‖f (((t^E:ℝ):ℂ)+(y:ℂ)*I)‖ := by
  obtain ⟨n,b,hb',hprod⟩ := sheetProductPowerLower hs ha
    (fun a h => sheet_nonreal_of_isolation hi hres hE (ha a h) (ha0 a h) (hz a h))
  obtain ⟨δ,hδ,hbδ⟩ := Metric.eventually_nhds_iff.mp hres
  have c : ContinuousAt (fun t : ℝ => t^E) 0 := continuousAt_id.pow _
  have sm : ∀ᶠ t : ℝ in 𝓝 0, t^E < min r (δ/2) :=
    c.eventually_lt_const (by simp [zero_pow hE.ne',hr,hδ])
  have co : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto
  refine ⟨n,C*b,mul_pos hC hb',?_⟩
  filter_upwards [hprod,(co.eventually hb).filter_mono nhdsWithin_le_nhds,
    sm.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)]
    with t ht hunit hsmall hpos
  intro y hy
  let z : ℂ := ((t^E:ℝ):ℂ)+(y:ℂ)*I
  have re : z.re = t^E := by simp [z,←Complex.ofReal_pow]
  have im : z.im = y := by simp [z,←Complex.ofReal_pow]
  have htpos : 0 ≤ t^E := pow_nonneg hpos.le _
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [re,im,abs_of_nonneg htpos] at hnorm
  have heq := hbδ (y:=z) (by simpa only [dist_zero_right] using
    (show ‖z‖ < δ by linarith [(lt_min_iff.mp hsmall).2]))
  rw [re,im,Complex.ofReal_pow] at heq
  change _ ≤ ‖f z‖
  rw [←heq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ht y) hC.le).trans (hunit (y:ℂ)
    (by simpa using hy.trans (lt_min_iff.mp hsmall).1.le))

end MixedLoewner.Analytic
