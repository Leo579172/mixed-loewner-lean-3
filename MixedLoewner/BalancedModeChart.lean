import MixedLoewner.RankModeChart
import MixedLoewner.KernelFitChart

/-! # Angular charts and pure-rank monomials of genuine complementary kernels -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Each ordinary derivative of a normalized Puiseux wave has a jointly
analytic normalized amplitude on the ordinary-width chart near its center.
This is the chart of width x, before passing to a strictly narrower child. -/
theorem balanced_wave_derivative {B V φ : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hV : AnalyticAt ℝ V 0)
    (e : ℕ) (he : 0 < e) (k j : ℕ) (hj : e*j ≤ k) (c : ℝ)
    (shape : ∀ x : ℝ, φ x = (x^(e:ℝ)⁻¹)^k * V (x^(e:ℝ)⁻¹)) :
    ∃ A : ℝ × ℝ → ℝ, AnalyticAt ℝ A (0,0) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 →
        let x := coord c (polyChart (centerHeight B e) e e p)
        AnalyticAt ℝ φ x ∧ iteratedDeriv j φ x = p.1^(k-e*j) * A p := by
  let unit (p : ℝ × ℝ) := 1+c*(p.1*B p.1 + p.2)
  let root := fun p => unit p ^ (e:ℝ)⁻¹
  let σ := fun p : ℝ × ℝ => p.1 * root p
  have h0 : unit (0,0) = 1 := by simp [unit]
  have hunit : AnalyticAt ℝ unit (0,0) :=
    analyticAt_const.add (analyticAt_const.mul ((analyticAt_fst.mul (hB.comp_of_eq analyticAt_fst rfl)).add analyticAt_snd))
  have up : 0 < unit (0,0) := by rw [h0]; norm_num
  have near := hunit.continuousAt.eventually (lt_mem_nhds up)
  have hroot : AnalyticAt ℝ root (0,0) :=
    (analyticAt_rexp.comp (((analyticAt_log up).comp hunit).mul (analyticAt_const (v := (e:ℝ)⁻¹)))).congr
      (near.mono fun p hp => (Real.rpow_def_of_pos hp _).symm)
  have hσ : AnalyticAt ℝ σ (0,0) := analyticAt_fst.mul hroot
  have hs0 : σ (0,0) = 0 := by simp [σ]
  obtain ⟨U,hU,_,derivs⟩ := wave_at_new_center (B := fun _ => 0) analyticAt_const hV e he k 0 shape
  let D := normalizedIterate e ((k:ℝ)/e) (centerMultiplier e 0 (fun _ => 0)) U j
  have hD : AnalyticAt ℝ D 0 := normalizedIterate_analytic (centerMultiplier_analytic analyticAt_const _ _).1 hU _ _ _
  have hd : ∀ᶠ u in 𝓝 (0:ℝ), 0<u → iteratedDeriv j φ (u^e) = u^(k-e*j)*D u :=
    eventually_nhdsWithin_iff.mp (by simpa only [Filter.EventuallyEq,characteristicAbscissa,zero_mul,add_zero,Function.comp_apply,D] using derivs j hj)
  have ha' := (characteristicAbscissa_tendsto (B := fun _ => 0) analyticAt_const e he 0).eventually
    (ordinary_profile_analytic hV e he k shape)
  have ha : ∀ᶠ u in 𝓝 (0:ℝ), 0<u → AnalyticAt ℝ φ (u^e) :=
    eventually_nhdsWithin_iff.mp (by simpa [characteristicAbscissa] using ha')
  refine ⟨fun p => root p^(k-e*j)*D (σ p), (hroot.pow _).mul (hD.comp_of_eq hσ hs0),?_⟩
  have htend := hs0 ▸ hσ.continuousAt.tendsto
  filter_upwards [near,htend.eventually hd,htend.eventually ha] with p hp hder hana ht
  have hpos : 0 < σ p := mul_pos ht (Real.rpow_pos_of_pos hp _)
  have hab : coord c (polyChart (centerHeight B e) e e p) = (σ p)^e := by
    rw [show (σ p)^e = p.1^e*(unit p) by
      change (p.1*(unit p ^ (e:ℝ)⁻¹))^e = _
      rw [mul_pow,Real.rpow_inv_natCast_pow hp.le he.ne']]
    simp only [coord_apply,polyChart,centerHeight,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add,unit,pow_succ]
    ring
  rw [hab]
  refine ⟨hana hpos,?_⟩
  rw [hder hpos]
  simp only [σ,mul_pow,mul_assoc]

/-- The actual complementary field of a normalized physical kernel has a
balanced angular chart after exactly the d ordinary-derivative losses. -/
theorem balanced_companion {d e k : ℕ} (he : 0 < e) (hk : e*d ≤ k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) :
    ∃ W : ℝ × ℝ → ℝ, AnalyticAt ℝ W (0,0) ∧
      Carries (centerHeight B e) e e (k-e*d) 0 (characteristicY v w (kernel v φ)) W ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 →
        AnalyticAt ℝ (characteristicY v w (kernel v φ)) (polyChart (centerHeight B e) e e p) := by
  choose A hA eq' using fun i => balanced_wave_derivative hB (hV i) e he k d hk (v i) (shape i)
  let W := fun p => ∑ i, w i*A i p
  refine ⟨W,Finset.analyticAt_sum _ (fun i _ => analyticAt_const.mul (hA i)),?_,?_⟩
  · filter_upwards [eventually_all.mpr eq'] with p ht hp
    rw [characteristicY_kernel v w hv _ _ (fun i => (ht i hp).1),show W p = _ from rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(ht i hp).2]
    ring
  · filter_upwards [eventually_all.mpr eq'] with p ht hp
    let z := polyChart (centerHeight B e) e e p
    have near := eventually_all.mpr fun i => (coord (v i)).continuous.continuousAt.tendsto.eventually
      ((ht i hp).1.eventually_analyticAt)
    have eq' : characteristicY v w (kernel v φ) =ᶠ[𝓝 z] (fun y => ∑ i, w i*iteratedDeriv d (φ i) (coord (v i) y)) :=
      near.mono (fun y hy => characteristicY_kernel v w hv _ y hy)
    apply AnalyticAt.congr _ eq'.symm
    apply Finset.analyticAt_sum
    intro i _
    have h : AnalyticAt ℝ (iteratedDeriv d (φ i)) (coord (v i) z) := by
      rw [iteratedDeriv_eq_iterate]; exact (ht i hp).1.iterated_deriv _
    exact analyticAt_const.mul (h.comp ((coord (v i)).analyticAt _))

end
end MixedLoewner.RamifiedTrace
