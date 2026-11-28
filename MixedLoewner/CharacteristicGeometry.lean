import MixedLoewner.Interpolation
import MixedLoewner.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Characteristics of a stable mixed symbol

Each upper-half-plane shift contributes a continuous angle decreasing from π
to zero. The successive half-integer multiples of π provide the real
characteristics and the negative angular derivative gives positive residues. -/

noncomputable section
open Complex Real Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

def cayley (β : ℂ) := I*(1+β)/(1-β)

theorem cayley_im_pos {β : ℂ} (h : ‖β‖ < 1) : 0 < (cayley β).im := by
  have hn : 1-β ≠ 0 := by intro hz; have hz' := sub_eq_zero.mp hz; simp [← hz'] at h
  have hnorm := Complex.normSq_eq_norm_sq β
  rw [Complex.normSq_apply] at hnorm
  rw [cayley, Complex.div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr hn)
  simp [Complex.mul_im, Complex.mul_re]
  nlinarith [norm_nonneg β]

def symbol {d : ℕ} (α : Fin d → ℂ) (t : ℝ) : ℂ := ∏ i, ((t:ℂ)+α i)

private def θ (a : ℂ) (t : ℝ) := π/2 - Real.arctan ((t+a.re)/a.im)
private def amp (a : ℂ) (t : ℝ) := a.im / Real.cos (Real.arctan ((t+a.re)/a.im))
private def phase {d : ℕ} (α : Fin d → ℂ) (t : ℝ) := ∑ i, θ (α i) t
private def mass {d : ℕ} (α : Fin d → ℂ) (t : ℝ) := ∏ i, amp (α i) t

attribute [local fun_prop] Real.differentiableAt_arctan

private theorem polar_factor (a : ℂ) (ha : 0 < a.im) (t : ℝ) :
    ((t:ℂ)+a) = (amp a t : ℂ)*Complex.exp ((θ a t:ℂ)*I) := by
  let u := (t+a.re)/a.im
  have hc : Real.cos (Real.arctan u) ≠ 0 := (Real.cos_arctan_pos _).ne'
  have ht : Real.sin (Real.arctan u) = u*Real.cos (Real.arctan u) :=
    (div_eq_iff hc).mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp only [amp,θ, Complex.add_re, ofReal_re, Complex.mul_re, ofReal_im, zero_mul, sub_zero,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re,I_im,I_re,
      mul_zero,zero_sub,neg_zero,add_zero, Real.cos_pi_div_two_sub]
    change t+a.re = a.im / Real.cos (Real.arctan u) * Real.sin (Real.arctan u)
    rw [ht]
    dsimp [u] at *
    field_simp
    ring
  · simp only [Complex.add_im, ofReal_im, zero_add, Complex.mul_im, ofReal_re, zero_mul,
      add_zero, Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,I_im, I_re,
      mul_one,zero_mul,add_zero,zero_add]
    simp only [amp, θ, Real.sin_pi_div_two_sub, div_mul_cancel₀ _ (Real.cos_arctan_pos _).ne']

private theorem symbol_polar {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    symbol α t = (mass α t : ℂ)*Complex.exp ((phase α t:ℂ)*I) := by
  simp only [symbol, mass, phase, ofReal_prod, ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => polar_factor _ (ha i) t

private theorem symbol_re_im {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    (symbol α t).re = mass α t * Real.cos (phase α t) ∧
    (symbol α t).im = mass α t * Real.sin (phase α t) := by
  rw [symbol_polar α ha, Complex.exp_mul_I]
  simp [Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

private theorem phase_limits {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) :
    Tendsto (phase α) atBot (𝓝 (d*π)) ∧ Tendsto (phase α) atTop (𝓝 0) := by
  have hbot i : Tendsto (θ (α i)) atBot (𝓝 π) := by
    have hh := Tendsto.atBot_div_const (ha i) (tendsto_atBot_add_const_right atBot (α i).re tendsto_id)
    have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hh
    simpa [θ, Function.comp_def, sub_neg_eq_add] using (tendsto_const_nhds (x := π/2)).sub h
  have htop i : Tendsto (θ (α i)) atTop (𝓝 0) := by
    have hh := Tendsto.atTop_div_const (ha i) (tendsto_atTop_add_const_right atTop (α i).re tendsto_id)
    have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hh
    simpa [θ, Function.comp_def] using (tendsto_const_nhds (x := π/2)).sub h
  exact ⟨by simpa [phase] using tendsto_finset_sum Finset.univ (fun i _ => hbot i),
    by simpa [phase] using tendsto_finset_sum Finset.univ (fun i _ => htop i)⟩

private theorem phase_slope {d : ℕ} (hd : 0 < d) (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    ∃ v : ℝ, HasDerivAt (phase α) v t ∧ v < 0 := by
  let slope (i : Fin d) := -(1 / (1 + ((t+(α i).re)/(α i).im)^2) * (1/(α i).im))
  have h (i : Fin d) : HasDerivAt (θ (α i)) (slope i) t :=
    (((hasDerivAt_id t).add_const (α i).re).div_const (α i).im).arctan.const_sub (π/2)
  refine ⟨_,HasDerivAt.sum (fun i _ => h i),Finset.sum_neg (fun i _ => ?_) ⟨⟨0,hd⟩,Finset.mem_univ _⟩⟩
  have hip := ha i
  exact neg_neg_of_pos (mul_pos (by positivity) (one_div_pos.mpr hip))

/-- Real nodes are determined by successive half-integer angle levels. Each
has a positive residue, hence the real part crosses it simply. -/
theorem stable_nodes_residues {d : ℕ} (hd : 0 < d) (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) :
    ∃ c : Fin d → ℝ, Function.Injective c ∧ ∀ i,
      (symbol α (c i)).re = 0 ∧
      0 < (symbol α (c i)).im / deriv (fun t => (symbol α t).re) (c i) := by
  obtain ⟨hbot,htop⟩ := phase_limits α ha
  have hcont : Continuous (phase α) := continuous_iff_continuousAt.mpr fun x =>
    (phase_slope hd α ha x).choose_spec.1.continuousAt
  let lev (i : Fin d) := (i.val : ℝ)*π + π/2
  have hl (i : Fin d) : 0 < lev i ∧ lev i < d*π := by
    have hr : (i.val : ℝ)+1 ≤ d := by exact_mod_cast i.isLt
    dsimp [lev]; constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr) Real.pi_pos.le,Real.pi_pos]
  have hex (i : Fin d) : ∃ x, phase α x = lev i := by
    obtain ⟨a,ha'⟩ := (htop.eventually_lt_const (hl i).1).exists
    obtain ⟨b,hb'⟩ := (hbot.eventually_const_lt (hl i).2).exists
    exact intermediate_value_univ a b hcont ⟨ha'.le,hb'.le⟩
  choose c hc using hex
  refine ⟨c, ?_, fun i => ?_⟩
  · intro i j hij
    have ha := (hc i).symm.trans ((congrArg (phase α) hij).trans (hc j))
    have hv := (add_left_inj (π/2)).mp ha
    have hv' := mul_right_cancel₀ Real.pi_pos.ne' hv
    apply Fin.ext
    exact_mod_cast hv'
  have hθ := hc i
  have hcos : Real.cos (phase α (c i)) = 0 := by simp [hθ,lev,Real.cos_add_pi_div_two]
  have hsin : Real.sin (phase α (c i)) ≠ 0 := by
    intro h; have := Real.sin_sq_add_cos_sq (phase α (c i)); simp [h,hcos] at this
  have hm : 0 < mass α (c i) := Finset.prod_pos (fun j _ => div_pos (ha j) (Real.cos_arctan_pos _))
  have hM : DifferentiableAt ℝ (mass α) (c i) := by
    unfold mass amp
    fun_prop (disch := first | exact (Real.cos_arctan_pos _).ne' | exact (ha _).ne')
  obtain ⟨v,hv,hvneg⟩ := phase_slope hd α ha (c i)
  have he : (fun t => (symbol α t).re) = fun t => mass α t * Real.cos (phase α t) :=
    funext fun t => (symbol_re_im α ha t).1
  have dval := (hM.hasDerivAt.mul hv.cos).deriv
  refine ⟨by rw [(symbol_re_im α ha _).1,hcos,mul_zero], ?_⟩
  rw [he,(symbol_re_im α ha _).2, dval, hcos]
  simp only [mul_zero,zero_add]
  have heq : mass α (c i) * Real.sin (phase α (c i)) /
      (mass α (c i) * (-Real.sin (phase α (c i)) * v)) = -1/v := by
    field_simp [hsin,hm.ne',hvneg.ne]
    ring
  rw [heq]
  exact div_pos_of_neg_of_neg (by norm_num) hvneg

end MixedLoewner.Characteristic
