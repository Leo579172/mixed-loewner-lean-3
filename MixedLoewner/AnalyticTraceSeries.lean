import MixedLoewner.TraceConvergence
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Real analytic realization of the ramified trace coefficient operators -/
open Filter FormalMultilinearSeries
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- An ordinary scalar Taylor expansion at the origin. -/
def Represents (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  HasFPowerSeriesAt f (ofScalars ℝ a) 0

theorem represents_iff {f : ℝ → ℝ} {a : ℕ → ℝ} :
    Represents f a ↔ ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun n => a n * t^n) (f t) := by
  simp [Represents, hasFPowerSeriesAt_iff, coeff_ofScalars, mul_comm]

theorem exists_represents {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ a, Represents f a := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p.coeff, represents_iff.mpr ?_⟩
  simpa [mul_comm] using hasFPowerSeriesAt_iff.mp hp

theorem Represents.geometric {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : Represents f a) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ n, |a n| ≤ A*R^n := by
  obtain ⟨r, hball⟩ := hf
  obtain ⟨q,hq,hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
  have hq0 : 0 < q := by exact_mod_cast hq
  obtain ⟨A,hA,hbound⟩ := (ofScalars ℝ a).norm_le_div_pow_of_pos_of_lt_radius hq0 (hqr.trans_le hball.r_le)
  refine ⟨A,(q : ℝ)⁻¹,hA,inv_pos.mpr (by exact_mod_cast hq0),fun n => ?_⟩
  simpa [div_eq_mul_inv, Real.norm_eq_abs] using hbound n

theorem Represents.derivative {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : Represents f a) :
    Represents (deriv f) (fun n => (n+1 : ℝ) * a (n+1)) := by
  obtain ⟨r,hp⟩ := hf
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have H := (ev.comp_hasFPowerSeriesOnBall hp.fderiv).hasFPowerSeriesAt
  apply represents_iff.mpr
  have hc (j : ℕ) :
      (ev.compFormalMultilinearSeries (ofScalars ℝ a).derivSeries).coeff j = (j+1 : ℝ)*a (j+1) := by
    change (ofScalars ℝ a).derivSeries.coeff j 1 = _
    simp [coeff_ofScalars, nsmul_eq_mul]
  have HH := hasFPowerSeriesAt_iff.mp H
  filter_upwards [HH] with t ht
  rw [zero_add] at ht
  simp only [hc, smul_eq_mul] at ht
  convert ht using 1
  funext j
  ring

theorem Represents.euler {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : Represents f a) :
    Represents (fun t => t * deriv f t) (fun n => n * a n) := by
  apply represents_iff.mpr
  filter_upwards [represents_iff.mp hf.derivative] with t ht
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert ht.mul_left t using 1
  funext n
  push_cast
  rw [pow_succ]
  ring

theorem Represents.cauchy {f g : ℝ → ℝ} {a b : ℕ → ℝ} (hf : Represents f a)
    (hg : Represents g b) :
    Represents (fun t => g t*f t) (fun n => ∑ j ∈ Finset.range (n+1), b (n-j)*a j) := by
  apply represents_iff.mpr
  filter_upwards [represents_iff.mp hf, represents_iff.mp hg] with t H G
  have hfn : Summable (fun n => ‖a n*t^n‖) := by simpa only [Real.norm_eq_abs] using H.summable.abs
  have hgn : Summable (fun n => ‖b n*t^n‖) := by simpa only [Real.norm_eq_abs] using G.summable.abs
  have hs := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [H.tsum_eq, G.tsum_eq, mul_comm (f t)] at hs
  convert hs using 1
  funext n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show t^n = t^j * t^(n-j) by rw [← pow_add, Nat.add_sub_of_le hjn]]
  ring

/-- The normalized analytic differential operator. After factoring out the
base power `x^(E-s)`, one application of `h(x) d/dx` changes the normalized
factor exactly as in this recurrence, with `x=t^e`. -/
def normalizedIterate (e : ℕ) (E : ℝ) (h f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | s+1 => fun t => h t*((E-s)*normalizedIterate e E h f s t +
      (e : ℝ)⁻¹*(t*deriv (normalizedIterate e E h f s) t))

/-- The explicit Cauchy-product coefficient recurrence used in trace inversion
gives the Taylor coefficients of actual analytic normalized derivatives. -/
theorem represents_iterated (e : ℕ) (E : ℝ) {h f : ℝ → ℝ} {b a : ℕ → ℝ}
    (hh : Represents h b) (hf : Represents f a) (s : ℕ) :
    Represents (normalizedIterate e E h f s) (iterated e E b a s) := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    let U := normalizedIterate e E h f s
    let u := iterated e E b a s
    have inner : Represents (fun t => (E-s)*U t + (e : ℝ)⁻¹*(t*deriv U t))
        (fun j => (E+(j:ℝ)/e-s)*u j) := by
      apply represents_iff.mpr
      filter_upwards [represents_iff.mp ih, represents_iff.mp ih.euler] with t ht hd
      have actual := (ht.mul_left (E-s)).add (hd.mul_left ((e : ℝ)⁻¹))
      convert actual using 1
      funext j
      dsimp [u]
      rw [div_eq_mul_inv]
      ring
    simpa only [normalizedIterate, iterated, U, u, mul_assoc] using inner.cauchy hh

end
end MixedLoewner.RamifiedTrace
