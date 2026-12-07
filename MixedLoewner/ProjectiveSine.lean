import MixedLoewner.SimpleZeroDivision
import MixedLoewner.WronskianGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The explicit antiperiodic divisor in the relative Rolle induction. -/

noncomputable section
open Set
open scoped ContDiff

namespace MixedLoewner.Analytic

def projectiveSine (T a t : ℝ) : ℝ := Real.sin ((t-a)/T*Real.pi)

theorem projectiveSine_analytic (T a t : ℝ) : AnalyticAt ℝ (projectiveSine T a) t := by
  change AnalyticAt ℝ (fun x => Real.sin ((x-a)*T⁻¹*Real.pi)) t
  exact Real.contDiff_sin.contDiffAt.analyticAt.comp
    (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul analyticAt_const)

theorem projectiveSine_antiperiodic {T : ℝ} (hT : T ≠ 0) (a : ℝ) :
    Function.Antiperiodic (projectiveSine T a) T := by
  intro t
  have he : (t+T-a)/T*Real.pi = (t-a)/T*Real.pi+Real.pi := by field_simp; ring
  simp only [projectiveSine, he, Real.sin_add_pi]

@[simp] theorem projectiveSine_center (T a : ℝ) : projectiveSine T a a = 0 := by
  simp [projectiveSine]

theorem projectiveSine_zero_iff {T : ℝ} (hT : T ≠ 0) (a t : ℝ) :
    projectiveSine T a t = 0 ↔ ∃ n : ℤ, t = a + n*T := by
  rw [projectiveSine, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have he : (n : ℝ) = (t-a)/T := mul_right_cancel₀ Real.pi_ne_zero hn
    have ht := (eq_div_iff hT).mp he
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

theorem projectiveSine_deriv (T a t : ℝ) :
    deriv (projectiveSine T a) t = Real.cos ((t-a)/T*Real.pi) * (Real.pi/T) := by
  have hd := (Real.hasDerivAt_sin ((t-a)/T*Real.pi)).comp t
    ((((hasDerivAt_id t).sub_const a).div_const T).mul_const Real.pi)
  convert hd.deriv using 1 <;> simp [projectiveSine, Function.comp_def, div_eq_mul_inv, mul_comm]

theorem projectiveSine_simple {T : ℝ} (hT : T ≠ 0) (a t : ℝ)
    (hz : projectiveSine T a t = 0) : deriv (projectiveSine T a) t ≠ 0 := by
  rw [projectiveSine_deriv]
  apply mul_ne_zero _ (div_ne_zero Real.pi_ne_zero hT)
  have hc := Real.sin_eq_zero_iff_cos_eq.mp hz
  rcases hc with hc | hc <;> rw [hc] <;> norm_num

theorem projectiveSine_ne_zero_between {T : ℝ} (hT : 0 < T) (a t : ℝ)
    (ht : t ∈ Ioo a (a+T)) : projectiveSine T a t ≠ 0 := by
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (div_pos (sub_pos.mpr ht.1) hT) Real.pi_pos
  · have hratio : (t-a)/T < 1 := (div_lt_one hT).mpr (by linarith [ht.2])
    simpa using mul_lt_mul_of_pos_right hratio Real.pi_pos

theorem projectiveSine_zero_each_period {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ∃ p ∈ Ico b (b+T), projectiveSine T a p = 0 := by
  let n : ℤ := ⌈(b-a)/T⌉
  refine ⟨a+n*T, ?_, (projectiveSine_zero_iff hT.ne' a _).mpr ⟨n,rfl⟩⟩
  have hlo := (div_le_iff₀ hT).mp (Int.le_ceil ((b-a)/T))
  have hhi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((b-a)/T)) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hhi
  constructor <;> dsimp [n] <;> linarith

theorem signed_periodic_zero_on_sine (f : ℝ → ℝ) {T σ : ℝ} (hT : T ≠ 0)
    (hσ : σ^2 = 1) (hf : ∀ t, f (t+T) = σ*f t) {a : ℝ} (ha : f a = 0) :
    ∀ t, projectiveSine T a t = 0 → f t = 0 := by
  have hp : Function.Periodic (fun t => f t ^ 2) T := by
    intro t
    dsimp only
    rw [hf, mul_pow, hσ, one_mul]
  intro t ht
  obtain ⟨n, rfl⟩ := (projectiveSine_zero_iff hT a t).mp ht
  have hz := hp.int_mul n a
  rw [ha, zero_pow (by decide : 2 ≠ 0)] at hz
  exact (sq_eq_zero_iff.mp hz)

theorem signed_shift_deriv (f : ℝ → ℝ) (T σ : ℝ)
    (hf : ∀ t, f (t+T) = σ*f t) (t : ℝ) :
    deriv f (t+T) = σ*deriv f t := by
  have he : (fun x => f (x+T)) = fun x => σ*f x := funext hf
  have hd := congrArg (fun g : ℝ → ℝ => deriv g t) he
  dsimp only at hd
  rw [deriv_comp_add_const, deriv_const_mul_field] at hd
  exact hd

/-- Division by the sine changes the common sign of monodromy. -/
theorem simpleZeroQuotient_monodromy (f ρ : ℝ → ℝ) (T σ : ℝ)
    (hf : ∀ t, f (t+T) = σ*f t) (hρ : Function.Antiperiodic ρ T) (t : ℝ) :
    simpleZeroQuotient f ρ (t+T) = -σ * simpleZeroQuotient f ρ t := by
  have hdr := signed_shift_deriv ρ T (-1) (fun t => by simpa using hρ t) t
  have hdf := signed_shift_deriv f T σ hf t
  simp only [simpleZeroQuotient, hρ t, neg_eq_zero, hdf, hdr, hf t]
  split_ifs <;> ring

end MixedLoewner.Analytic
