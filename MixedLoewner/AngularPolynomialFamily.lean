import MixedLoewner.HomogeneousCoordinates
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Finite angular polynomial families

For a finite sum of real-coordinate homogeneous terms of degrees e through N,
substituting z=ρ w on the real circle |w|=1 gives a Laurent polynomial in w.
Multiplication by w^N and removal of the factor ρ^e yield an ordinary polynomial
whose limit is uniform on each fixed circle, including circles of radius below one.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators ComplexConjugate Topology
namespace MixedLoewner.Analytic

def finiteCoordinateForm (e N : ℕ) (cs : ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ t ∈ Finset.range (N-e+1), realCoordinateForm (e+t) (cs (e+t)) z

def angularPolynomial (e N : ℕ) (cs : ℕ → ℕ → ℂ) (ρ : ℝ) : Polynomial ℂ :=
  ∑ t ∈ Finset.range (N-e+1),
    C ((ρ:ℂ)^t) * (X^(N-(e+t)) * (coordinatePolynomial (e+t) (cs (e+t))).comp (X^2))

theorem realCoordinateForm_scale (j : ℕ) (c : ℕ → ℂ) (ρ : ℝ) (w : ℂ) :
    realCoordinateForm j c (ρ*w) = (ρ:ℂ)^j * realCoordinateForm j c w := by
  simp only [realCoordinateForm,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.ofReal_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  calc
    _ = ((ρ:ℂ)^i * (ρ:ℂ)^(j-i)) * (c i * (w.re:ℂ)^i * (w.im:ℂ)^(j-i)) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hij]

theorem realCoordinateForm_on_unit (j : ℕ) (c : ℕ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    w^j * realCoordinateForm j c w = (coordinatePolynomial j c).eval (w^2) := by
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
    norm_num
  have hne : conj w ≠ 0 := by intro h; simp [h] at h1
  have hratio : w/conj w = w^2 := (div_eq_iff hne).mpr (by rw [sq,mul_assoc,h1,mul_one])
  rw [realCoordinateForm_eq_projective,hratio,←mul_assoc,←mul_pow,h1,one_pow,one_mul]

/-- This identity uses no division and is valid for all real ρ, including zero. -/
theorem angularPolynomial_on_unit {e N : ℕ} (he : e ≤ N) (cs : ℕ → ℕ → ℂ)
    (ρ : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    (ρ:ℂ)^e * (angularPolynomial e N cs ρ).eval w =
      w^N * finiteCoordinateForm e N cs (ρ*w) := by
  simp only [angularPolynomial,finiteCoordinateForm,eval_finset_sum,eval_mul,eval_pow,eval_C,
    eval_X,eval_comp,realCoordinateForm_scale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t < N-e+1 := Finset.mem_range.mp ht
  have hN : N-(e+t)+(e+t) = N := by omega
  rw [←realCoordinateForm_on_unit _ _ hw]
  calc
    _ = (w^(N-(e+t)) * w^(e+t)) *
        (((ρ:ℂ)^e * (ρ:ℂ)^t) * realCoordinateForm (e+t) (cs (e+t)) w) := by ring
    _ = _ := by rw [← pow_add, hN, ←pow_add]

theorem angularPolynomial_zero (e N : ℕ) (cs : ℕ → ℕ → ℂ) :
    angularPolynomial e N cs 0 = X^(N-e) * (coordinatePolynomial e (cs e)).comp (X^2) := by
  simp [angularPolynomial, Finset.sum_range_succ', Nat.add_assoc]

theorem coordinatePolynomial_ne_zero {e : ℕ} {c : ℕ → ℂ}
    (h : ∃ z : ℂ, realCoordinateForm e c z ≠ 0) : coordinatePolynomial e c ≠ 0 := by
  obtain ⟨z,hz⟩ := h
  intro hq
  exact hz (by simp [realCoordinateForm_eq_projective,hq])

private theorem continuous_angular_eval (e N : ℕ) (cs : ℕ → ℕ → ℂ) :
    Continuous (fun x : ℝ × ℂ => (angularPolynomial e N cs x.1).eval x.2) := by
  simp only [angularPolynomial,eval_finset_sum,eval_mul,eval_pow,eval_C,eval_X,eval_comp]
  apply continuous_finset_sum
  intro t _
  fun_prop

/-- Uniform convergence on an entire complex circle, two-sided in the real parameter. -/
theorem angularPolynomial_uniform (e N : ℕ) (cs : ℕ → ℕ → ℂ) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ w : ℂ, ‖w‖ = s →
      ‖(angularPolynomial e N cs ρ).eval w -
        w^(N-e) * (coordinatePolynomial e (cs e)).eval (w^2)‖ < ε := by
  let K := Set.Icc (-1:ℝ) 1 ×ˢ Metric.sphere (0:ℂ) s
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_angular_eval e N cs).continuousOn) ε hε
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1),
    ball_mem_nhds (0:ℝ) hδ] with ρ hρ hδρ
  intro w hw
  have hws : w ∈ Metric.sphere (0:ℂ) s := by simpa using hw
  have hpair : (ρ,w) ∈ K := ⟨⟨hρ.1.le,hρ.2.le⟩,hws⟩
  have hzero : ((0:ℝ),w) ∈ K := ⟨⟨by norm_num,by norm_num⟩,hws⟩
  have hd : dist (ρ,w) ((0:ℝ),w) < δ := by simpa [Prod.dist_eq] using hδρ
  have h := hclose _ hpair _ hzero hd
  simpa [dist_eq_norm,angularPolynomial_zero,eval_mul,eval_pow,eval_comp] using h

end MixedLoewner.Analytic
