import MixedLoewner.RepeatedSheets
import MixedLoewner.Harmonic
import MixedLoewner.LaurentWinding

/-! Sharpness in every order for the pure admissible factor list. -/
noncomputable section
open Complex
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- On z^m conjugate(z)^d the pure operator differentiates only the
holomorphic power, even at the origin. -/
theorem pure_on_bidegree (n m d : ℕ) (h : n≤m) :
    mixed (List.replicate n 0) (fun z : ℂ=>z^m*(conj z)^d) =
      fun z => (m.descFactorial n:ℂ)*z^(m-n)*(conj z)^d := by
  induction n with
  | zero => simp [mixed]
  | succ n ih =>
    have hn : n≤m := by omega
    have he : m-n=(m-(n+1))+1 := by omega
    let k := m-(n+1)
    let c := (m.descFactorial n:ℂ)
    rw [List.replicate_succ,mixed,ih hn]
    funext z
    have hf : DifferentiableAt ℝ (fun w : ℂ=>c*w^(k+1)) z :=
      ((hasDerivAt_pow (k+1) z).const_mul c).hasFDerivAt.restrictScalars ℝ |>.differentiableAt
    have hg : DifferentiableAt ℝ (fun w : ℂ=>(conj w)^d) z :=
      ((conjCLE.toContinuousLinearMap.hasFDerivAt).differentiableAt).pow d
    have h1 : factor 0 (fun w : ℂ=>c*w^(k+1)) z=c*((k+1:ℂ)*z^k) := by
      simpa [Nat.cast_add,show k+1-1=k by omega] using
        factor_holo_add_conj ((hasDerivAt_pow (k+1) z).const_mul c) (hasDerivAt_const z (0:ℂ)) 0
    have h2 : factor 0 (fun w : ℂ=>(conj w)^d) z=0 := by
      simpa only [map_pow,zero_add,zero_mul,add_zero] using
        factor_holo_add_conj (hasDerivAt_const z (0:ℂ)) (hasDerivAt_pow d z) 0
    rw [he]
    change factor 0 (fun w : ℂ=>(c*w^(k+1))*(conj w)^d) z=_
    rw [factor_mul_at 0 hf hg,h1,h2,Nat.descFactorial_succ,Nat.cast_mul]
    rw [he,Nat.cast_add,Nat.cast_one]
    change _=((k:ℂ)+1)*c*z^k*(conj z)^d
    ring

/-- The real polynomial U(z)=|z|^(2d) gives the exact output d! conjugate(z)^d. -/
theorem mixed_radial_power_exact (d : ℕ) :
    mixed (List.replicate d 0) (asComplex (fun z=>normSq z^d)) =
      fun z => (d.factorial:ℂ)*(conj z)^d := by
  have pu : asComplex (fun z=>normSq z^d) = fun z : ℂ=>z^d*(conj z)^d := by
    funext z; simp only [asComplex,Complex.ofReal_pow,←Complex.mul_conj,mul_pow]
  rw [pu,pure_on_bidegree d d d le_rfl,Nat.descFactorial_self]
  simp

theorem radial_power_analytic (d : ℕ) : AnalyticAt ℝ (fun z=>normSq z^d) 0 := by
  change AnalyticAt ℝ (fun z:ℂ=>(z.re*z.re+z.im*z.im)^d) 0
  exact (((reCLM.analyticAt _).mul (reCLM.analyticAt _)).add ((imCLM.analyticAt _).mul (imCLM.analyticAt _))).pow d

theorem radial_power_attains_lower_bound (d : ℕ) (hd : 0<d) :
    let F := mixed (List.replicate d 0) (asComplex (fun z=>normSq z^d))
    IsolatedZero F ∧ HasLocalIndex F (-(d:ℤ)) := by
  rw [mixed_radial_power_exact]
  have coeff : (d.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  constructor
  · refine ⟨by simp [zero_pow hd.ne'],1,zero_lt_one,fun z hz _ => ?_⟩
    exact mul_ne_zero coeff (pow_ne_zero _ ((map_ne_zero _).mpr (norm_pos_iff.mp hz)))
  · refine ⟨1,zero_lt_one,fun r hr _=>?_⟩
    simpa only [map_pow] using
      circleWinding_const_mul coeff (circleWinding_conj (circleWinding_zpow hr d))

theorem radial_power_attains_upper_bound (d : ℕ) (hd : 0<d) :
    let G := positivePowers d (asComplex (fun z=>normSq z^d))
    IsolatedZero G ∧ HasLocalIndex G (d:ℤ) := by
  rw [pure_eq_conj]
  obtain ⟨hi,hk⟩ := radial_power_attains_lower_bound d hd
  constructor
  · apply isolated_conj
    simpa only [RingHomCompTriple.comp_apply,conj_conj] using hi
  · simpa only [neg_neg] using localIndex_conj hk

end MixedLoewner.Analytic
