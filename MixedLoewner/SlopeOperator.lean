import MixedLoewner.NormalizedMixedOperator
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Factorial.Basic

/-! # Homogeneous mixed differentiation on a slope chart

For the slope symbol A(t)=b(−t,1) the operator on degree-M homogeneous
inputs has explicit Hasse-derivative coefficients with alternating signs
and rising factorials starting at n=M−d+1. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.SlopeOperator

def weight (n j : ℕ) : ℂ := (-1:ℂ)^j * (n.ascFactorial j : ℕ)

/-- The Hasse derivative is the ordinary jth derivative divided by j!. -/
def LA (d n : ℕ) (A F : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C (weight n j) * hasseDeriv j A * (derivative^[d-j]) F

@[simp] theorem weight_zero (n : ℕ) : weight n 0=1 := by simp [weight]

theorem weight_succ (n j : ℕ) : weight n (j+1) = -(n:ℂ)*weight (n+1) j := by
  have hh : n.ascFactorial (j+1)=n*(n+1).ascFactorial j :=
    Nat.ascFactorial_succ.trans (Nat.succ_ascFactorial n j).symm
  simp only [weight,hh,pow_succ,Nat.cast_mul]
  ring

theorem weight_derivative (n j : ℕ) :
    weight (n+1) (j+1) + (j+1:ℂ)*weight (n+1) j = weight n (j+1) := by
  rw [weight_succ n j]
  simp only [weight,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem derivative_hasse (j : ℕ) (A : ℂ[X]) :
    derivative (hasseDeriv j A)= C (j+1:ℂ)*hasseDeriv (j+1) A := by
  have H := congrArg (fun h : ℂ[X] →ₗ[ℂ] ℂ[X] => h A) (hasseDeriv_comp (R:=ℂ) 1 j)
  simpa [Nat.add_comm 1 j,nsmul_eq_mul,add_mul] using H

private theorem sum_shift {A B D : ℕ → ℂ[X]} (d : ℕ) (ha : A (d+1)=0) (hzero : D 0=A 0)
    (he : ∀ j ≤ d, D (j+1)=A (j+1)+B j) :
    (∑ j ∈ Finset.range (d+1), (A j+B j))=∑ j ∈ Finset.range (d+1+1), D j := by
  have hsum : (∑ j ∈ Finset.range (d+1), A (j+1)) + A 0 = ∑ j ∈ Finset.range (d+1),A j := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ,ha,add_zero]
  rw [Finset.sum_range_succ' D,hzero,Finset.sum_congr rfl (fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),
    Finset.sum_add_distrib,Finset.sum_add_distrib]
  linear_combination -hsum

/-- Ordinary differentiation changes the rising-factorial parameter by one. -/
theorem derivative_LA (d n : ℕ) (A F : ℂ[X]) (hA : A.natDegree ≤ d) :
    derivative (LA d (n+1) A F)=LA (d+1) n A F := by
  let u (j : ℕ) := C (weight (n+1) j)*hasseDeriv j A*(derivative^[d+1-j]) F
  let v (j : ℕ) := C (weight (n+1) j)*C (j+1:ℂ)*hasseDeriv (j+1) A*(derivative^[d-j]) F
  let T (j : ℕ) := C (weight n j)*hasseDeriv j A*(derivative^[d+1-j]) F
  have hz : hasseDeriv (d+1) A=0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)
  have hshift := sum_shift (A:=u) (B:=v) (D:=T) d (by simp [u,hz]) (by simp [u,T]) (by
    intro j hj
    simp only [T,u,v,Nat.add_sub_add_right]
    rw [←weight_derivative n j,map_add,map_mul]
    ring)
  unfold LA
  rw [map_sum,←hshift]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : d+1-j=(d-j)+1 := by have := Finset.mem_range.mp hj; omega
  simp only [u,v,he,Function.iterate_succ_apply',mul_assoc,derivative_mul,derivative_C,zero_mul,zero_add,
    derivative_hasse]
  ring

def affine (a b : ℂ) : ℂ[X] := C b-C a*X

private theorem hasse_affine (a b : ℂ) (j : ℕ) (A : ℂ[X]) :
    hasseDeriv (j+1) (affine a b*A)=affine a b*hasseDeriv (j+1) A - C a*hasseDeriv j A := by
  apply Polynomial.funext
  intro t
  simp only [eval_sub,eval_mul,eval_C,←taylor_coeff]
  rw [taylor_mul]
  have h : taylor t (affine a b)=C ((affine a b).eval t)-C a*X := by
    simp [affine,taylor_mul]; ring
  rw [h,sub_mul,coeff_sub,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_mul]

/-- Multiplying the symbol by b−aX gives the homogeneous product rule. -/
theorem LA_affine (d n : ℕ) (a b : ℂ) (A F : ℂ[X]) :
    LA (d+1) n (affine a b*A) F =
      affine a b*LA (d+1) n A F + C (a*n)*LA d (n+1) A F := by
  unfold LA
  rw [Finset.mul_sum,Finset.mul_sum]
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun j => affine a b*_)]
  simp only [Nat.sub_zero,weight_zero,C_1,one_mul,hasseDeriv_zero,LinearMap.id_apply]
  rw [show affine a b*A*(derivative^[d+1]) F = affine a b*(A*(derivative^[d+1]) F) by ring]
  have hh : ∀ j : ℕ,
      C (weight n (j+1)) * (hasseDeriv (j+1)) (affine a b * A) * (derivative^[d+1-(j+1)]) F =
      affine a b * (C (weight n (j+1)) * (hasseDeriv (j+1)) A * (derivative^[d+1-(j+1)]) F) +
        C (a*n) * (C (weight (n+1) j) * hasseDeriv j A * (derivative^[d-j]) F) := by
    intro j; rw [hasse_affine,weight_succ]; simp only [map_mul,map_neg,Nat.add_sub_add_right]; ring
  simp_rw [hh,Finset.sum_add_distrib]
  ring


/-- Complexifications of the two real Cartesian coordinates. -/
def xcoord : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM
def ycoord : ℂ →L[ℝ] ℂ := ofRealCLM.comp imCLM

def homogeneous (M : ℕ) (F : ℂ[X]) (z : ℂ) := xcoord z^M * F.eval (ycoord z/xcoord z)

def ax (β : ℂ) := (1+β)/2
def ay (β : ℂ) := (β-1)*I/2

def slopeSymbol : List ℂ → ℂ[X]
  | [] => 1
  | b::bs => affine (ax b) (ay b)*slopeSymbol bs

theorem slopeSymbol_degree (bs : List ℂ) : (slopeSymbol bs).natDegree ≤ bs.length := by
  induction bs with
  | nil => simp [slopeSymbol]
  | cons b bs ih =>
    have h : (affine (ax b) (ay b)).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · exact (natDegree_mul_le).trans (by simp)
    exact natDegree_mul_le.trans (by simp only [List.length_cons]; omega)

private theorem homogeneous_direction (m : ℕ) (F : ℂ[X]) {z : ℂ} (hz : xcoord z≠0) (v : ℂ) :
    fderiv ℝ (homogeneous (m+1) F) z v =
      xcoord z^m * (((m:ℂ)+1)*xcoord v*F.eval (ycoord z/xcoord z) +
      (ycoord v-(ycoord z/xcoord z)*xcoord v)*F.derivative.eval (ycoord z/xcoord z)) := by
  let x := xcoord z
  let y := ycoord z
  have hx := ((hasDerivAt_pow (m+1) x).hasFDerivAt.restrictScalars ℝ).comp z xcoord.hasFDerivAt
  have hi := ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).comp z xcoord.hasFDerivAt
  have hq := ycoord.hasFDerivAt.mul hi
  have hf := ((F.hasDerivAt (y*x⁻¹)).hasFDerivAt.restrictScalars ℝ).comp z hq
  have h := (hx.mul hf).fderiv
  change fderiv ℝ (fun w => xcoord w^(m+1) * F.eval (ycoord w/xcoord w)) z v=_
  simp only [div_eq_mul_inv]
  have hw := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h
  change fderiv ℝ (fun w => xcoord w^(m+1) * F.eval (ycoord w*(xcoord w)⁻¹)) z v=_ at hw
  rw [hw]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',smul_eq_mul,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,Function.comp_apply,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,y]
  field_simp [hz]
  ring

theorem factor_homogeneous (β : ℂ) (m : ℕ) (F : ℂ[X]) {z : ℂ} (hz : xcoord z≠0) :
    Analytic.factor β (homogeneous (m+1) F) z =
      homogeneous m (affine (ax β) (ay β)*F.derivative+C (ax β*(m+1))*F) z := by
  simp only [Analytic.factor,Analytic.dz,Analytic.dbar,homogeneous_direction m F hz,homogeneous,
    eval_add,eval_mul,eval_C,affine,eval_sub,eval_X]
  simp [xcoord,ycoord,ax,ay]
  ring

/-- The actual iterated Wirtinger operator in slope coordinates. The slope
input is allowed to be any polynomial; the identity is local where x≠0. -/
theorem mixed_homogeneous_LA (bs : List ℂ) (m : ℕ) (F : ℂ[X]) (z : ℂ) (hz : xcoord z≠0) :
    Analytic.mixed bs (homogeneous (m+bs.length) F) z =
      homogeneous m (LA bs.length (m+1) (slopeSymbol bs) F) z := by
  induction bs generalizing m z with
  | nil => simp [Analytic.mixed,slopeSymbol,LA]
  | cons β bs ih =>
    have hdeg : m+(β::bs).length=(m+1)+bs.length := by simp; omega
    let G := LA bs.length ((m+1)+1) (slopeSymbol bs) F
    have hh : Analytic.mixed bs (homogeneous ((m+1)+bs.length) F) =ᶠ[𝓝 z] homogeneous (m+1) G :=
      (xcoord.continuous.continuousAt.tendsto.eventually_ne hz).mono (fun w hw => ih (m+1) w hw)
    rw [hdeg,Analytic.mixed]
    have hfac : Analytic.factor β (Analytic.mixed bs (homogeneous ((m+1)+bs.length) F)) z =
        Analytic.factor β (homogeneous (m+1) G) z := by
      simp only [Analytic.factor,Analytic.dz,Analytic.dbar,hh.fderiv_eq]
    rw [hfac,factor_homogeneous β m G hz,List.length_cons,slopeSymbol,LA_affine]
    rw [←derivative_LA _ _ _ _ (slopeSymbol_degree bs)]
    simp [G]

end MixedLoewner.SlopeOperator
