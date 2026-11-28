import MixedLoewner.HarmonicIndex
import Mathlib.Algebra.Polynomial.Roots

/-! # Simultaneous transversality by one harmonic homogeneous perturbation

The input perturbation has coefficient t+i t², so no real affine line
contains the coefficient path. For small nonzero t it avoids every forbidden
phase at a prescribed finite family of rays. -/
noncomputable section
open Complex Polynomial Set Filter
open scoped Topology ComplexConjugate
namespace MixedLoewner.Analytic

def perturbParameter (t : ℝ) : ℂ := (t:ℂ)+(t:ℂ)^2*I

private theorem eventually_nonzero_quadratic (a b c : ℝ) (nz : b≠0 ∨ c≠0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, a+b*t+c*t^2≠0 := by
  let P : ℝ[X] := C a + C b * X + C c * X^2
  have hP : P≠0 := by
    intro h
    rcases nz with nb|nc
    · apply nb
      have H := congrArg (fun Q : ℝ[X] => Q.coeff 1) h
      simpa [P,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow] using H
    · apply nc
      have H := congrArg (fun Q : ℝ[X] => Q.coeff 2) h
      simpa [P,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow] using H
  have closed := ((finite_setOf_isRoot hP).diff (t:={0})).isClosed
  have out : (0:ℝ)∈({x : ℝ | P.IsRoot x}\{0})ᶜ := by simp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds out),
    self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with t hit ht
  intro zero
  have ev : P.eval t=0 := by simpa [P] using zero
  exact hit ⟨ev,ht⟩

theorem perturbParameter_avoids_phase (a b c : ℂ) (diff : ‖b‖≠‖c‖) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, (a+b*perturbParameter t+c*conj (perturbParameter t)).im≠0 := by
  have nz : b.im+c.im≠0 ∨ b.re-c.re≠0 := by
    by_contra! zero
    have eq : b=conj c := by
      apply Complex.ext
      · simp; linarith [zero.2]
      · simp; linarith [zero.1]
    exact diff (eq ▸ norm_conj c)
  filter_upwards [eventually_nonzero_quadratic a.im (b.im+c.im) (b.re-c.re) nz] with t ht
  have val : (a+b*perturbParameter t+c*conj (perturbParameter t)).im =
      a.im+(b.im+c.im)*t+(b.re-c.re)*t^2 := by
    simp [perturbParameter,←Complex.ofReal_pow,Complex.mul_im,Complex.mul_re]
    ring
  rwa [val]

/-- Mixed output of an arbitrary real homogeneous harmonic mode. -/
theorem mixed_re_scaled_pow (bs : List ℂ) (k : ℕ) (a z : ℂ) :
    mixed bs (asComplex fun w => (a*w^(k+bs.length)).re) z =
      (derivMult k bs.length/2:ℂ) * (a*z^k+bs.prod*conj a*(conj z)^k) := by
  have h : asComplex (fun w => (a*w^(k+bs.length)).re) =
      harmonicModes (k+bs.length) (a/2) (conj a/2) := by
    funext w
    simp only [asComplex,harmonicModes,Complex.re_eq_add_conj,map_mul,map_pow]
    ring
  rw [h,mixed_harmonicModes]
  simp only [harmonicModes]
  ring

/-- Each original output coefficient raw i and nonzero leading phase c i
are arbitrary. One real homogeneous potential achieves transversality at
all the rays simultaneously and for every sufficiently small nonzero t. -/
theorem eventually_harmonic_perturbation_transverse {ι : Type*} (S : Finset ι) (u raw c : ι→ℂ)
    (unit : ∀ i∈S, ‖u i‖=1) (phase : ∀ i∈S, c i≠0)
    (bs : List ℂ) (hne : bs≠[]) (hb : ∀ β∈bs, ‖β‖<1) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i∈S,
      ((raw i+mixed bs (asComplex fun z => (perturbParameter t*z^(k+bs.length)).re) (u i))/c i).im≠0 := by
  apply (Filter.eventually_all_finset S).mpr
  intro i hi
  let K : ℂ := (derivMult k bs.length:ℂ)/2
  have Kn : K≠0 := div_ne_zero (by exact_mod_cast (derivMult_pos k bs.length).ne') (by norm_num)
  let L := K*(u i)^k/c i
  let M := K*bs.prod*(conj (u i))^k/c i
  have same : ‖L‖=‖K‖/‖c i‖ := by simp [L,norm_div,norm_mul,norm_pow,unit i hi]
  have scale : ‖M‖=‖bs.prod‖*(‖K‖/‖c i‖) := by simp [M,norm_div,norm_mul,norm_pow,unit i hi]; ring
  have kp : 0<‖K‖/‖c i‖ := div_pos (norm_pos_iff.mpr Kn) (norm_pos_iff.mpr (phase i hi))
  have diff : ‖L‖≠‖M‖ := by rw [same,scale]; exact ne_of_gt ((mul_lt_mul_of_pos_right (prod_norm_lt_one bs hne hb) kp).trans_eq (one_mul _))
  filter_upwards [perturbParameter_avoids_phase (raw i/c i) L M diff] with t good
  rw [mixed_re_scaled_pow]
  have eq : (raw i+K*(perturbParameter t*(u i)^k+bs.prod*conj (perturbParameter t)*(conj (u i))^k))/c i =
        raw i/c i+L*perturbParameter t+M*conj (perturbParameter t) := by dsimp [L,M]; ring
  exact eq ▸ good

end MixedLoewner.Analytic
