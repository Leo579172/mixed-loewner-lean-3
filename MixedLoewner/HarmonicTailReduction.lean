import MixedLoewner.FiniteDiskProblem
import MixedLoewner.HarmonicIndex

/-! # Prescribing a harmonic top term in the polynomial reduction
One finite polynomial can represent the index of an arbitrary isolated
analytic mixed zero. Every sufficiently high harmonic monomial may then be
added to that polynomial without changing its index. The two complexified
leading equations of the resulting output have no common projective zero. -/
noncomputable section
open Complex Filter Asymptotics
open scoped Topology ComplexConjugate
namespace MixedLoewner.Analytic
open CartesianPolynomial

def harmonicTailInput (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  polynomialInput terms z + (z^(n+bs.length)).re

theorem harmonicTailInput_analytic (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℝ (harmonicTailInput terms bs n) z :=
  (polynomialInput_analyticAt terms z).add (reCLM.analyticAt _ |>.comp (analyticAt_id.pow _))

private theorem mixed_add_analytic {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (bs : List ℂ) : mixed bs (fun t => f t+g t) z = mixed bs f z+mixed bs g z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have hh : mixed bs (fun t => f t+g t) =ᶠ[𝓝 z] fun t => mixed bs f t+mixed bs g t :=
      (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono (fun t ht => ih ht.1 ht.2)
    simp only [mixed,factor,dz,dbar,hh.fderiv_eq,
      fderiv_add (mixed_analyticAt hf bs).differentiableAt (mixed_analyticAt hg bs).differentiableAt,
      ContinuousLinearMap.add_apply]
    ring

theorem harmonicTail_output (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ) (z : ℂ) :
    mixed bs (asComplex (harmonicTailInput terms bs n)) z =
      mixed bs (asComplex (polynomialInput terms)) z +
      (derivMult n bs.length/2:ℂ)*(z^n+bs.prod*(conj z)^n) := by
  let F := asComplex (polynomialInput terms)
  let G (z : ℂ) : ℂ := ((z^(n+bs.length)).re:ℝ)
  have eq : asComplex (harmonicTailInput terms bs n)=fun z=>F z+G z := by
    funext z; simp [F,G,asComplex,harmonicTailInput]
  have hF : AnalyticAt ℝ F z := (ofRealCLM.analyticAt _).comp (polynomialInput_analyticAt terms z)
  have hG : AnalyticAt ℝ G z :=
    (ofRealCLM.analyticAt _).comp ((reCLM.analyticAt _).comp (analyticAt_id.pow _))
  rw [eq,mixed_add_analytic hF hG bs]
  exact congrArg (fun y => mixed bs F z+y) (mixed_re_pow bs n z)

private theorem harmonic_tail_error (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (a n : ℕ) (ha : a<n) :
    (fun z=>mixed bs (asComplex (polynomialInput terms)) z -
      mixed bs (asComplex (harmonicTailInput terms bs n)) z) =O[𝓝 0] (fun z : ℂ=>‖z‖^(a+1)) := by
  let c : ℂ := derivMult n bs.length/2
  refine Asymptotics.IsBigO.of_bound (‖c‖*(1+‖bs.prod‖)) ?_
  have small : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖<1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    simpa using hz
  filter_upwards [small] with z hz
  simp only [harmonicTail_output,sub_add_cancel_left,norm_neg,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  change ‖c‖ * ‖z^n+bs.prod*(conj z)^n‖ ≤ ‖c‖*(1+‖bs.prod‖)*‖z‖^(a+1)
  calc
    _ ≤ ‖c‖*(‖z‖^n+‖bs.prod‖*‖z‖^n) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_pow,norm_mul,norm_conj] using norm_add_le (z^n) (bs.prod*(conj z)^n)
    _ = ‖c‖*(1+‖bs.prod‖)*‖z‖^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.le ha)
      (mul_nonneg (norm_nonneg _) (by positivity))

/-- Every sufficiently high harmonic tail works for the same finite core.
The degree of its induced output tail strictly exceeds the degrees of every
Cartesian monomial encoded by the old input and by its mixed output. -/
theorem exists_index_preserving_harmonic_tail {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (bs : List ℂ) (hi : IsolatedZero (mixed bs (asComplex U))) :
    ∃ (ts : List (ℝ×ℕ×ℕ)) (K : ℕ), ceiling (lift ts)≤K ∧ ceiling (mixedTerms bs (lift ts))≤K ∧
      ∀ n : ℕ, K<n → IsolatedZero (mixed bs (asComplex (harmonicTailInput ts bs n))) ∧
        ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ↔
          HasLocalIndex (mixed bs (asComplex (harmonicTailInput ts bs n))) k := by
  obtain ⟨ts,hiso,same⟩ := exists_index_preserving_polynomial hU bs hi
  let f := mixed bs (asComplex (polynomialInput ts))
  have af : AnalyticAt ℝ f 0 := mixed_analyticAt ((ofRealCLM.analyticAt _).comp (polynomialInput_analyticAt ts 0)) bs
  obtain ⟨a,c,hc,lower⟩ := isolated_power_lower f af hiso
  let K := max a (max (ceiling (lift ts)) (ceiling (mixedTerms bs (lift ts))))
  refine ⟨ts,K,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..),?_⟩
  intro n hn
  have an : a<n := (le_max_left ..).trans_lt hn
  let g := mixed bs (asComplex (harmonicTailInput ts bs n))
  have ag : AnalyticAt ℝ g 0 := mixed_analyticAt ((ofRealCLM.analyticAt _).comp (harmonicTailInput_analytic ts bs n 0)) bs
  have close : CloseOutput f g := closeOutput_of_power_bounds hc af.eventually_continuousAt
    ag.eventually_continuousAt lower (harmonic_tail_error ts bs a n an)
  have g0 : g 0=0 := by
    have pos : 0<n := Nat.zero_lt_of_lt an
    simp [g,harmonicTail_output,zero_pow pos.ne',hiso.1]
  exact ⟨isolatedZero_of_close g0 close,fun k => (same k).trans (hasLocalIndex_iff_of_close close)⟩

def HarmonicTopPolynomialBound : Prop :=
  ∀ (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ), bs≠[] → (∀ b∈bs,‖b‖<1) →
    ∀ n : ℕ, ceiling (lift ts)<n → ceiling (mixedTerms bs (lift ts))<n →
    IsolatedZero (mixed bs (asComplex (harmonicTailInput ts bs n))) →
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex (harmonicTailInput ts bs n))) k ∧ -(bs.length:ℤ)≤k

theorem mixedIndexBound_iff_harmonicTopPolynomialBound : MixedIndexBound ↔ HarmonicTopPolynomialBound := by
  constructor
  · intro all ts bs hn hb n _ _ hi
    exact all _ bs (harmonicTailInput_analytic ts bs n 0) hn hb hi
  · intro test U bs hU hn hb hi
    obtain ⟨ts,K,inp,out,all⟩ := exists_index_preserving_harmonic_tail hU bs hi
    obtain ⟨his,same⟩ := all (K+1) (Nat.lt_succ_self _)
    obtain ⟨k,hk,lower⟩ := test ts bs hn hb (K+1) (inp.trans_lt (Nat.lt_succ_self _))
      (out.trans_lt (Nat.lt_succ_self _)) his
    exact ⟨k,(same k).mpr hk,lower⟩

/-- In the independent complex coordinates X=x+iy and Y=x−iy, the two
complexified leading equations are a nonsingular combination of X^n,Y^n.
Their only common affine zero is the origin. -/
theorem harmonic_tail_no_common_direction (bs : List ℂ) (hne : bs≠[])
    (hb : ∀ b∈bs, ‖b‖<1) (n : ℕ) (x y : ℂ)
    (h : x^n+bs.prod*y^n=0) (h' : conj bs.prod*x^n+y^n=0) : x=0 ∧ y=0 := by
  have small := prod_norm_lt_one bs hne hb
  have det : 1-conj bs.prod*bs.prod≠0 := by
    intro eq
    have e : conj bs.prod*bs.prod=1 := (sub_eq_zero.mp eq).symm
    have norm := congrArg (fun z:ℂ=>‖z‖) e
    change ‖conj bs.prod*bs.prod‖ = ‖(1:ℂ)‖ at norm
    rw [norm_mul,norm_conj,norm_one] at norm
    nlinarith [norm_nonneg bs.prod]
  have eq : (1-conj bs.prod*bs.prod)*y^n=0 := by linear_combination h'-conj bs.prod*h
  have hy := (mul_eq_zero.mp eq).resolve_left det
  have hx : x^n=0 := by simpa [hy] using h
  exact ⟨by_contra (fun h => pow_ne_zero n h hx),by_contra (fun h => pow_ne_zero n h hy)⟩

end MixedLoewner.Analytic
