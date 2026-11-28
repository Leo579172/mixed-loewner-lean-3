import MixedLoewner.NormalizedHarmonicFibers
import MixedLoewner.SignedRegularFiberTest

/-! Global degree and the complementary signed count for normalized harmonic tails. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators ComplexConjugate

namespace MixedLoewner.CartesianPolynomial
open Analytic

private theorem value_growth (ts : List Term) (m : ℕ) (deg : ceiling ts ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖value ts z‖ ≤ C * ‖z‖ ^ m := by
  induction ts with
  | nil => exact ⟨0,le_rfl,fun _ _ => by simp [value]⟩
  | cons s ts ih =>
    have hdeg := max_le_iff.mp deg
    obtain ⟨C,hC,old⟩ := ih hdeg.2
    refine ⟨‖s.1‖+C,add_nonneg (norm_nonneg _) hC,fun z hz => ?_⟩
    have hx : ‖xpos z‖ ≤ ‖z‖ := by simpa [xpos] using abs_re_le_norm z
    have hy : ‖ypos z‖ ≤ ‖z‖ := by simpa [ypos] using abs_im_le_norm z
    have mon : ‖term s z‖ ≤ ‖s.1‖*‖z‖^m := by
      simp only [term,norm_mul,norm_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ‖z‖^s.2.1 * ‖z‖^s.2.2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
          (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
        _ = ‖z‖^(s.2.1+s.2.2) := (pow_add ..).symm
        _ ≤ ‖z‖^m := pow_le_pow_right₀ hz hdeg.1
    change ‖term s z + value ts z‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add mon (old z hz)).trans_eq (add_mul ..).symm)

private theorem value_continuous (ts : List Term) : Continuous (value ts) := by
  induction ts with
  | nil => exact continuous_const
  | cons s ts ih => exact (((continuous_const.mul (xpos.continuous.pow _)).mul
      (ypos.continuous.pow _)).add ih)

/-- A holomorphic top term dominates even in the presence of a smaller
antiholomorphic top coefficient, with arbitrary lower Cartesian terms. -/
theorem eventually_circleWinding_harmonic_top (ts : List Term) (n : ℕ) (degree : ceiling ts < n)
    {A q : ℂ} (hA : A ≠ 0) (hq : ‖q‖ < 1) :
    ∀ᶠ r : ℝ in atTop, circleWinding
      (fun z => value ts z + A * (z^n + q * (conj z)^n)) r (n:ℤ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt degree)
  obtain ⟨C,_,growth⟩ := value_growth ts m (Nat.le_of_lt_succ degree)
  let a := ‖A‖ * (1-‖q‖)
  have ha : 0<a := mul_pos (norm_pos_iff.mpr hA) (sub_pos.mpr hq)
  filter_upwards [eventually_gt_atTop (max 1 (C/a))] with r hr
  obtain ⟨hr1,hrC⟩ := max_lt_iff.mp hr
  have pos : 0<r := zero_lt_one.trans hr1
  have slope := (div_lt_iff₀ ha).mp hrC
  let g := fun z : ℂ => value ts z + A * (z^(m+1) + q * (conj z)^(m+1))
  let f := fun z : ℂ => A*z^(m+1)
  have cf : Continuous f := continuous_const.mul (continuous_id.pow _)
  have cg : Continuous g := (value_continuous ts).add (continuous_const.mul
    ((continuous_id.pow _).add (continuous_const.mul (continuous_conj.pow _))))
  have path : Continuous (circleMap (0:ℂ) r) := by unfold circleMap; fun_prop
  apply (circleWinding_iff_of_close (cf.comp path) (cg.comp path) ?_).mp
    (circleWinding_const_mul hA (circleWinding_zpow pos (m+1)))
  intro t
  let z := circleMap (0:ℂ) r t
  have eq : ‖z‖=r := by simp [z,norm_circleMap_zero,abs_of_pos pos]
  have small := growth z (eq ▸ hr1.le)
  change ‖g z - f z‖ < ‖f z‖
  have diff : g z-f z = value ts z+A*q*(conj z)^(m+1) := by dsimp [g,f]; ring
  rw [diff]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add_right small _).trans_lt
  simp only [f,norm_mul,norm_pow,norm_conj,eq,pow_succ]
  have η := mul_lt_mul_of_pos_right slope (pow_pos pos m)
  dsimp [a] at η
  linarith only [show C*r^m < r*(‖A‖*(1-‖q‖))*r^m from η]

end MixedLoewner.CartesianPolynomial

namespace MixedLoewner.CartesianPolynomial
open Analytic

/-- The total signed count of any finite regular fiber equals the winding
of the translated map on sufficiently large circles. -/
theorem signed_full_fiber_of_eventually_winding {f : ℂ → ℂ} {v : ℂ} {n : ℤ}
    (df : Differentiable ℝ f) (regular : IsRegularValue f v) (S : Finset ℂ)
    (mem : ∀ z, z∈S ↔ f z=v)
    (hw : ∀ᶠ r : ℝ in atTop, circleWinding (fun z => f z-v) r n) :
    signedRegularCount f S = n := by
  classical
  let M := ∑ z∈S, ‖z‖
  obtain ⟨r,wind,large⟩ := (hw.and (eventually_gt_atTop (max 0 M))).exists
  obtain ⟨hr,hm⟩ := max_lt_iff.mp large
  have inside (z : ℂ) (hz : z∈S) : ‖z‖<r :=
    (Finset.single_le_sum (f:=fun w : ℂ => ‖w‖) (fun i _ => norm_nonneg i) hz).trans_lt hm
  have zeros (z : ℂ) : z∈S ↔ z∈closedBall 0 r ∧ f z-v=0 := by
    rw [sub_eq_zero]
    exact ⟨fun hz => ⟨by simpa using (inside z hz).le,(mem z).mp hz⟩,fun hz => (mem z).mpr hz.2⟩
  have deriv (a : ℂ) : fderiv ℝ (fun z => f z-v) a=fderiv ℝ f a := fderiv_sub_const v
  have w := circleWinding_eq_signed_fiber hr S (df.continuous.sub continuous_const)
    zeros inside (fun a _ => (df a).sub_const _) (fun a ha => deriv a ▸ regular a ((mem a).mp ha))
  simpa only [signedRegularCount,deriv] using circleWinding_unique w wind

/-- For a finite fiber of total signed count n, the local lower bound is
equivalent to an upper bound on the signed count strictly outside the disk. -/
theorem disk_bound_iff_exterior_count {f : ℂ → ℂ} (S : Finset ℂ) (r : ℝ) {n d : ℤ}
    (total : signedRegularCount f S = n) :
    -d ≤ signedRegularCount f (S.filter (fun z => ‖z‖≤r)) ↔
      signedRegularCount f (S.filter (fun z => r<‖z‖)) ≤ n+d := by
  classical
  have split : signedRegularCount f (S.filter (fun z => ‖z‖≤r)) +
      signedRegularCount f (S.filter (fun z => r<‖z‖)) = signedRegularCount f S := by
    simpa only [signedRegularCount,not_le] using
      Finset.sum_filter_add_sum_filter_not S (fun z => ‖z‖≤r)
        (fun z => if 0<(fderiv ℝ f z).det then (1:ℤ) else -1)
  omega

end MixedLoewner.CartesianPolynomial

namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- Translating the target and adding a sufficiently high harmonic tail
give global degree n for *every* nonempty admissible list. -/
theorem eventually_harmonicTail_shift_winding (ts : List (ℝ×ℕ×ℕ)) (bs : List ℂ) (n : ℕ)
    (hne : bs≠[]) (hb : ∀ b∈bs, ‖b‖<1) (degree : ceiling (mixedTerms bs (lift ts))<n)
    (v : ℂ) : ∀ᶠ r : ℝ in atTop,
      circleWinding (fun z => mixed bs (asComplex (harmonicTailInput ts bs n)) z-v) r (n:ℤ) := by
  let terms := mixedTerms bs (lift ts)
  have deg : ceiling (shiftedTerms v terms) < n := by
    simpa [terms,shiftedTerms,ceiling] using degree
  have hA : leadingScale n bs.length ≠ 0 :=
    div_ne_zero (by exact_mod_cast (derivMult_pos n bs.length).ne') (by norm_num)
  have h := eventually_circleWinding_harmonic_top (shiftedTerms v terms) n deg hA
    (prod_norm_lt_one bs hne hb)
  have eq : (fun z => mixed bs (asComplex (harmonicTailInput ts bs n)) z-v) =
      (fun z => value (shiftedTerms v terms) z + leadingScale n bs.length *
        (z^n+bs.prod*(conj z)^n)) := by
    funext z
    rw [harmonicTail_output,shiftedTerms_value]
    simp only [terms,mixedTerms_correct,value_lift,leadingScale]
    ring
  rwa [eq]

/-- The normalized zero-first-factor representatives have total signed real
fiber count exactly n at every regular target. -/
theorem normalized_total_signed_fiber (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (v : ℂ)
    (regular : IsRegularValue (mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n))) v) :
    let f := mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n))
    signedRegularCount f (finite_normalized_tail_fiber ts tail n degree v).toFinset = (n:ℤ) := by
  let bs := (0:ℂ)::tail
  let f := mixed bs (asComplex (harmonicTailInput ts bs n))
  have df : Differentiable ℝ f := fun z =>
    (mixed_analyticAt ((ofRealCLM.analyticAt _).comp (harmonicTailInput_analytic ts bs n z)) bs).differentiableAt
  apply signed_full_fiber_of_eventually_winding df regular _ (fun _ => Set.Finite.mem_toFinset _)
  let terms := mixedTerms bs (lift ts)
  have deg : ceiling (shiftedTerms v terms) < n := by
    simpa [terms,shiftedTerms,ceiling,bs] using degree
  have hA : leadingScale n bs.length ≠ 0 :=
    div_ne_zero (by exact_mod_cast (derivMult_pos n bs.length).ne') (by norm_num)
  have h := eventually_circleWinding_harmonic_top (shiftedTerms v terms) n deg hA (by simp : ‖(0:ℂ)‖<1)
  have eq : (fun z => f z-v) =
      (fun z => value (shiftedTerms v terms) z + leadingScale n bs.length *
        (z^n+(0:ℂ)*(conj z)^n)) := by
    funext z
    simp only [f,bs,zeroFirst_harmonicTail_output,shiftedTerms_value,terms,
      mixedTerms_correct,value_lift,zero_mul,add_zero]
    ring
  rwa [eq]

end MixedLoewner.HarmonicTail
