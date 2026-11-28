import MixedLoewner.LeadingTerm

/-! # A regular factored homogeneous leading output

The leading term may be any product c ∏(a z + b conj(z)) with unequal
coefficient norms in each linear factor. An arbitrary little-o remainder
is permitted. The theorem computes the index of the *actual* perturbed
germ, as the sum of the signs of the linear factors, and hence bounds
its absolute value by the homogeneous degree. No Puiseux chart is assumed.
-/
noncomputable section
open Complex Filter Asymptotics
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

theorem circleWinding_mul {f g : ℂ → ℂ} {r : ℝ} {i j : Int}
    (hf : circleWinding f r i) (hg : circleWinding g r j) :
    circleWinding (fun z => f z * g z) r (i+j) := by
  obtain ⟨u,hu,huval,huend⟩ := hf
  obtain ⟨v,hv,hvval,hvend⟩ := hg
  refine ⟨fun t => u t + v t, hu.add hv, ?_, ?_⟩
  · intro t ht
    obtain ⟨hfn, hfu⟩ := huval t ht
    obtain ⟨hgn, hgv⟩ := hvval t ht
    refine ⟨mul_ne_zero hfn hgn, ?_⟩
    change f (circleMap 0 r t) * g (circleMap 0 r t) = _
    calc
      _ = _ := congrArg₂ (· * ·) hfu hgv
      _ = _ := by
        simp only [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
  · change (u _ + v _) - (u _ + v _) = _
    push_cast
    linarith

theorem hasLocalIndex_mul {f g : ℂ → ℂ} {i j : Int}
    (hf : HasLocalIndex f i) (hg : HasLocalIndex g j) :
    HasLocalIndex (fun z => f z * g z) (i+j) := by
  obtain ⟨rf, hrf, hf⟩ := hf
  obtain ⟨rg, hrg, hg⟩ := hg
  exact ⟨min rf rg, lt_min hrf hrg, fun r hr hr' =>
    circleWinding_mul (hf r hr (lt_min_iff.mp hr').1) (hg r hr (lt_min_iff.mp hr').2)⟩

theorem hasLocalIndex_const (c : ℂ) (hc : c ≠ 0) : HasLocalIndex (fun _ => c) 0 := by
  refine ⟨1,by norm_num, fun r _ _ => ?_⟩
  refine ⟨fun _ => c.arg,continuousOn_const,fun _ _ => ⟨hc,?hi⟩,by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

/-- A factored homogeneous complex output with scalar c. -/
def factoredForm (c : ℂ) : List (ℂ × ℂ) → ℂ → ℂ
  | [], _ => c
  | (a,b) :: tail, z => leadingModes a b 1 z * factoredForm c tail z

def factorTurns : List (ℂ × ℂ) → Int
  | [] => 0
  | (a,b) :: tail => (if ‖b‖ < ‖a‖ then 1 else -1) + factorTurns tail

def factorGap (c : ℂ) : List (ℂ × ℂ) → ℝ
  | [] => ‖c‖
  | (a,b) :: tail => |‖a‖-‖b‖| * factorGap c tail

def RegularFactors (xs : List (ℂ × ℂ)) : Prop :=
  ∀ v ∈ xs, ‖v.1‖ ≠ ‖v.2‖

theorem factorTurns_bounds (xs : List (ℂ × ℂ)) :
    -(xs.length:Int) ≤ factorTurns xs ∧ factorTurns xs ≤ (xs.length:Int) := by
  induction xs with
  | nil => simp [factorTurns]
  | cons v tail ih =>
    rcases v with ⟨a,b⟩
    simp only [factorTurns,List.length_cons,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

theorem factoredForm_index (c : ℂ) (hc : c ≠ 0) (xs : List (ℂ × ℂ))
    (hr : RegularFactors xs) : HasLocalIndex (factoredForm c xs) (factorTurns xs) := by
  induction xs with
  | nil => exact hasLocalIndex_const c hc
  | cons v tail ih =>
    rcases v with ⟨a,b⟩
    have hnorm : ‖a‖ ≠ ‖b‖ := hr (a,b) (by simp)
    have htail := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))
    simp only [factorTurns]
    by_cases hp : ‖b‖ < ‖a‖
    · rw [if_pos hp]
      exact hasLocalIndex_mul (leadingModes_pos_index hp 1) htail
    · rw [if_neg hp]
      exact hasLocalIndex_mul (leadingModes_neg_index (lt_of_le_of_ne (le_of_not_gt hp) hnorm) 1) htail

theorem factorGap_pos {c : ℂ} (hc : c ≠ 0) (xs : List (ℂ × ℂ))
    (hr : RegularFactors xs) : 0 < factorGap c xs := by
  induction xs with
  | nil => exact norm_pos_iff.mpr hc
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    have hneq : ‖a‖ ≠ ‖b‖ := hr (a,b) (by simp)
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)))

theorem factoredForm_lower (c z : ℂ) (xs : List (ℂ × ℂ)) :
    factorGap c xs * ‖z‖^xs.length ≤ ‖factoredForm c xs z‖ := by
  induction xs with
  | nil => simp [factorGap,factoredForm]
  | cons v tail ih =>
    rcases v with ⟨a,b⟩
    have hfactor := leadingModes_lower a b 1 z
    have hm : 0 ≤ |‖a‖-‖b‖| * ‖z‖^1 := mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg z) 1)
    simpa only [factorGap,factoredForm,List.length_cons,pow_succ,pow_zero,one_mul,norm_mul]
      using (show |‖a‖-‖b‖| * factorGap c tail * ‖z‖^(tail.length+1) ≤
          ‖leadingModes a b 1 z‖ * ‖factoredForm c tail z‖ by
        calc
          _ = (|‖a‖-‖b‖| * ‖z‖^1) * (factorGap c tail * ‖z‖^tail.length) := by rw [pow_succ]; ring
          _ ≤ (|‖a‖-‖b‖| * ‖z‖^1) * ‖factoredForm c tail z‖ := mul_le_mul_of_nonneg_left ih hm
          _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      )

theorem continuous_factoredForm (c : ℂ) (xs : List (ℂ × ℂ)) : Continuous (factoredForm c xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons v tail ih =>
    rcases v with ⟨a,b⟩
    have fac : Continuous (leadingModes a b 1) :=
      (continuous_const.mul (continuous_id.pow 1)).add (continuous_const.mul (Complex.continuous_conj.pow 1))
    exact fac.mul ih

/-- The index of any continuous-near-zero germ with this regular leading
form, computed from the real-linear factors; e may be smaller than d. -/
theorem index_of_regular_factored_leading (c : ℂ) (hc : c ≠ 0) (xs : List (ℂ × ℂ))
    (hr : RegularFactors xs) {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hrem : (fun z => g z - factoredForm c xs z) =o[𝓝 0] (fun z : ℂ => z^xs.length)) :
    HasLocalIndex g (factorTurns xs) := by
  have hp := factorGap_pos hc xs hr
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0,
      ‖g z-factoredForm c xs z‖ ≤ (factorGap c xs/2)*‖z‖^xs.length := by
    simpa only [norm_pow] using hrem.bound (half_pos hp)
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp (hg.and hsmall)
  apply (hasLocalIndex_iff_of_close ?_).mp (factoredForm_index c hc xs hr)
  refine ⟨ρ,hρ,fun z hz hzρ => ?_⟩
  obtain ⟨hgz,he⟩ := hball (by simpa using hzρ : dist z 0 < ρ)
  exact ⟨(continuous_factoredForm c xs).continuousAt,hgz,
    (he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hp) (pow_pos hz _))).trans_le
      (factoredForm_lower c z xs)⟩

theorem mixed_bound_of_regular_factored_leading (u : ℂ → ℝ) (bs : List ℂ)
    (c : ℂ) (hc : c ≠ 0) (xs : List (ℂ × ℂ)) (he : xs.length ≤ bs.length)
    (hr : RegularFactors xs) (hg : ∀ᶠ z in 𝓝 0, ContinuousAt (mixed bs (asComplex u)) z)
    (hrem : (fun z => mixed bs (asComplex u) z - factoredForm c xs z)
      =o[𝓝 0] (fun z : ℂ => z^xs.length)) :
    ∃ k : Int, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length:Int) ≤ k := by
  have h := factorTurns_bounds xs
  exact ⟨_,index_of_regular_factored_leading c hc xs hr hg hrem,by omega⟩

end MixedLoewner.Analytic
