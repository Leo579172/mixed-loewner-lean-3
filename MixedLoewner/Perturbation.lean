import MixedLoewner.Analytic

/-!
# Finite approximation and the index on small circles

The winding predicate is the one in `Analytic.lean`. If the error in the
output is strictly smaller than the norm of the original field, its ratio
with the original field lies in the right half-plane. The principal argument
of this ratio is therefore a continuous periodic correction of a lift.

At the end, a finite real bivariate polynomial is represented by a list of
coefficient/degree triples. The existence of a close polynomial *output* for
every isolated analytic input is left as a named mathematical hypothesis.
-/

noncomputable section
open Complex Set

namespace MixedLoewner.Analytic

private theorem ratio_re_of_norm_sub_lt {w z : ℂ} (h : ‖w-z‖ < ‖z‖) :
    0 < (w/z).re := by
  have hz : z ≠ 0 := by
    intro hz
    subst z
    simpa using (lt_of_le_of_lt (norm_nonneg _) h)
  have hdiv : ‖w/z-1‖ < 1 := by
    have heq : w/z-1 = (w-z)/z := by field_simp
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hz)).mpr h
  have hl := (abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm _) hdiv)).1
  simp only [sub_re, one_re] at hl
  linarith

/-- A positive-real-part ratio preserves winding on a circle by an explicit angle lift. -/
theorem circleWinding_of_ratio_re_radii {f g : ℂ → ℂ} {r s : ℝ} {k : ℤ}
    (hf : Continuous (fun t => f (circleMap 0 r t)))
    (hg : Continuous (fun t => g (circleMap 0 s t)))
    (hp : ∀ t, 0 < (g (circleMap 0 s t) / f (circleMap 0 r t)).re)
    (h : circleWinding f r k) : circleWinding g s k := by
  let q (t : ℝ) := g (circleMap 0 s t) / f (circleMap 0 r t)
  have fnz (t : ℝ) : f (circleMap 0 r t) ≠ 0 := by
    intro hz
    simpa [hz] using hp t
  have qnz (t : ℝ) : q t ≠ 0 := by
    intro hq
    have hpos : 0 < (q t).re := hp t
    simp [hq] at hpos
  have hfac (t : ℝ) : f (circleMap 0 r t) * q t = g (circleMap 0 s t) := by
    dsimp only [q]
    field_simp [fnz t]
  have hcq : Continuous q := hg.div hf fnz
  have hca : Continuous (fun t => (q t).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : q t ∈ Complex.slitPlane := Or.inl (hp t)
    exact (Complex.continuousAt_arg hz).comp (f := q) hcq.continuousAt
  have hends : q (2 * Real.pi) = q 0 := by
    have hper := periodic_circleMap 0 r 0
    have hperS := periodic_circleMap 0 s 0
    rw [zero_add] at hper hperS
    simp only [q, hper, hperS]
  obtain ⟨a, ha, haeq, haend⟩ := h
  refine ⟨fun t => a t + (q t).arg, ha.add hca.continuousOn, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, hphase⟩ := haeq t ht
    refine ⟨hfac t ▸ mul_ne_zero (fnz t) (qnz t), ?_⟩
    have hn : (‖g (circleMap 0 s t)‖ : ℂ) =
        (‖f (circleMap 0 r t)‖ : ℂ) * (‖q t‖ : ℂ) := by
      rw [← hfac t, norm_mul, Complex.ofReal_mul]
    calc
      g (circleMap 0 s t) = f (circleMap 0 r t) * q t := (hfac t).symm
      _ = ((‖f (circleMap 0 r t)‖ : ℂ) * exp ((a t : ℂ)*I)) *
          ((‖q t‖ : ℂ) * exp (((q t).arg : ℂ)*I)) :=
        congrArg₂ (· * ·) hphase (Complex.norm_mul_exp_arg_mul_I _).symm
      _ = _ := by
        rw [hn, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
  · change a (2 * Real.pi) + (q (2 * Real.pi)).arg - (a 0 + (q 0).arg) = _
    rw [hends]
    linarith

theorem circleWinding_of_ratio_re {f g : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (hf : Continuous (fun t => f (circleMap 0 r t)))
    (hg : Continuous (fun t => g (circleMap 0 r t)))
    (hp : ∀ t, 0 < (g (circleMap 0 r t) / f (circleMap 0 r t)).re)
    (h : circleWinding f r k) : circleWinding g r k :=
  circleWinding_of_ratio_re_radii hf hg hp h

/-- Pointwise strict closeness of the two angular paths gives equality of the winding predicates. -/
theorem circleWinding_iff_of_close_radii {f g : ℂ → ℂ} {r s : ℝ} {k : ℤ}
    (hf : Continuous (fun t => f (circleMap 0 r t)))
    (hg : Continuous (fun t => g (circleMap 0 s t)))
    (hc : ∀ t, ‖g (circleMap 0 s t) - f (circleMap 0 r t)‖ <
      ‖f (circleMap 0 r t)‖) : circleWinding f r k ↔ circleWinding g s k := by
  have hp (t : ℝ) := ratio_re_of_norm_sub_lt (hc t)
  refine ⟨circleWinding_of_ratio_re_radii hf hg hp, circleWinding_of_ratio_re_radii hg hf ?_⟩
  intro t
  rw [← inv_div, Complex.inv_re]
  refine div_pos (hp t) (Complex.normSq_pos.mpr ?_)
  intro hz
  simpa [hz] using hp t

/-- Uniform closeness on one circle gives equality of the winding predicates. -/
theorem circleWinding_iff_of_close {f g : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (hf : Continuous (fun t => f (circleMap 0 r t)))
    (hg : Continuous (fun t => g (circleMap 0 r t)))
    (hc : ∀ t, ‖g (circleMap 0 r t) - f (circleMap 0 r t)‖ <
      ‖f (circleMap 0 r t)‖) : circleWinding f r k ↔ circleWinding g r k :=
  circleWinding_iff_of_close_radii hf hg hc

/-- Closeness and continuity are needed only on one punctured neighborhood. -/
def CloseOutput (f g : ℂ → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
    ContinuousAt f z ∧ ContinuousAt g z ∧ ‖g z - f z‖ < ‖f z‖

theorem hasLocalIndex_iff_of_close {f g : ℂ → ℂ} {k : ℤ} (h : CloseOutput f g) :
    HasLocalIndex f k ↔ HasLocalIndex g k := by
  obtain ⟨R, hR, close⟩ := h
  have hc (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      circleWinding f r k ↔ circleWinding g r k := by
    have hall (t : ℝ) := close (circleMap 0 r t)
      (by simpa [abs_of_pos hr] using hr) (by simpa [abs_of_pos hr] using hrR)
    have hmap : Continuous (circleMap (0 : ℂ) r) := by unfold circleMap; fun_prop
    apply circleWinding_iff_of_close
    · exact continuous_iff_continuousAt.mpr (fun t => (hall t).1.comp hmap.continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun t => (hall t).2.1.comp hmap.continuousAt)
    · exact fun t => (hall t).2.2
  constructor <;> rintro ⟨S, hS, hw⟩ <;>
    refine ⟨min S R, lt_min hS hR, fun r hr hs => ?_⟩
  · exact (hc r hr (lt_min_iff.mp hs).2).mp (hw r hr (lt_min_iff.mp hs).1)
  · exact (hc r hr (lt_min_iff.mp hs).2).mpr (hw r hr (lt_min_iff.mp hs).1)

theorem isolatedZero_of_close {f g : ℂ → ℂ} (hg : g 0 = 0) (h : CloseOutput f g) :
    IsolatedZero g := by
  obtain ⟨R, hR, close⟩ := h
  refine ⟨hg, R, hR, fun z hz hzR hgzero => ?_⟩
  simpa [hgzero] using (close z hz hzR).2.2

/-- A lower bound of order a and an approximation error of order a+1
    suffice, with an explicit smaller radius. -/
theorem closeOutput_of_higher_order {f g : ℂ → ℂ} {R c C : ℝ} (a : ℕ)
    (hR : 0 < R) (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      ContinuousAt f z ∧ ContinuousAt g z ∧
      c * ‖z‖^a ≤ ‖f z‖ ∧ ‖g z - f z‖ ≤ C * ‖z‖^(a+1)) : CloseOutput f g := by
  have hD : 0 < C+1 := by linarith
  refine ⟨min R (c/(C+1)), lt_min hR (div_pos hc hD), ?_⟩
  intro z hz hsmall
  obtain ⟨hzR, hzr⟩ := lt_min_iff.mp hsmall
  obtain ⟨hf, hg, hlo, herror⟩ := hb z hz hzR
  have hmain : C*‖z‖ < c := by
    have := (lt_div_iff₀ hD).mp hzr
    nlinarith
  refine ⟨hf, hg, herror.trans_lt (lt_of_lt_of_le ?_ hlo)⟩
  calc
    C * ‖z‖^(a+1) = (C*‖z‖) * ‖z‖^a := by rw [pow_succ]; ring
    _ < c * ‖z‖^a := mul_lt_mul_of_pos_right hmain (pow_pos hz a)

/-- Real bivariate polynomials as finite sums of monomials c*x^i*y^j. -/
def polynomialInput (terms : List (ℝ × ℕ × ℕ)) (z : ℂ) : ℝ :=
  (terms.map (fun t => t.1 * z.re^t.2.1 * z.im^t.2.2)).sum

def PolynomialMixedBound : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (bs : List ℂ), bs ≠ [] →
    (∀ β ∈ bs, ‖β‖ < 1) → IsolatedZero (mixed bs (asComplex (polynomialInput terms))) →
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex (polynomialInput terms))) k ∧
      -(bs.length : ℤ) ≤ k

theorem polynomialInput_analyticAt (terms : List (ℝ × ℕ × ℕ)) (z : ℂ) :
    AnalyticAt ℝ (polynomialInput terms) z := by
  induction terms with
  | nil =>
    simpa [polynomialInput] using (analyticAt_const (v := (0 : ℝ)) (x := z) (𝕜 := ℝ))
  | cons t ts ih =>
    have hx : AnalyticAt ℝ Complex.re z := Complex.reCLM.analyticAt _
    have hy : AnalyticAt ℝ Complex.im z := Complex.imCLM.analyticAt _
    have hc : AnalyticAt ℝ (fun _ : ℂ => t.1) z := analyticAt_const
    exact (((hc.mul (hx.pow t.2.1)).mul (hy.pow t.2.2)).add ih)

/-- Restricting the analytic assertion to polynomials requires no approximation hypothesis. -/
theorem polynomialMixedBound_of_analytic (h : MixedIndexBound) : PolynomialMixedBound :=
  fun terms bs hn hb hz => h _ bs (polynomialInput_analyticAt terms 0) hn hb hz

/-- Remaining analytic input in the finite-determination argument. -/
def PolynomialOutputApproximation : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] →
    (∀ β ∈ bs, ‖β‖ < 1) → IsolatedZero (mixed bs (asComplex u)) →
    ∃ terms : List (ℝ × ℕ × ℕ),
      mixed bs (asComplex (polynomialInput terms)) 0 = 0 ∧
      CloseOutput (mixed bs (asComplex u)) (mixed bs (asComplex (polynomialInput terms)))

/-- The weak analytic assertion follows from the weak polynomial assertion
    and a close polynomial output for each isolated analytic input. -/
theorem mixedIndexBound_of_polynomial (hp : PolynomialMixedBound)
    (ha : PolynomialOutputApproximation) : MixedIndexBound := by
  intro u bs hu hn hbs hzero
  obtain ⟨terms, hroot, hclose⟩ := ha u bs hu hn hbs hzero
  obtain ⟨k, hk, hlower⟩ := hp terms bs hn hbs (isolatedZero_of_close hroot hclose)
  exact ⟨k, (hasLocalIndex_iff_of_close hclose).mpr hk, hlower⟩

theorem mixedIndexBound_iff_polynomial (ha : PolynomialOutputApproximation) :
    MixedIndexBound ↔ PolynomialMixedBound :=
  ⟨polynomialMixedBound_of_analytic, fun hp => mixedIndexBound_of_polynomial hp ha⟩

end MixedLoewner.Analytic
