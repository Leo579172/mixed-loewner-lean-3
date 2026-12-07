import MixedLoewner.PositivePowers
import MixedLoewner.AnalyticBoundStatements
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-! # Local index and the conjugate pure-power specialization

The local index is unique. Complex conjugation reverses its sign, giving the
pure-power upper bound from the analytic mixed lower bound.
-/

noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

/-- Any two continuous arguments differ by a constant integer multiple of a
full turn. This makes the integer in the specification intrinsic. -/
theorem circleWinding_unique {f : ℂ → ℂ} {r : ℝ} {j k : ℤ}
    (hj : circleWinding f r j) (hk : circleWinding f r k) : j = k := by
  rcases hj with ⟨a, ha, hfa, he⟩
  rcases hk with ⟨b, hb, hfb, hf⟩
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := Real.two_pi_pos
  let S := Icc 0 p
  let diff (t : ℝ) := (a t - b t) / p
  have hdiff : ContinuousOn diff S := (ha.sub hb).div_const _
  have hZ (t : ℝ) (ht : t ∈ S) : ∃ n : ℤ, diff t = (n : ℝ) := by
    obtain ⟨hn, h1⟩ := hfa t ht
    obtain ⟨_, h2⟩ := hfb t ht
    have hnorm : (‖f (circleMap 0 r t)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
    have hphase := mul_left_cancel₀ hnorm (h1.symm.trans h2)
    have hcircle : Circle.exp (a t) = Circle.exp (b t) := Subtype.ext hphase
    obtain ⟨n, h⟩ := Circle.exp_eq_exp.mp hcircle
    exact ⟨n, (div_eq_iff hp.ne').mpr (by dsimp [p]; linarith)⟩
  let n (t : ℝ) := ⌊diff t⌋
  have hn {t : ℝ} (ht : t ∈ S) : (n t : ℝ) = diff t := by
    obtain ⟨i, hi⟩ := hZ t ht
    simp [n, hi]
  have hc : ContinuousOn n S :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.mpr
      (hdiff.congr fun _ ht => hn ht)
  have h0 : 0 ∈ S := ⟨le_rfl, hp.le⟩
  have hlast : p ∈ S := ⟨hp.le, le_rfl⟩
  have hsame := isPreconnected_Icc.constant hc hlast h0
  have hD : diff p = diff 0 := (hn hlast).symm.trans ((congrArg ((↑) : ℤ → ℝ) hsame).trans (hn h0))
  have heq : a p - b p = a 0 - b 0 := (div_left_inj' hp.ne').mp hD
  have hjk : p * (j : ℝ) = p * (k : ℝ) := by dsimp [p] at *; linarith
  exact_mod_cast mul_left_cancel₀ hp.ne' hjk

theorem localIndex_unique {f : ℂ → ℂ} {j k : ℤ}
    (hj : HasLocalIndex f j) (hk : HasLocalIndex f k) : j = k := by
  rcases hj with ⟨s, hs, hjs⟩
  rcases hk with ⟨t, ht, hkt⟩
  let r := min s t / 2
  have hm : 0 < min s t := lt_min hs ht
  have hr : 0 < r := half_pos hm
  have hrs : r < min s t := half_lt_self hm
  exact circleWinding_unique (hjs r hr (lt_of_lt_of_le hrs (min_le_left _ _)))
    (hkt r hr (lt_of_lt_of_le hrs (min_le_right _ _)))

theorem dbar_conj (f : ℂ → ℂ) :
    dbar (fun z => conj (f z)) = fun z => conj (dz f z) := by
  funext z
  have h : fderiv ℝ (fun x => conj (f x)) z =
      (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    conjCLE.comp_fderiv
  simp [dz, dbar, h, map_div₀, map_sub, map_mul, map_ofNat]

theorem pure_eq_conj (d : ℕ) (u : ℂ → ℝ) :
    positivePowers d (asComplex u) = fun z => conj (mixed (List.replicate d 0) (asComplex u) z) := by
  induction d with
  | zero => ext z; simp [positivePowers, mixed, asComplex]
  | succ n ih =>
    rw [positivePowers, ih, dbar_conj]
    simp [List.replicate_succ, mixed, factor]

theorem isolated_conj {f : ℂ → ℂ} (h : IsolatedZero (fun z => conj (f z))) :
    IsolatedZero f := by
  rcases h with ⟨hf, ε, hε, hn⟩
  exact ⟨by simpa using hf, ε, hε, fun z hz hεz => by simpa using hn z hz hεz⟩

theorem circleWinding_conj {f : ℂ → ℂ} {r : ℝ} {k : ℤ}
    (h : circleWinding f r k) : circleWinding (fun z => conj (f z)) r (-k) := by
  rcases h with ⟨a, ha, hw, hk⟩
  refine ⟨fun t => -(a t), ha.neg, ?_, ?_⟩
  · intro t ht
    obtain ⟨hn, hp⟩ := hw t ht
    refine ⟨by simpa using hn, ?_⟩
    simpa [← exp_conj, mul_neg] using congrArg (conj : ℂ → ℂ) hp
  · push_cast
    linarith

theorem localIndex_conj {f : ℂ → ℂ} {k : ℤ} (h : HasLocalIndex f k) :
    HasLocalIndex (fun z => conj (f z)) (-k) := by
  obtain ⟨ε, hε, hr⟩ := h
  exact ⟨ε, hε, fun r hp hs => circleWinding_conj (hr r hp hs)⟩

theorem pure_of_mixed (h : MixedIndexBound) : PureIndexBound := by
  intro u d hu hd hzero
  rw [pure_eq_conj] at hzero ⊢
  have hne : List.replicate d (0 : ℂ) ≠ [] := by
    intro hn
    have := congrArg List.length hn
    simp at this
    omega
  obtain ⟨k, hk, hb⟩ := h u (List.replicate d 0) hu hne
    (by intro β hβ; have hz : β = 0 := (List.mem_replicate.mp hβ).2; simp [hz])
    (isolated_conj hzero)
  exact ⟨-k, localIndex_conj hk, by simpa using neg_le_neg hb⟩

end MixedLoewner.Analytic
