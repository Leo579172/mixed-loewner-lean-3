import MixedLoewner.HomogeneousFactorization

/-!
# Upper-shifted winding of a homogeneous binary form

In the angular complexification the two real-plane coordinates `z, conj z`
continue as `exp(iθ), exp(-iθ)`. An upper translation multiplies their
coefficients by opposite positive exponential factors. This breaks every
tie on the real circle in the negative direction. The resulting winding
counts precisely the roots in the *open* unit disk, with multiplicity.
-/

noncomputable section
open Complex Filter Polynomial Set
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- The holomorphic angular extension of the factored binary form. -/
def angularExtension (c : ℂ) : List (ℂ × ℂ) → ℂ → ℂ
  | [], _ => c
  | (a,b) :: tail, θ =>
    (a * exp (θ * I) + b * exp (-(θ * I))) * angularExtension c tail θ

theorem angularExtension_differentiable (c : ℂ) (xs : List (ℂ × ℂ)) :
    Differentiable ℂ (angularExtension c xs) := by
  induction xs with
  | nil => exact differentiable_const _
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    change Differentiable ℂ (fun t : ℂ => (_ * exp (t*I) + _ * exp (-(t*I))) * _)
    apply Differentiable.mul _ ih
    fun_prop

def shiftFactor (s : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.1 * (Real.exp (-s) : ℝ), v.2 * (Real.exp s : ℝ))

theorem angularExtension_shift (c : ℂ) (xs : List (ℂ × ℂ)) (s t : ℝ) :
    angularExtension c xs ((t : ℂ) + s * I) =
      factoredForm c (xs.map (shiftFactor s)) (circleMap 0 1 t) := by
  have hplus : (((t : ℂ)+s*I)*I) = (t:ℂ)*I + (-s : ℝ) := by
    push_cast
    linear_combination (s : ℂ) * Complex.I_sq
  have hminus : -(((t : ℂ)+s*I)*I) = -((t:ℂ)*I) + s := by
    rw [hplus]
    push_cast
    ring
  have eplus : exp (((t : ℂ)+s*I)*I) = exp ((t:ℂ)*I) * ↑(Real.exp (-s)) := by
    rw [hplus, Complex.exp_add, Complex.ofReal_exp]
  have eminus : exp (-(((t : ℂ)+s*I)*I)) = exp (-((t:ℂ)*I)) * ↑(Real.exp s) := by
    rw [hminus, Complex.exp_add, Complex.ofReal_exp]
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    simp only [angularExtension, List.map_cons, shiftFactor, factoredForm, leadingModes,
      pow_one, circleMap_zero, Complex.ofReal_one, one_mul, eplus, eminus, ih,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ]
    ring

theorem angularExtension_on_real (c : ℂ) (xs : List (ℂ × ℂ)) (t : ℝ) :
    angularExtension c xs t = factoredForm c xs (circleMap 0 1 t) := by
  have hx : shiftFactor 0 = id := by funext v; simp [shiftFactor]
  simpa [hx] using angularExtension_shift c xs 0 t

/-- The winding predicate for a periodic angular path, before choosing a plane field. -/
def angularWinding (γ : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 (2 * Real.pi)) ∧
    (∀ t ∈ Icc 0 (2 * Real.pi), γ t ≠ 0 ∧ γ t = (‖γ t‖ : ℂ) * exp ((a t : ℂ)*I)) ∧
    a (2 * Real.pi) - a 0 = 2 * Real.pi * (k : ℝ)

private theorem positiveLinearCircle {A B : ℂ} (h : ‖B‖ < ‖A‖) :
    circleWinding (leadingModes A B 1) 1 1 := by
  have ha : A ≠ 0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt h)
  have hr : ‖B/A‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr ha)]
  have he : leadingModes A B 1 = twoMode A (B/A) 1 := by
    funext z
    simp only [leadingModes,twoMode]
    field_simp
    ring
  rw [he]
  exact twoMode_circleWinding A (B/A) ha hr 1 1 zero_lt_one

private theorem linearCircle {A B : ℂ} (h : ‖A‖ ≠ ‖B‖) :
    circleWinding (leadingModes A B 1) 1 (if ‖B‖ < ‖A‖ then 1 else -1) := by
  split_ifs with hp
  · exact positiveLinearCircle hp
  · have hh : ‖conj A‖ < ‖conj B‖ := by simpa using lt_of_le_of_ne (le_of_not_gt hp) h
    have he : (fun z => conj (leadingModes (conj B) (conj A) 1 z)) =
        leadingModes A B 1 := by funext z; simp [leadingModes, add_comm]
    rw [← he]
    exact circleWinding_conj (positiveLinearCircle hh)

private theorem factoredCircle (c : ℂ) (hc : c ≠ 0) (xs : List (ℂ × ℂ))
    (hr : RegularFactors xs) : circleWinding (factoredForm c xs) 1 (factorTurns xs) := by
  induction xs with
  | nil =>
    refine ⟨fun _ => c.arg,continuousOn_const,fun _ _ => ⟨hc,?_⟩,by simp [factorTurns]⟩
    exact (Complex.norm_mul_exp_arg_mul_I c).symm
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    exact circleWinding_mul (linearCircle (hr (a,b) (by simp)))
      (ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)))

private theorem shiftedFactorNorms (s : ℝ) (v : ℂ × ℂ) :
    ‖(shiftFactor s v).1‖ = ‖v.1‖ * Real.exp (-s) ∧
    ‖(shiftFactor s v).2‖ = ‖v.2‖ * Real.exp s := by
  simp only [shiftFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), and_self]

private theorem shiftedFactorCompare (v : ℂ × ℂ) (h : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      ‖(shiftFactor s v).1‖ ≠ ‖(shiftFactor s v).2‖ ∧
      (‖(shiftFactor s v).2‖ < ‖(shiftFactor s v).1‖ ↔ ‖v.2‖ < ‖v.1‖) := by
  have hp : Continuous (fun s : ℝ => ‖v.1‖ * Real.exp (-s)) := by fun_prop
  have hm : Continuous (fun s : ℝ => ‖v.2‖ * Real.exp s) := by fun_prop
  rcases lt_trichotomy ‖v.2‖ ‖v.1‖ with lt | eq | gt
  · have he := (hm.continuousAt (x := 0)).eventually_lt
      (hp.continuousAt (x := 0)) (by simpa using lt)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
    rw [(shiftedFactorNorms s v).1,(shiftedFactorNorms s v).2]
    exact ⟨Ne.symm (ne_of_lt hs), iff_of_true hs lt⟩
  · have hv : 0 < ‖v.1‖ := by
      rcases h with ha | hb
      · exact norm_pos_iff.mpr ha
      · rw [← eq]; exact norm_pos_iff.mpr hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    have hx := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show -s < s by linarith)) hv
    rw [(shiftedFactorNorms s v).1,(shiftedFactorNorms s v).2,eq]
    exact ⟨hx.ne, iff_of_false (not_lt_of_gt hx) (lt_irrefl _)⟩
  · have he := (hp.continuousAt (x := 0)).eventually_lt
      (hm.continuousAt (x := 0)) (by simpa using gt)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
    rw [(shiftedFactorNorms s v).1,(shiftedFactorNorms s v).2]
    exact ⟨ne_of_lt hs, iff_of_false (not_lt_of_gt hs) (not_lt_of_gt gt)⟩

private theorem shiftedRegularTurns (xs : List (ℂ × ℂ))
    (hx : ∀ v ∈ xs, v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, RegularFactors (xs.map (shiftFactor s)) ∧
      factorTurns (xs.map (shiftFactor s)) = factorTurns xs := by
  induction xs with
  | nil => simp [RegularFactors]
  | cons v xs ih =>
    filter_upwards [shiftedFactorCompare v (hx v (by simp)),
      ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))] with s hs ht
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hs.1
      · exact ht.1 _ hu
    · rcases v with ⟨a,b⟩
      simp only [List.map_cons,shiftFactor,factorTurns] at hs ⊢
      simp only [ht.2, hs.2]

/-- On every sufficiently small upper shift, all real angular zeros are
bypassed and the winding equals the signed factor count with ties negative. -/
theorem eventually_angularWinding (c : ℂ) (hc : c ≠ 0) (xs : List (ℂ × ℂ))
    (hx : ∀ v ∈ xs, v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      angularWinding (fun t : ℝ => angularExtension c xs ((t:ℂ)+s*I)) (factorTurns xs) := by
  filter_upwards [shiftedRegularTurns xs hx] with s hs
  simp_rw [angularExtension_shift]
  rw [← hs.2]
  exact factoredCircle _ hc _ hs.1

theorem eventually_projective_angularWinding {e : ℕ} {q : Polynomial ℂ}
    (he : q.natDegree ≤ e) (hq : q ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ =>
      angularExtension q.leadingCoeff (projectiveFactors e q) ((t:ℂ)+s*I))
      (2 * (insideRoots q : ℤ) - e) := by
  rw [← projectiveFactors_turns he]
  apply eventually_angularWinding _ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  intro v hv
  rcases List.mem_append.mp hv with hi | hi
  · have hv' : v = (0,1) := List.eq_of_mem_replicate hi
    simp [hv']
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    simp

private theorem angularExtra (c θ : ℂ) (n : ℕ) (xs : List (ℂ × ℂ)) :
    angularExtension c (List.replicate n (0,1) ++ xs) θ =
      (exp (θ*I))⁻¹^n * angularExtension c xs θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, angularExtension, zero_mul, one_mul,
      zero_add, Complex.exp_neg, ih, pow_succ]
    ring

private theorem angularAffine (c θ : ℂ) (xs : List ℂ) :
    angularExtension c (xs.map (fun a => (1,-a))) θ =
      c * (exp (θ*I))⁻¹^xs.length * (xs.map (fun a => (exp (θ*I))^2-a)).prod := by
  have hm : (exp (θ*I))⁻¹ * (exp (θ*I))^2 = exp (θ*I) := by
    field_simp
    ring
  induction xs with
  | nil => simp [angularExtension]
  | cons a xs ih =>
    simp only [List.map_cons, angularExtension, one_mul, Complex.exp_neg, List.prod_cons, ih,
      List.length_cons, pow_succ]
    have h : exp (θ*I) + -a * (exp (θ*I))⁻¹ = (exp (θ*I))⁻¹ * ((exp (θ*I))^2-a) := by
      rw [mul_sub, hm]; ring
    rw [h]
    ring

/-- The entire angular extension is exactly the Laurent polynomial
`w^(-e) q(w²)` at `w = exp(iθ)`. -/
theorem angularExtension_projective_eq_laurent {e : ℕ} {q : Polynomial ℂ}
    (he : q.natDegree ≤ e) (θ : ℂ) :
    angularExtension q.leadingCoeff (projectiveFactors e q) θ =
      (exp (θ*I))⁻¹^e * q.eval ((exp (θ*I))^2) := by
  have hl : q.roots.toList.length = q.natDegree := by
    simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
  have ev : q.eval ((exp (θ*I))^2) = q.leadingCoeff *
      (q.roots.toList.map (fun a => (exp (θ*I))^2-a)).prod := by
    rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits q)]
    conv_lhs => rw [← Multiset.coe_toList q.roots]
    rfl
  simp only [projectiveFactors, angularExtra, angularAffine, hl, ev]
  have hn := pow_add (exp (θ*I))⁻¹ (e-q.natDegree) q.natDegree
  rw [Nat.sub_add_cancel he] at hn
  rw [hn]
  ring

/-- Circle version of the upper-shift formula, including forms with real
angular zeros at radius one. -/
theorem eventually_circleWinding_shifted_laurent {e : ℕ} {q : Polynomial ℂ}
    (he : q.natDegree ≤ e) (hq : q ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, circleWinding (fun w : ℂ => w⁻¹^e * q.eval (w^2))
      (Real.exp (-s)) (2 * (insideRoots q : ℤ) - e) := by
  filter_upwards [eventually_projective_angularWinding he hq] with s hs
  have h (t : ℝ) : exp (((t : ℂ) + s*I)*I) = circleMap 0 (Real.exp (-s)) t := by
    have heq : (((t:ℂ)+s*I)*I) = (t:ℂ)*I + (-s : ℝ) := by
      push_cast
      linear_combination (s : ℂ) * Complex.I_sq
    rw [heq, Complex.exp_add, ← Complex.ofReal_exp, circleMap_zero, mul_comm]
  simp_rw [angularExtension_projective_eq_laurent he, h] at hs
  exact hs

/-- The angular factor of the principal symbol of an admissible mixed
operator (up to a nonzero scalar). -/
def mixedAngularSymbol (c : ℂ) (bs : List ℂ) (w : ℂ) :=
  c * w⁻¹^bs.length * (bs.map (fun β => 1-β*w^2)).prod

private theorem symbolExtension (c θ : ℂ) (bs : List ℂ) :
    angularExtension c (bs.map (fun β => (-β,1))) θ = mixedAngularSymbol c bs (exp (θ*I)) := by
  have hm : (exp (θ*I))⁻¹ * (exp (θ*I))^2 = exp (θ*I) := by field_simp; ring
  induction bs with
  | nil => simp [angularExtension, mixedAngularSymbol]
  | cons b bs ih =>
    simp only [List.map_cons, angularExtension, one_mul, Complex.exp_neg, ih,
      mixedAngularSymbol, List.length_cons, List.prod_cons, pow_succ]
    have hb : -b*exp (θ*I) + (exp (θ*I))⁻¹ =
        (exp (θ*I))⁻¹ * (1-b*(exp (θ*I))^2) := by
      rw [mul_sub,mul_one,← mul_assoc, mul_comm _ b, mul_assoc, hm]
      ring
    rw [hb]
    ring

private theorem symbolTurns (bs : List ℂ) (hbs : ∀ b ∈ bs, ‖b‖ < 1) :
    factorTurns (bs.map (fun β => (-β,1))) = -(bs.length : ℤ) := by
  induction bs with
  | nil => simp [factorTurns]
  | cons b bs ih =>
    have hb := hbs b (by simp)
    simp [factorTurns, not_lt_of_gt hb, ih (fun β hβ => hbs _ (List.mem_cons_of_mem _ hβ))]

/-- The symbol has shifted winding minus the operator order. -/
theorem eventually_mixedAngularSymbol_winding (c : ℂ) (hc : c ≠ 0) (bs : List ℂ)
    (hbs : ∀ b ∈ bs, ‖b‖ < 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ =>
      mixedAngularSymbol c bs (exp (((t : ℂ)+s*I)*I))) (-(bs.length : ℤ)) := by
  rw [← symbolTurns bs hbs]
  simp_rw [← symbolExtension]
  apply eventually_angularWinding _ hc
  intro v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  simp

end MixedLoewner.Analytic
