import MixedLoewner.TerminalKernelJets

/-! # Translation of differential rows and their actual analytic kernels

These identities move every local construction at the origin to an arbitrary
zero center. Translation preserves the full analytic solution space, not
just its jets, by an explicit linear equivalence with inverse translation.
-/
noncomputable section
namespace MixedLoewner.AngularSubresultant
open Set Finset

/-- The actual function in the translated coordinate. -/
abbrev translateInput (center : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => f (x + center)

/-- Coefficients in the local coordinate `x = t - center`. -/
def translateRow (center : ℝ) (A : Row) : Row :=
  fun j x => A j (x + center)

@[simp] theorem translateRow_zero (A : Row) : translateRow 0 A = A := by
  funext j x
  simp [translateRow]

@[simp] theorem translateRow_add (s t : ℝ) (A : Row) :
    translateRow s (translateRow t A) = translateRow (s + t) A := by
  funext j x
  simp [translateRow, add_assoc]

/-- Translation covariance is unconditional, since iterated total derivatives
commute with translation even when differentiability is not postulated. -/
theorem applyRow_translate (k : ℕ) (A : Row) (f : ℝ → ℝ) (t : ℝ) :
    applyRow k (translateRow t A) (fun x => f (x + t)) =
      fun x => applyRow k A f (x + t) := by
  funext x
  simp only [applyRow, iteratedDeriv_comp_add_const, translateRow]

theorem translateRow_regularAt {A : Row} {t x : ℝ}
    (hA : RegularAt A (x + t)) : RegularAt (translateRow t A) x := by
  intro j
  exact (hA j).comp_of_eq (analyticAt_id.add analyticAt_const) rfl

theorem translateRow_regularAt_zero {A : Row} {t : ℝ}
    (hA : RegularAt A t) : RegularAt (translateRow t A) 0 := by
  apply translateRow_regularAt
  simpa only [zero_add] using hA

theorem translateRow_bounded {A : Row} {k : ℕ} (hA : Bounded A k) (t : ℝ) :
    Bounded (translateRow t A) k := by
  intro j hj
  funext x
  change A j (x + t) = 0
  rw [hA j hj]
  rfl

theorem translateRow_monic {A : Row} (hA : A 0 = 1) (t : ℝ) :
    translateRow t A 0 = 1 := by
  funext x
  change A 0 (x + t) = 1
  rw [hA]
  rfl

theorem translateRow_monic_zero {A : Row} {t : ℝ} (hA : A 0 t = 1) :
    translateRow t A 0 0 = 1 := by simpa only [translateRow, zero_add] using hA

/-- Translation of an actual global analytic solution. -/
def translateKernel (k : ℕ) (A : Row) (t : ℝ) (f : analyticKernel k A) :
    analyticKernel k (translateRow t A) :=
  ⟨fun x => f.val (x + t),
    (fun x => (f.property.1 (x + t)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl),
    by rw [applyRow_translate]; funext x; exact congrFun f.property.2 (x + t)⟩

/-- Translation and its inverse identify the entire analytic kernels. -/
def analyticKernelTranslationEquiv (k : ℕ) (A : Row) (t : ℝ) :
    analyticKernel k A ≃ₗ[ℝ] analyticKernel k (translateRow t A) where
  toFun := translateKernel k A t
  invFun f := ⟨fun x => f.val (x + -t),
    (fun x => (f.property.1 (x + -t)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl),
    by
      have h := (translateKernel k (translateRow t A) (-t) f).property.2
      change applyRow k (translateRow (-t) (translateRow t A))
        (fun x => f.val (x + -t)) = 0 at h
      simpa only [translateRow_add, neg_add_cancel, translateRow_zero] using h⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (x + -t + t) = f.val x
    simp [add_assoc]
  right_inv f := by
    apply Subtype.ext
    funext x
    change f.val (x + t + -t) = f.val x
    simp [add_assoc]
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; rfl

theorem analyticKernel_translate_finrank (k : ℕ) (A : Row) (t : ℝ) :
    Module.finrank ℝ (analyticKernel k (translateRow t A)) =
      Module.finrank ℝ (analyticKernel k A) :=
  (analyticKernelTranslationEquiv k A t).finrank_eq.symm

/-- Finite real-root data transports from a local coordinate to its actual
center, with cardinality and simple derivatives unchanged. -/
theorem translate_simple_root_set (f : ℝ → ℝ) (t r : ℝ) (Z : Finset ℝ)
    (hZ : ∀ x, x ∈ Z ↔ x ∈ Icc (-r) r ∧ f (x + t) = 0)
    (simple : ∀ x ∈ Z, deriv (fun y => f (y + t)) x ≠ 0) :
    ∃ S : Finset ℝ, S.card = Z.card ∧
      (∀ x, x ∈ S ↔ x ∈ Icc (t - r) (t + r) ∧ f x = 0) ∧
      ∀ x ∈ S, deriv f x ≠ 0 := by
  classical
  let S := Z.image (fun x => x + t)
  refine ⟨S, Finset.card_image_of_injective _ (add_left_injective t), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hin, hz⟩ := (hZ u).mp hu
      exact ⟨⟨by linarith [hin.1], by linarith [hin.2]⟩, hz⟩
    · intro hx
      apply Finset.mem_image.mpr
      refine ⟨x - t, (hZ _).mpr ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ?_⟩, by ring⟩
      simpa using hx.2
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    simpa only [deriv_comp_add_const] using simple u hu

/-- Every initial input jet is the corresponding physical jet at the center. -/
@[simp] theorem translateInput_initial_jet (n : ℕ) (f : ℝ→ℝ) (t : ℝ) :
    iteratedDeriv n (translateInput t f) 0=iteratedDeriv n f t := by
  change iteratedDeriv n (fun x=>f (x+t)) 0=iteratedDeriv n f t
  rw [iteratedDeriv_comp_add_const]
  simp only [zero_add]

/-- The same identity holds for every actual output jet. -/
@[simp] theorem translateRow_initial_output_jet (n k : ℕ) (A : Row) (f : ℝ→ℝ) (t : ℝ) :
    iteratedDeriv n (applyRow k (translateRow t A) (translateInput t f)) 0=
      iteratedDeriv n (applyRow k A f) t := by
  change iteratedDeriv n (applyRow k (translateRow t A) (fun x=>f (x+t))) 0=_
  rw [applyRow_translate,iteratedDeriv_comp_add_const]
  simp only [zero_add]

theorem translateInput_analytic {f : ℝ→ℝ} (hf : ∀x,AnalyticAt ℝ f x) (t x : ℝ) :
    AnalyticAt ℝ (translateInput t f) x :=
  (hf (x+t)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl

end MixedLoewner.AngularSubresultant
