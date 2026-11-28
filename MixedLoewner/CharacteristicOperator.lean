import MixedLoewner.SymbolEvaluation
import MixedLoewner.NormalizedMixedOperator
import MixedLoewner.HolomorphicIndex
import MixedLoewner.HarmonicGerm

/-! # The characteristic pair of the actual mixed differential operator

At every point of real analyticity the real and imaginary parts of the
normalized mixed derivative agree with the two real constant-coefficient
operators furnished by the characteristic decomposition of its symbol. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

/-- The two recursively computed symbols evaluate to the components of the
product of the actual normalized complex differential operators. -/
theorem normalizedMixed_evaluate (l : List ℂ) {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    (normalizedMixed l (Analytic.asComplex F) z).re = evaluateSymbol l.length (symbolParts l).1 F z ∧
    (normalizedMixed l (Analytic.asComplex F) z).im = evaluateSymbol l.length (symbolParts l).2 F z := by
  induction l generalizing z with
  | nil => simp [normalizedMixed,Analytic.asComplex,symbolParts,evaluateSymbol,directions]
  | cons a l ih =>
    let f := normalizedMixed l (Analytic.asComplex F)
    let A := (symbolParts l).1
    let B := (symbolParts l).2
    have hdf := (normalizedMixed_analyticAt (f:=Analytic.asComplex F)
      ((ofRealCLM.analyticAt _).comp hf) l).differentiableAt
    have heA : (fun w => (f w).re) =ᶠ[𝓝 z] evaluateSymbol l.length A F :=
      hf.eventually_analyticAt.mono fun _ h => (ih h).1
    have heB : (fun w => (f w).im) =ᶠ[𝓝 z] evaluateSymbol l.length B F :=
      hf.eventually_analyticAt.mono fun _ h => (ih h).2
    have dre (v : ℂ) : (fderiv ℝ f z v).re = fderiv ℝ (evaluateSymbol l.length A F) z v := by
      rw [← heA.fderiv_eq]
      have h : fderiv ℝ (fun w => (f w).re) z = reCLM.comp (fderiv ℝ f z) :=
        (reCLM.hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
      rw [h]; rfl
    have dim (v : ℂ) : (fderiv ℝ f z v).im = fderiv ℝ (evaluateSymbol l.length B F) z v := by
      rw [← heB.fderiv_eq]
      have h : fderiv ℝ (fun w => (f w).im) z = imCLM.comp (fderiv ℝ f z) :=
        (imCLM.hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
      rw [h]; rfl
    have hA : A.degree ≤ l.length := (symbol_parts_degrees l).2.1.le
    have hB : B.degree ≤ l.length := (symbol_parts_degrees l).2.2.le
    change (fderiv ℝ f z I + a*fderiv ℝ f z 1).re =
        evaluateSymbol (l.length+1) ((X+C a.re)*A-C a.im*B) F z ∧
      (fderiv ℝ f z I + a*fderiv ℝ f z 1).im =
        evaluateSymbol (l.length+1) (C a.im*A+(X+C a.re)*B) F z
    simp only [add_mul, evaluate_sub,evaluate_add,evaluate_C_mul,evaluate_X _ _ hf,
      evaluate_raise _ _ hf hA,evaluate_raise _ _ hf hB,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,dre,dim]
    constructor <;> ring

private def linearFactors (cs : List ℝ) : ℝ[X] := (cs.map fun c => X-C c).prod

private theorem linearFactors_degree (cs : List ℝ) : (linearFactors cs).degree = cs.length := by
  induction cs with
  | nil => simp [linearFactors]
  | cons c cs ih =>
    change ((X-C c)*linearFactors cs).degree = _
    rw [degree_mul,degree_X_sub_C,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

private theorem evaluate_linearFactors (cs : List ℝ) {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    evaluateSymbol cs.length (linearFactors cs) F z = directions (cs.map transDirection) F z := by
  induction cs generalizing z with
  | nil => simp [linearFactors,evaluateSymbol,directions]
  | cons c cs ih =>
    let P := linearFactors cs
    have hP : P.degree ≤ cs.length := (linearFactors_degree cs).le
    have he : evaluateSymbol cs.length P F =ᶠ[𝓝 z] directions (cs.map transDirection) F :=
      hf.eventually_analyticAt.mono fun _ h => ih h
    change evaluateSymbol (cs.length+1) ((X-C c)*P) F z =
      fderiv ℝ (directions (cs.map transDirection) F) z (transDirection c)
    have hv : transDirection c = -c • (1:ℂ) + I := by simp [transDirection,Complex.real_smul]
    rw [sub_mul,evaluate_sub,evaluate_X _ _ hf,evaluate_C_mul,evaluate_raise _ _ hf hP,he.fderiv_eq,hv]
    simp only [map_add,map_smul,smul_eq_mul]
    ring

/-- Evaluate the nodal polynomial as the product of the real characteristic
directional derivatives, in the same ordering as the characteristic operators. -/
theorem evaluate_nodal {d : ℕ} (c : Fin d → ℝ) (s : Finset (Fin d)) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) : evaluateSymbol s.card (Lagrange.nodal s c) F z =
      directions (s.toList.map fun i => transDirection (c i)) F z := by
  simpa only [List.length_map,Finset.length_toList,linearFactors,List.map_map,
    Finset.prod_map_toList,Function.comp_apply,Lagrange.nodal_eq] using evaluate_linearFactors (s.toList.map c) hf

private theorem evaluate_cofactor {d : ℕ} (c : Fin d → ℝ) (i : Fin d) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) : evaluateSymbol d (Lagrange.nodal (Finset.univ.erase i) c) F z =
      directions (1::(Finset.univ.erase i).toList.map fun j => transDirection (c j)) F z := by
  let s := Finset.univ.erase i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hlen : s.card+1 = d := by simp [s,Finset.card_erase_of_mem (Finset.mem_univ i)]; omega
  have he : evaluateSymbol s.card (Lagrange.nodal s c) F =ᶠ[𝓝 z]
      directions (s.toList.map fun j => transDirection (c j)) F :=
    hf.eventually_analyticAt.mono fun _ h => evaluate_nodal c s h
  change evaluateSymbol d (Lagrange.nodal s c) F z = _
  apply (congrArg (fun k => evaluateSymbol k (Lagrange.nodal s c) F z) hlen.symm).trans
  rw [evaluate_raise _ _ hf Lagrange.degree_nodal.le, he.fderiv_eq]
  rfl

/-- Operator-level characteristic decomposition, valid for every analytic
real input germ and without any restrictions on its zeros or branches. -/
theorem CharacteristicData.normalized_operator {d : ℕ} {α : Fin d → ℂ}
    (D : CharacteristicData α) {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    (normalizedMixed (List.ofFn α) (Analytic.asComplex F) z).re = characteristicH D.c F z ∧
    (normalizedMixed (List.ofFn α) (Analytic.asComplex F) z).im = D.scale * characteristicY D.c D.w F z := by
  obtain ⟨hr,hi⟩ := normalizedMixed_evaluate (List.ofFn α) hf
  simp only [List.length_ofFn, D.real_eq, D.imag_eq] at hr hi
  constructor
  · apply hr.trans
    simpa only [Finset.card_univ,Fintype.card_fin] using evaluate_nodal D.c Finset.univ hf
  · rw [hi,evaluate_finset_sum,characteristicY,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [evaluate_C_mul,evaluate_cofactor _ _ hf,mul_assoc]
    rfl

/-- The original Wirtinger mixed product agrees pointwise with a nonzero
constant multiple of the characteristic pair for every real analytic germ. -/
theorem CharacteristicData.mixed_operator {d : ℕ} (β : Fin d → ℂ) (hb : ∀ i, ‖β i‖ < 1)
    (D : CharacteristicData (fun i => cayley (β i))) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) : Analytic.mixed (List.ofFn β) (Analytic.asComplex F) z =
      ((List.ofFn β).map prefactor).prod *
        ((characteristicH D.c F z : ℂ) + (D.scale * characteristicY D.c D.w F z : ℝ) * I) := by
  have hbs : ∀ a ∈ List.ofFn β, ‖a‖ < 1 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hb i
  rw [mixed_eq_normalizedMixed _ hbs, List.map_ofFn]
  apply congrArg (_ * ·)
  obtain ⟨hr,hi⟩ := D.normalized_operator hf
  apply Complex.ext <;> simpa using (by assumption)

/-- The complex field with the actual characteristic real and imaginary weights. -/
def CharacteristicData.field {d : ℕ} {α : Fin d → ℂ} (D : CharacteristicData α)
    (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  (characteristicH D.c F z : ℂ) + (D.scale * characteristicY D.c D.w F z : ℝ) * I

/-- Any nonempty admissible list yields one characteristic pair. The same pair
and the same scalar work for every real analytic input and every basepoint. -/
theorem mixed_characteristic_germ (bs : List ℂ) (hne : bs ≠ []) (hb : ∀ a ∈ bs, ‖a‖ < 1) :
    ∃ D : CharacteristicData (fun i => cayley (bs.get i)),
      (bs.map prefactor).prod ≠ 0 ∧ ∀ (F : ℂ → ℝ) (z : ℂ), AnalyticAt ℝ F z →
      Analytic.mixed bs (Analytic.asComplex F) =ᶠ[𝓝 z] fun w => (bs.map prefactor).prod * D.field F w := by
  have hb' (i : Fin bs.length) : ‖bs.get i‖ < 1 := hb _ (List.get_mem _ _)
  obtain ⟨D⟩ := mixed_characteristic_data (List.length_pos_iff.mpr hne) bs.get hb'
  refine ⟨D,prefactor_prod_ne bs hb,fun F z hf => ?_⟩
  filter_upwards [hf.eventually_analyticAt] with w hw
  simpa only [List.ofFn_get, CharacteristicData.field] using D.mixed_operator bs.get hb' hw

/-- At an isolated zero, the actual mixed field and the weighted characteristic
pair have precisely the same local indices, for an arbitrary admissible list. -/
theorem mixed_characteristic_index (bs : List ℂ) (hne : bs ≠ []) (hb : ∀ a ∈ bs, ‖a‖ < 1) :
    ∃ D : CharacteristicData (fun i => cayley (bs.get i)), ∀ (F : ℂ → ℝ), AnalyticAt ℝ F 0 →
      (Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex F)) ↔ Analytic.IsolatedZero (D.field F)) ∧
      ∀ k : ℤ, Analytic.HasLocalIndex (Analytic.mixed bs (Analytic.asComplex F)) k ↔
        Analytic.HasLocalIndex (D.field F) k := by
  obtain ⟨D,hC,he⟩ := mixed_characteristic_germ bs hne hb
  refine ⟨D,fun F hf => ?_⟩
  let C := (bs.map prefactor).prod
  have hc : C ≠ 0 := hC
  constructor
  · rw [Analytic.isolatedZero_congr_germ (he F 0 hf)]
    simpa [C] using (Analytic.isolatedZero_of_twist_scaled (h:=D.field F) (a:=0) (by simp) hc)
  · intro k
    rw [Analytic.localIndex_congr_germ (he F 0 hf)]
    constructor
    · intro h
      change Analytic.HasLocalIndex (fun z => C * D.field F z) k at h
      simpa only [← mul_assoc,inv_mul_cancel₀ hc,one_mul] using
        Analytic.hasLocalIndex_const_mul (inv_ne_zero hc) h
    · exact Analytic.hasLocalIndex_const_mul hc

end MixedLoewner.Characteristic
