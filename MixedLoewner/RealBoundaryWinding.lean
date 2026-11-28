import MixedLoewner.AngularComparison

/-! # Degenerate angular pairs with one identically zero component -/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic

private theorem BoundaryRemoval.unit_real {f : ℂ → ℂ} (R : BoundaryRemoval f)
    (h : ∀ t : ℝ, (f (t:ℂ)).im = 0) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    (R.unit (t:ℂ)).im = 0 := by
  classical
  have avoid : ∀ᶠ y in 𝓝 t, y ∉ R.zeros.erase t :=
    (R.zeros.erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.not_mem_erase _ _)
  have real : ∀ᶠ y : ℝ in 𝓝[>] t, (R.unit (y:ℂ)).im = 0 := by
    filter_upwards [avoid.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy ht'
    have notin : y ∉ R.zeros := fun hm => hy (Finset.mem_erase.mpr ⟨(show t<y from ht').ne',hm⟩)
    have n : R.realFactor y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx =>
      pow_ne_zero _ (sub_ne_zero.mpr (fun e => notin (e ▸ hx))))
    exact (mul_eq_zero.mp ((R.factor_re_im y).2.symm.trans (h y))).resolve_left n
  have cont : ContinuousAt (fun y : ℝ => (R.unit (y:ℂ)).im) t :=
    continuous_im.continuousAt.comp ((R.regular t ht).continuousAt.comp continuous_ofReal.continuousAt)
  exact tendsto_nhds_unique_of_eventuallyEq (cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t)))
    tendsto_const_nhds real

/-- For a real analytic boundary field the displaced winding is minus half
the total order of its real zeros. -/
theorem PeriodPair.real_only {G : ℝ → ℝ} (p : PeriodPair G 0) {k : ℤ}
    (w : p.Winds k) (h0 : G 0 ≠ 0) (hb : G (2*π) ≠ 0) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t=0) ∧
      2*k = -(∑ x ∈ X, ((scalarData G x).1:ℤ)) := by
  have re0 : (p.field 0).re ≠ 0 := by simpa [←p.realPart] using h0
  have reb : (p.field ((2*π:ℝ):ℂ)).re ≠ 0 := by rwa [p.realPart]
  obtain ⟨R⟩ := exists_boundary_removal p.regular (fun e => re0 (by rw [e]; rfl)) (fun e => reb (by rw [e]; rfl))
  have real (t : ℝ) : (p.field (t:ℂ)).im = 0 := p.imagPart t
  have unitNon (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : (R.unit (t:ℂ)).re ≠ 0 := fun e =>
    R.nonzero t ht (Complex.ext (by simpa using e) (by simpa using R.unit_real real ht))
  obtain ⟨S,memS,eq⟩ := R.displaced_winding re0 reb w
  have empty : S=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun t h =>
    unitNon t (Ioo_subset_Icc_self ((memS t).mp h).1) ((memS t).mp h).2)
  rw [empty,Finset.sum_empty,sub_zero] at eq
  refine ⟨R.zeros,fun t => ?_,?_⟩
  · rw [R.mem_zeros]
    exact and_congr_right fun _ => ⟨fun e => (p.realPart t).symm.trans (by rw [e]; rfl),
      fun e => Complex.ext ((p.realPart t).trans (by simpa using e)) (by simpa using real t)⟩
  · rw [eq]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have seg := Ioo_subset_Icc_self ((R.mem_zeros x).mp hx).1
    have hu : AnalyticAt ℝ (fun y : ℝ => (R.unit (y:ℂ)).re) x :=
      (Complex.reCLM.analyticAt _).comp
        (((R.regular x seg).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _))
    let b : ScalarJet (fun y : ℝ => (R.unit (y:ℂ)).re) x :=
      ⟨0,_,hu,unitNon x seg,Eventually.of_forall (fun _ => by simp)⟩
    have he : (fun y : ℝ => R.realFactor y * (R.unit (y:ℂ)).re) = G :=
      funext fun y => (R.factor_re_im y).1.symm.trans (p.realPart y)
    have data := (((R.factorJet x).mul b).congr he).data
    rw [data]
    simp [ScalarJet.congr,ScalarJet.mul,b,BoundaryRemoval.factorJet,BoundaryRemoval.factorOrder,hx]

/-- The quarter-turn removes an identically zero real component. -/
def PeriodPair.rotate {F G : ℝ → ℝ} (p : PeriodPair F G) : PeriodPair G (-F) where
  field z := -I * p.field z
  regular t ht := analyticAt_const.mul (p.regular t ht)
  realPart t := by simp [Complex.mul_re,p.imagPart]
  imagPart t := by simp [Complex.mul_im,p.realPart]
  closed := p.closed.mono (fun _ h => congrArg (fun z => -I*z) h)

theorem PeriodPair.rotate_winds {F G : ℝ → ℝ} (p : PeriodPair F G) {k : ℤ} (w : p.Winds k) :
    p.rotate.Winds k := w.mono fun _ h => angularWinding_const_mul (neg_ne_zero.mpr I_ne_zero) h

theorem PeriodPair.imag_only {G : ℝ → ℝ} (p : PeriodPair 0 G) {k : ℤ}
    (w : p.Winds k) (h0 : G 0 ≠ 0) (hb : G (2*π) ≠ 0) :
    ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ G t=0) ∧
      2*k = -(∑ x ∈ X, ((scalarData G x).1:ℤ)) := by
  let q : PeriodPair G 0 := { p.rotate with imagPart := fun t => by simpa using p.rotate.imagPart t }
  exact q.real_only (p.rotate_winds w) h0 hb

end MixedLoewner.Crossings
