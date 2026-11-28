import MixedLoewner.PaperMeasuredRawFit
import MixedLoewner.ManuscriptCutoffModes

/-! # The first-primitive fit when the rank-zero wave is absent -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings RamifiedTrace

/-- When the first two cutoffs agree as physical wave germs, the measured
first primitive has constant zero. The actual next residual realizes that
primitive on every slope. It also covers a completely vanishing companion
by taking its boundary polynomial zero. -/
theorem first_primitive_of_absent_mode (D : MeasuredChart) {d k m : ℕ}
    (hd : 0<d) (hp : D.P.e<D.p) (tan : ∀ j≤D.P.e,D.b j=0)
    (v w : Fin d→ℝ) (norm : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ ψ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hA : ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
      Carries D.B D.P.e D.p m u (characteristicY v w (kernel v φ)) A)
    (later : D.K+(D.p-D.P.e)≤m) (tie : D.K+(D.p-D.P.e)=m → Q.natDegree=0)
    (absent : ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i)
    (cutoff : ∀ᶠ t : ℝ in 𝓝[>] 0, characteristicY v w (kernel v ψ) (D.chart (t,0))=0) :
    let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
    let G := D.firstPaperPrimitive α Q (D.K+(D.p-D.P.e)) m
    G=C α*zeroPrimitive D.face ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY v w U) t=
      1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p (characteristicY v w U) t a-1)) ∧
    ∃ (F₁ : ℝ[X]) (N : ℝ×ℝ→ℝ), ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F₁.eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v ψ) N ∧
      α*iteratedDeriv (d-1) (fun u=>N (0,u)) a=G.eval a := by
  let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
  let n := D.K+(D.p-D.P.e)
  let G := D.firstPaperPrimitive α Q n m
  have cen := D.centerHeight_baseHeight tan
  have germs (a : ℝ) := fine_chart_wave_germ D.P.positive hp v w D.baseHeight_analytic φ ψ absent a
  simp only [cen] at germs
  have row := D.first_row_of_matched_waves hd hp tan v w norm U hU proj φ V hV shape jets hA later tie
  let line (t : ℝ) := (t,(0:ℝ))
  have ct : ContinuousAt line 0 := continuousAt_id.prodMk continuousAt_const
  have pull : Tendsto line (𝓝[>] 0) (𝓝 (0,0)) := ct.tendsto.mono_left nhdsWithin_le_nhds
  have rep : ∀ᶠ t : ℝ in 𝓝[>] 0,A (line t)=0 := by
    filter_upwards [pull.eventually (hA 0).2.2,pull.eventually (germs 0),cutoff,self_mem_nhdsWithin] with t ha eq hz ht
    have van := (ha ht).symm.trans ((eq ht).2.trans hz)
    exact (mul_eq_zero.mp van).resolve_left (pow_ne_zero _ (ne_of_gt ht))
  have q0 : Q.eval 0=0 := (hA 0).2.1.symm.trans (tendsto_nhds_unique_of_eventuallyEq
    (((hA 0).1.continuousAt.comp (f:=line) ct).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    tendsto_const_nhds rep)
  have pinned : G=C α*zeroPrimitive D.face := by
    by_cases eq : n=m
    · have zero : Q=0 := by
        rw [eq_C_of_natDegree_eq_zero (tie eq)]
        rw [coeff_zero_eq_eval_zero,q0,map_zero]
      simp [G,firstPaperPrimitive,eq,zero]
    · simp [G,firstPaperPrimitive,eq]
  obtain ⟨N,hN⟩ := D.raw_input_on_measured_chart hp tan v U hU proj φ V hV shape jets
  have n0 : (fun a : ℝ=>N (0,a))=((zeroPrimitive^[d]) D.face).eval := funext (fun a=>(hN a).2.1)
  have id := derivative_iterate_zeroPrimitive (d-1) 1 D.face
  rw [show 1+(d-1)=d by omega,Function.iterate_one] at id
  refine ⟨pinned,row.2.2,zeroPrimitive^[d] D.face,N,fun a=>⟨(hN a).1,(hN a).2.1,?_,?_⟩⟩
  · filter_upwards [(hN a).2.2,germs a] with z old eq ht
    simpa only [Pi.sub_apply,(eq ht).1] using old ht
  · change α*iteratedDeriv (d-1) (fun u=>N (0,u)) a=G.eval a
    rw [n0,iterated_polynomial_eval,id,pinned,eval_mul,eval_C]

end MixedLoewner.PuiseuxSheets.MeasuredChart
