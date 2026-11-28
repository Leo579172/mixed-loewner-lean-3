import MixedLoewner.PaperFirstAbsorption
import MixedLoewner.PaperFirstAbsent
import MixedLoewner.ManuscriptConsecutiveFits

/-! # The measured cutoff-zero to cutoff-one initialization -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings RamifiedTrace

/-- The initial primitive branch of Section 4 on an arbitrary chosen pair
of cutoffs. The constant in F2 and the complete next input polynomial are
recovered from that very pair, including when its difference vanishes. -/
theorem CutoffFit.first_primitive_of_pair {D : MeasuredChart} {d L₀ L₁ : ℕ}
    {v w : Fin d→ℝ} {U : ℂ→ℝ} {sg₀ sg₁ : Bool}
    (I : CutoffFit v w U D 0 L₀ sg₀) (J : CutoffFit v w U D 1 L₁ sg₁)
    (hd : 0<d) (hp : D.P.e<D.p) (tan : ∀ j≤D.P.e,D.b j=0)
    (admissible : D.P.e*(d-1)≤D.K)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (norm : ∑ i,w i=1)
    (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (later : D.K+(D.p-D.P.e)≤I.weight)
    (tie : D.K+(D.p-D.P.e)=I.weight → I.polynomial.natDegree=0) :
    let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
    let G := D.firstPaperPrimitive α I.polynomial (D.K+(D.p-D.P.e)) I.weight
    0<α ∧ G.derivative=C α*D.face ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY v w U) t=
      1+∑ a∈G.roots.toFinset,((D.child a).measure (characteristicY v w U) t-1)) ∧
    ∃ (F₁ : ℝ[X]) (N : ℝ×ℝ→ℝ), G=C α*(derivative^[d-1]) F₁ ∧
      ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F₁.eval a ∧
        Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v J.waves) N := by
  let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
  let δ := D.p-D.P.e
  let G := D.firstPaperPrimitive α I.polynomial (D.K+δ) I.weight
  have cen := D.centerHeight_baseHeight tan
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0,characteristicY v w (kernel v J.waves) (D.chart (t,0))=0 :=
    J.companionJets 0 (by decide)
  have jets := I.jets
  simp only [Nat.sub_zero] at jets
  have row := D.first_row_of_matched_waves hd hp tan v w norm U hU proj I.waves I.amplitudes
    I.analytic I.shape jets I.measured later tie
  have pos : 0<α := div_pos (by exact_mod_cast (show 0<D.K+D.p by have := D.positive; omega))
    (by exact_mod_cast D.P.positive)
  have data : ∃ (F₁ : ℝ[X]) (N : ℝ×ℝ→ℝ), ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F₁.eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v J.waves) N ∧
      α*iteratedDeriv (d-1) (fun u=>N (0,u)) a=G.eval a := by
    rcases consecutive_cutoff_fit_pair (⟨0,hd⟩ : Fin d) hv hw hU tan I J with absent|active
    · exact (D.first_primitive_of_absent_mode hd hp tan v w norm U hU proj I.waves J.waves I.amplitudes
        I.analytic I.shape jets I.measured later tie absent hz).2.2
    · obtain ⟨M⟩ := active
      have scale : D.p=D.P.e+δ := (Nat.add_sub_of_le hp.le).symm
      have aux : 2*d-1=(d-1)+d := by omega
      have weight : D.K+d*D.P.e=D.P.e*(2*d-1)+(D.K-D.P.e*(d-1)) := by
        rw [aux,Nat.mul_add,Nat.mul_comm d D.P.e]; omega
      have reg (F : CutoffFit v w U D 0 L₀ sg₀) := old_chart_regular D.P.positive hp v w
        D.baseHeight_analytic 0 F.waves F.amplitudes F.analytic F.shape hU
      have regj := old_chart_regular D.P.positive hp v w
        D.baseHeight_analytic 0 J.waves J.amplitudes J.analytic J.shape hU
      have regi := reg I
      simp only [cen] at regi regj
      have pull : Tendsto (fun t : ℝ=>(t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      have eq : ∀ᶠ t : ℝ in 𝓝[>] 0, characteristicY v w (kernel v I.waves) (D.chart (t,0))=
          characteristicY v w (kernel v (fun i x=>I.waves i x-J.waves i x)) (D.chart (t,0)) := by
        filter_upwards [pull.eventually regi,pull.eventually regj,hz,self_mem_nhdsWithin] with t ai aj z0 ht
        exact rank_zero_center_identity v w I.waves J.waves (ai ht).2.1 (aj ht).2.1 z0
      exact (D.first_primitive_of_actual_cutoff hd (Nat.sub_pos_of_lt hp) scale le_rfl weight tan v w hv hw
        norm U hU proj I.waves J.waves I.amplitudes I.analytic I.shape jets I.measured later tie M eq).2.2
  obtain ⟨F₁,N,all⟩ := data
  refine ⟨pos,row.1,?_,F₁,N,?_,fun a=>⟨(all a).1,(all a).2.1,(all a).2.2.1⟩⟩
  · filter_upwards [row.2.2] with t ht
    simpa only [measure_child] using ht
  · have boundary : (fun a : ℝ=>N (0,a))=F₁.eval := funext (fun a=>(all a).2.1)
    apply Polynomial.funext
    intro a
    have read := (all a).2.2.2
    rw [boundary,iterated_polynomial_eval] at read
    simpa only [eval_mul,eval_C] using read.symm

end MixedLoewner.PuiseuxSheets.MeasuredChart
