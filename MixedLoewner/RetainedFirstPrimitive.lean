import MixedLoewner.LowRankAbsorption
import MixedLoewner.PaperFirstAbsorption
import MixedLoewner.RetainedConsecutiveFits
import MixedLoewner.PaperFirstAbsent

/-! # First primitive from the actual retained cutoff pair

At rank zero the low-rank multiplier is exactly the first input exponent.
This identifies the integration constant using the same physical pair of
cutoffs as the crossing comparison.
-/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Moments

theorem inputMultiplier_lowRank_rank_zero {d L : ℕ} (dim : L+0+1=d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (norm : ∑ i,w i=1) (E : ℝ) (bound : ((d+0:ℕ):ℝ)≤E) :
    inputMultiplier_lowRank (L:=L) (r:=0) dim v w hv hw E bound = E-L := by
  have spec := (PureMode.pureIndicialMode_lowRank (L:=L) (r:=0) dim v w hv hw E 0 bound).choose_spec
  have one := eq_one_of_monic_natDegree_zero spec.1 spec.2.1
  unfold inputMultiplier_lowRank
  dsimp only
  rw [one]
  simp [weightedPair,norm,fallingFactor]


end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings RamifiedTrace

theorem first_primitive_of_actual_cutoff_lowRank (D : MeasuredChart) {d k h δ m : ℕ}
    (hd : 0<d) (hδ : 0<δ) (scale : D.p=D.P.e+δ)
    (hk : D.P.e*(d)≤k) (weight : D.K+d*D.P.e=k+h)
    (tan : ∀ j≤D.P.e,D.b j=0) (v w : Fin d→ℝ) (hv : Function.Injective v)
    (hw : ∀ i,0<w i) (norm : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ ψ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hA : ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
      Carries D.B D.P.e D.p m u (characteristicY v w (kernel v φ)) A)
    (later : D.K+δ≤m) (tie : D.K+δ=m → Q.natDegree=0)
    (M : LowRankPhysicalRankPair (⟨0,hd⟩ : Fin d) D.P.e k v w hv hw D.baseHeight (fun i x=>φ i x-ψ i x))
    (centerEq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      characteristicY v w (kernel v φ) (D.chart (t,0))=
      characteristicY v w (kernel v (fun i x=>φ i x-ψ i x)) (D.chart (t,0))) :
    let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
    let G := D.firstPaperPrimitive α Q (D.K+δ) m
    G.derivative=C α*D.face ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY v w U) t=
      1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p (characteristicY v w U) t a-1)) ∧
    ∃ (F₁ : ℝ[X]) (N : ℝ×ℝ→ℝ), ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F₁.eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v ψ) N ∧
      α*iteratedDeriv (d-1) (fun u=>N (0,u)) a=G.eval a := by
  let r : Fin d := ⟨0,hd⟩
  let α := ((D.K+D.p:ℕ):ℝ)/D.P.e
  let n := D.K+δ
  let ord := k+M.order-D.P.e*d
  have he := D.P.positive
  have de : D.p-D.P.e=δ := by omega
  have hp : D.P.e<D.p := by omega
  have cen := D.centerHeight_baseHeight tan
  have hk₀ : D.P.e*d≤k := hk
  have balance : D.K+D.P.e*d=k+h := by rwa [Nat.mul_comm D.P.e d]
  have scaleW : D.K+d*D.p=k+h+d*δ := by rw [scale,Nat.mul_add,←Nat.add_assoc,weight]
  obtain ⟨F,hF⟩ := D.raw_input_on_measured_chart hp tan v U hU proj φ V hV shape jets
  have row := D.first_row_of_matched_waves hd hp tan v w norm U hU proj φ V hV shape jets hA
    (by rwa [de]) (by rwa [de])
  simp only [de] at row
  obtain ⟨_,C₀,charts⟩ := M.charts δ hδ
  have pull : Tendsto (fun t : ℝ=>(t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have cp := (charts 0).2.2.2
  have cmp : ∀ᶠ t : ℝ in 𝓝[>] 0,t^m*A (t,0)=t^ord*C₀ (t,0) := by
    have car := cp.2.2
    simp only [cen,←scale,zero_mul,mul_zero,Nat.add_zero] at car
    filter_upwards [pull.eventually (hA 0).2.2,pull.eventually car,centerEq,self_mem_nhdsWithin] with t ha hc eq pos
    exact (ha pos).symm.trans (eq.trans (hc pos))
  have cb : C₀ (0,0)=M.companionCoeff := by simpa using cp.2.1
  have along : ContinuousAt (fun t : ℝ=>(t,(0:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
  have acon : ContinuousAt (fun t : ℝ=>A (t,0)) 0 := (hA 0).1.continuousAt.comp (f:=fun t : ℝ=>(t,(0:ℝ))) along
  have ccon : ContinuousAt (fun t : ℝ=>C₀ (t,0)) 0 := cp.1.continuousAt.comp (f:=fun t : ℝ=>(t,(0:ℝ))) along
  obtain ⟨m_le,at0⟩ := rank_zero_height_comparison acon ccon (by change C₀ (0,0)≠0; rw [cb]; exact M.companion_ne) cmp
  simp only [(hA 0).2.1,cb] at at0
  have pure : h+(r.val+1)*δ≤M.order := by dsimp [r]; simp only [zero_add,one_mul]; dsimp [ord] at m_le; omega
  have const (a : ℝ) : (if M.order=h+δ then M.companionCoeff else 0) =
      (if n=m then Q.eval a else 0) := by
    by_cases matchH : n=m
    · have constant : Q.eval a=Q.eval 0 := by
        rw [eq_C_of_natDegree_eq_zero (tie matchH)]; simp
      rw [if_pos matchH,constant,at0]
      by_cases eq : M.order=h+δ
      · rw [if_pos eq,if_pos (by dsimp [n] at matchH; dsimp [ord]; omega)]
      · rw [if_neg eq,if_neg (by dsimp [n] at matchH; dsimp [ord]; omega)]
    · have neq : M.order≠h+δ := by dsimp [ord] at m_le; dsimp [n] at matchH; omega
      simp [matchH,neq]
  have old (a : ℝ) : AnalyticAt ℝ F (0,a) ∧
      Carries (centerHeight D.baseHeight D.P.e) D.P.e (D.P.e+δ) (k+h+d*δ) a (U-kernel v φ) F := by
    rw [cen,←scale,←scaleW]; exact ⟨(hF a).1,(hF a).2.2⟩
  obtain ⟨N,hN⟩ := M.absorb_cutoff he hk hδ pure U old
  have hmul : fittedRankMultiplier_lowRank r he hk v w hv hw h δ=α := by
    unfold fittedRankMultiplier_lowRank
    rw [inputMultiplier_lowRank_rank_zero _ v w hv hw norm]
    dsimp only [r,Fin.val_mk, zero_add,one_mul,Nat.sub_zero,α]
    have W : ((D.K:ℝ)+(d:ℝ)*D.P.e)=(k:ℝ)+h := by exact_mod_cast weight
    have E : (D.P.e:ℝ)≠0 := by exact_mod_cast he.ne'
    have S : (D.p:ℝ)=(D.P.e:ℝ)+δ := by exact_mod_cast scale
    push_cast [Nat.cast_sub (show 1≤d by omega)]
    field_simp
    nlinarith
  have f0 : (fun a : ℝ=>F (0,a))=((zeroPrimitive^[d]) D.face).eval := funext (fun a=>(hF a).2.1)
  have der (a : ℝ) : iteratedDeriv (d-1) (fun u=>F (0,u)) a=(zeroPrimitive D.face).eval a := by
    rw [f0,iterated_polynomial_eval]
    have id := derivative_iterate_zeroPrimitive (d-1) 1 D.face
    rw [show 1+(d-1)=d by omega] at id
    rw [id,Function.iterate_one]
  let F₁ := zeroPrimitive^[d] D.face + if M.order=h+δ then
    C (M.inputCoeff/((d-1).factorial:ℝ))*X^(d-1) else 0
  refine ⟨row.1,row.2.2,F₁,N,fun a=>⟨(hN a).1,?_,?_,?_⟩⟩
  · rw [(hN a).2.2.1,(hF a).2.1]
    simp only [Fin.val_mk,Nat.sub_zero,Nat.zero_add,one_mul,F₁]
    by_cases eq : M.order=h+δ
    · simp only [if_pos eq,eval_add,eval_mul,eval_C,eval_pow,eval_X]
      rw [mul_comm (a^(d-1)) _]
    · simp only [if_neg eq,eval_add,eval_zero]
  · rw [cen,←scale,←scaleW] at hN
    exact (hN a).2.1
  · have eq := (hN a).2.2.2.2
    change fittedRankMultiplier_lowRank r he hk v w hv hw h δ * iteratedDeriv (d-1-0) (fun x=>N (0,x)) a =
      fittedRankMultiplier_lowRank r he hk v w hv hw h δ * iteratedDeriv (d-1-0) (fun x=>F (0,x)) a +
      (if M.order=h+(0+1)*δ then M.companionCoeff else 0) at eq
    simp only [hmul,Nat.sub_zero,zero_add,one_mul,der,const] at eq
    change α*iteratedDeriv (d-1) (fun u=>N (0,u)) a=(D.firstPaperPrimitive α Q n m).eval a
    rw [eq,const a]
    by_cases same : n=m <;> simp [firstPaperPrimitive,same]


theorem RetainedCutoffFit.first_primitive_of_pair {D : MeasuredChart} {d R L₀ L₁ : ℕ}
    {v w : Fin d→ℝ} {U : ℂ→ℝ} {sg₀ sg₁ : Bool}
    (I : RetainedCutoffFit R v w U D 0 L₀ sg₀) (J : RetainedCutoffFit R v w U D 1 L₁ sg₁)
    (hd : 0<d) (h0R : 0<R) (hp : D.P.e<D.p) (tan : ∀ j≤D.P.e,D.b j=0)
    (admissible : D.P.e*R≤D.K)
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
    rcases retained_consecutive_cutoff_fit_pair (⟨0,hd⟩ : Fin d) h0R hv hw hU tan I J with absent|active
    · exact (D.first_primitive_of_absent_mode hd hp tan v w norm U hU proj I.waves J.waves I.amplitudes
        I.analytic I.shape jets I.measured later tie absent hz).2.2
    · obtain ⟨M⟩ := active
      have scale : D.p=D.P.e+δ := (Nat.add_sub_of_le hp.le).symm
      have weight : D.K+d*D.P.e=D.P.e*(d+R)+(D.K-D.P.e*R) := by
        rw [Nat.mul_add,Nat.mul_comm d D.P.e]; omega
      have reg (F : RetainedCutoffFit R v w U D 0 L₀ sg₀) := old_chart_regular D.P.positive hp v w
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
      exact (D.first_primitive_of_actual_cutoff_lowRank hd (Nat.sub_pos_of_lt hp) scale (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) weight tan v w hv hw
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
