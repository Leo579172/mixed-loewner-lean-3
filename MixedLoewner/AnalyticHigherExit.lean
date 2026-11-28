import MixedLoewner.ExcessSectorObstruction
import MixedLoewner.TerminalWaveHigherExit

/-! # A higher-rank terminal in each hypothetical analytic counterexample

The parameter functions, prepared input and projection all arise from the
given analytic potential. An actual leaf inequality must fail arbitrarily
close to the origin. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

private theorem weighted_rotated_preparation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (M : ℕ) (lo : ∀ j<M, ∀z : ℂ, p j (fun _=>z)=0)
    (a : ℂ) {d : ℕ} (c : Fin d→ℝ) (hn : inputSlope (p M) a ≠ 0)
    (nF : ¬rotInput a U =ᶠ[𝓝 0] 0)
    (nH : ¬characteristicH c (rotInput a U) =ᶠ[𝓝 0] 0) :
    ∃ τ : ℝ, ∃ A : GermPair,
      A.cs = Finset.univ.toList.map (fun i=>c i+τ) ∧
      realInput A.input =ᶠ[𝓝 0] rotInput a U ∘ tangentShear τ ∧
      realInput A.output =ᶠ[𝓝 0] characteristicH c (rotInput a U) ∘ tangentShear τ ∧
      A.axisMass = (inputSlope (p M) a).rootMultiplicity 0 ∧
      A.P.system.chartWeight 0 A.P.e=A.P.e*M := by
  let L : ℂ →L[ℝ] ℂ := (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let q := p.compContinuousLinearMap L
  have H : HasFPowerSeriesAt (rotInput a U) q 0 := taylor_linear_pullback hp L
  have eq : inputSlope (q M) 1 = inputSlope (p M) a := by
    apply Polynomial.funext
    intro v
    rw [inputSlope_line,inputSlope_line,one_mul]
    rfl
  have low (j : ℕ) (hj : j<M) (z : ℂ) : q j (fun _=>z) = 0 := lo j hj (L z)
  let cs := Finset.univ.toList.map c
  obtain ⟨τ,A,cs',ia,oa,mass,weight⟩ := exists_sheared_germPair_with_mass H cs M low
    (eq ▸ hn) nF (by simpa only [cs,List.map_map,Function.comp_def,characteristicH] using nH)
  exact ⟨τ,A,by simpa [cs] using cs',ia,by simpa only [cs,List.map_map,Function.comp_def,characteristicH] using oa, mass.trans (congrArg (fun q : ℝ[X]=>q.rootMultiplicity 0) eq),weight⟩

/-- The initial chart weight records the full first effective Taylor degree. -/
theorem weighted_effective_tangent_preparation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ)
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    (nH : ¬characteristicH D.c (rotInput (angle t) U) =ᶠ[𝓝 0] 0) :
    ∃ P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) D.c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0), P.pair.P.system.chartWeight 0 P.pair.P.e=P.pair.P.e*(e+bs.length) := by
  let M := e+bs.length
  let q := p-PowerSeriesJet.truncate p M
  let u' := U-p.partialSum M
  have hq : HasFPowerSeriesAt u' q 0 := hp.sub (PowerSeriesJet.hasFPowerSeriesAt_partialSum p M)
  have qm : q M=p M := by simp [q,PowerSeriesJet.truncate]
  have low (j : ℕ) (hj : j<M) (z : ℂ) : q j (fun _=>z)=0 := by simp [q,PowerSeriesJet.truncate,hj]
  have hn : inputSlope (q M) (angle t)≠0 := by
    rw [qm]
    exact inputSlope_ne_zero_of_angular _ (effective_input_angle_ne_zero he) _
  obtain ⟨av,out,_⟩ := admissible_rows_of_effective_degree hp he (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)
  have eq := sectorField_rotInput_congr av hp.analyticAt bs hb (angle_norm t) D out
  have eqH : characteristicH D.c (rotInput (angle t) u') =ᶠ[𝓝 0] characteristicH D.c (rotInput (angle t) U) :=
    eq.mono fun z h=>congrArg Complex.re h
  have Hn : ¬characteristicH D.c (rotInput (angle t) u') =ᶠ[𝓝 0] 0 := fun h=>nH (eqH.symm.trans h)
  obtain ⟨τ,A,hc,ha,hh,hm,weight⟩ := weighted_rotated_preparation hq M low (angle t) D.c hn
    (nonflat_of_directions_nonflat Hn) Hn
  rw [qm] at hm
  exact ⟨⟨τ,A,hc,ha,hh,hm⟩,weight⟩

/-- A reachable higher rank, enough odd projected sheets, and a strict
violation of the physical charge bound along arbitrarily small slices. -/
def HigherExitWitness (A : GermPair) (Y : ℂ→ℝ) (high : A.cs.length<A.axisMass) : Prop :=
  ∃ y, (A.axisNode high).Reaches y ∧ ∃ i a, y.higherExit i a ∧ i<y.childOddCount a ∧
    ∃ᶠ t : ℝ in 𝓝[>] 0, y.exitCap i a < y.siteCharge Y t a

private theorem sector_cap_unless_exit {d : ℕ} (A : GermPair) (hd : 1<d)
    (c w : Fin d→ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm (Finset.univ.toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : IsolatedZero (mixed bs (asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1)≤A.P.system.chartWeight 0 A.P.e)
    (high : A.cs.length<A.axisMass) (noExit : ¬HigherExitWitness A (characteristicY c w (realInput A.input)) high) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (fun z => (⟨realInput A.output z,characteristicY c w (realInput A.input) z⟩:ℂ)) ρ) δ ≤
        (d:ℤ)-A.axisRealCount := by
  let Y := characteristicY c w (realInput A.input)
  let x := A.axisNode high
  have cap : ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ)-x.inputCount := by
    by_contra! failed
    exact noExit (failed_ray_has_higher_exit A x hd c w hc hw perm hs bs hlen hi iso weight (by simpa only [Filter.Frequently,not_lt] using failed))
  obtain ⟨R,hR,sectors⟩ := axis_sector_charge A high Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [sectors δ hδ hδ',cap] with t h hle
  exact h.le.trans hle

private theorem sheared_cap_unless_exit {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0)
    (bs : List ℂ) (hd : 1<bs.length) (hb : ∀ b∈bs, ‖b‖<1)
    (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) (nH : ¬characteristicH D.c F =ᶠ[𝓝 0] 0)
    (τ : ℝ) (A : GermPair) (cs : A.cs = Finset.univ.toList.map (fun i=>D.c i+τ))
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH D.c F ∘ tangentShear τ)
    (high : A.cs.length<A.axisMass)
    (weight : A.P.e*(2*bs.length-1)≤A.P.system.chartWeight 0 A.P.e)
    (noExit : ¬HigherExitWitness A (characteristicY (fun i=>D.c i+τ) D.w (realInput A.input)) high) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField F) ρ) r ≤ (bs.length:ℤ)-A.axisRealCount := by
  obtain ⟨l,hl,_,hiso⟩ := exists_tangentShear_mixed_isolated τ hF bs hb hi
  have iso := (isolatedZero_congr_germ (mixed_germ_congr l (hA.mono fun z e=>congrArg Complex.ofReal e))).mpr hiso
  let H (z : ℂ) : ℂ := ⟨realInput A.output z,characteristicY (fun i=>D.c i+τ) D.w (realInput A.input) z⟩
  have eq : H =ᶠ[𝓝 0] (D.sectorField F) ∘ tangentShear τ := by
    filter_upwards [hH,(characteristicY_germ _ D.w hA).trans (characteristicY_tangentShear D.c D.w τ hF)] with z h1 h2
    exact Complex.ext h1 h2
  have tz : Tendsto (tangentShear τ) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (tangentShear τ).continuous.continuousAt.tendsto (x:=(0:ℂ))
  have ip : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY (fun i=>D.c i+τ) D.w (realInput A.input) z≠0 := by
    filter_upwards [eq,tz.eventually (sectorField_punctured hF bs hb D hi)] with z hz hb'
    intro nz hy hy'
    have hs : tangentShear τ z≠0 := by
      intro h
      have im0 : z.im=0 := by simpa using congrArg Complex.im h
      apply nz
      simpa [im0] using h
    apply hb' hs
    exact hz.symm.trans (Complex.ext hy hy')
  obtain ⟨R,hR,bound⟩ := sector_cap_unless_exit A hd (fun i=>D.c i+τ) D.w
    (fun x y h=>D.injective (add_right_cancel h)) D.positive (cs ▸ List.Perm.refl _) D.total l hl iso ip weight high noExit
  have sh := eventually_chartCharge_tangentShear (sectorField_analytic D hF) nH (sectorField_punctured hF bs hb D hi) τ
  filter_upwards [sh,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r he hr hp
  filter_upwards [he,eventually_sector_charge_congr eq r,bound r hp hr.le] with ρ h₁ h₂ h₃
  exact h₁.le.trans (h₂.symm.le.trans h₃)


/-- A violation in the original analytic germ forces a higher-rank exit in
a genuine rotated and sheared preparation of its first effective input.
The reachable exit exceeds its signed bound on arbitrarily small slices. -/
theorem analytic_failure_has_higher_exit {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ x∈b::bs, ‖x‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k) (bad : k < -((b::bs).length:ℤ)) :
    let l := b::bs
    let M := e+l.length
    3≤l.length ∧ ∃ t : ℝ,
      2*l.length<(inputSlope (p M) (angle t)).rootMultiplicity 0 ∧
      ∃ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) l).get i)))
        (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum M)) D.c
          ((inputSlope (p M) (angle t)).rootMultiplicity 0)),
        P.pair.P.system.chartWeight 0 P.pair.P.e=P.pair.P.e*M ∧
        ∃ h : P.pair.cs.length<P.pair.axisMass, HigherExitWitness P.pair
          (characteristicY (fun i=>D.c i+P.shear) D.w (realInput P.pair.input)) h := by
  classical
  obtain ⟨hd,t,a,low,excess⟩ := excess_sector_of_bad_index hp b bs hb e he hi hk bad
  let l := b::bs
  let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
  change 2*l.length+2*a<m at low
  let rot := rotateFactors (angle t) l
  have hl : rot.length=l.length := by simp [rot,rotateFactors]
  have hb' := rotateFactors_admissible _ (angle_norm t) l hb
  obtain ⟨D⟩ := mixed_characteristic_data (show 0<rot.length by change 3≤l.length at hd; omega) rot.get
    (fun i=>hb' _ (List.get_mem _ _))
  have high : l.length<m := by omega
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p l) e) (by norm_num : (0:ℝ)<1)
  have nH := high_tangent_projection_nonflat hp l hb e he hi t high W D
  obtain ⟨P,weight⟩ := weighted_effective_tangent_preparation hp l hb e he t D nH
  have len : P.pair.cs.length=rot.length := by simp [P.nodes_eq, Finset.length_toList,rot]
  have mass : P.pair.axisMass=m := P.mass_eq
  have haxis : P.pair.cs.length<P.pair.axisMass := by omega
  refine ⟨hd,t,by change 2*l.length<m; omega,D,P,weight,haxis,?_⟩
  by_contra noExit
  let u' := U-p.partialSum (e+l.length)
  let F := rotInput (angle t) u'
  obtain ⟨av,out,_⟩ := admissible_rows_of_effective_degree hp he (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)
  have eq := sectorField_rotInput_congr av hp.analyticAt l hb (angle_norm t) D out
  have eqH : characteristicH D.c F =ᶠ[𝓝 0] characteristicH D.c (rotInput (angle t) U) :=
    eq.mono fun z h=>congrArg Complex.re h
  have iso := mixed_rotInput_isolated av l ((isolatedZero_congr_germ out).mpr hi) (angle_norm t)
  have aF : AnalyticAt ℝ F 0 := rotInput_analytic (by simpa only [mul_zero] using av)
  have small := (index_bounds_by_effective_degree hp he hi hk).1
  change -(((e+l.length-l.length:ℕ):ℤ))≤k at small
  change k< -(l.length:ℤ) at bad
  have wle : P.pair.P.e*(2*rot.length-1)≤P.pair.P.system.chartWeight 0 P.pair.P.e := by
    rw [weight]
    apply Nat.mul_le_mul_left
    omega
  have bound := sheared_cap_unless_exit aF rot (by change 3≤l.length at hd; omega) hb' D iso
    (fun h=>nH (eqH.symm.trans h)) P.shear P.pair P.nodes_eq P.input_eq P.projection_eq haxis wle noExit
  have cap : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ ≤ (l.length:ℤ) := by
    filter_upwards [bound] with r br
    filter_upwards [br,eventually_sector_charge_congr eq r] with ρ h₁ h₂
    exact h₂.symm.le.trans (h₁.trans (by omega))
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp cap
  obtain ⟨δ,hpos,hlt,charge⟩ := excess D ε hε
  have upper := hδ ⟨by simpa [Real.dist_eq,abs_of_pos hpos] using hlt,hpos⟩
  obtain ⟨ρ,h₁,h₂⟩ := (charge.and upper).exists
  change chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ=(m:ℤ)-(l.length:ℤ)-2*a at h₁
  omega

/-- At order three the only possible exit is rank two. A violating
analytic germ therefore produces a genuine face polynomial with a
quintuple or higher zero of its derivative at a nonzero value. -/
theorem order_three_analytic_obstruction {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b c v : ℂ) (hb : ∀ x∈[b,c,v], ‖x‖<1)
    (e : ℕ) (he : EffectiveDegree p [b,c,v] (e+3))
    (hi : IsolatedZero (mixed [b,c,v] (asComplex U))) {k : ℤ}
    (hk : HasLocalIndex (mixed [b,c,v] (asComplex U)) k) (bad : k < -3) :
    ∃ t : ℝ, 6<(inputSlope (p (e+3)) (angle t)).rootMultiplicity 0 ∧
      ∃ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) [b,c,v]).get i)))
        (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+3))) D.c
          ((inputSlope (p (e+3)) (angle t)).rootMultiplicity 0))
        (h : P.pair.cs.length<P.pair.axisMass) (y : P.pair.Node), (P.pair.axisNode h).Reaches y ∧
        ∃ a : ℝ, y.g.eval a≠0 ∧ 5≤y.g.derivative.rootMultiplicity a ∧ 3≤y.childOddCount a ∧
          6≤y.g.natDegree ∧ ∃ᶠ s : ℝ in 𝓝[>] 0,
            y.exitCap 2 a < y.siteCharge (characteristicY (fun i=>D.c i+P.shear) D.w (realInput P.pair.input)) s a := by
  obtain ⟨_,t,high,D,P,_,h,y,reaches,i,a,exit,many,fail⟩ :=
    analytic_failure_has_higher_exit hp b [c,v] hb e he hi hk bad
  have len : P.pair.cs.length=3 := by simp [P.nodes_eq,Finset.length_toList,rotateFactors]
  obtain ⟨multip,degree⟩ := y.higher_exit_multiplicities exit many
  obtain ⟨h2,h3,_,hroot⟩ := exit
  have eq : i=2 := by omega
  subst i
  have nonzero : y.g≠0 := fun hz => by have := y.degree; simp [hz] at this
  have hg : y.g.rootMultiplicity a=0 := by simpa [PolynomialSites.faceLevel,len] using hroot
  have crit : 4<y.g.derivative.rootMultiplicity a := by simpa [PolynomialSites.faceLevel,len] using multip
  exact ⟨t,high,D,P,h,y,reaches,a,fun hz => nonzero (rootMultiplicity_eq_zero_iff.mp hg hz),crit,many,by omega,fail⟩

end MixedLoewner.Characteristic
