import MixedLoewner.BranchCountDefinitions
import MixedLoewner.HighTangentSector
import MixedLoewner.AntipodalOutputContact
import MixedLoewner.PairedRayMass
import MixedLoewner.DefectiveSector
import MixedLoewner.PreparedTangentMass
import MixedLoewner.AdmissibleInputRows
import MixedLoewner.HighTangentProjection
import MixedLoewner.ShearedSectorCharge
import MixedLoewner.TangentShearCovariance

/-! # Real sheets and inward root counts at a high tangent -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

theorem mixed_rotInput_isolated {U : ℂ → ℝ} (ha : AnalyticAt ℝ U 0)
    (bs : List ℂ) (hi : IsolatedZero (mixed bs (asComplex U))) {a : ℂ} (hu : ‖a‖=1) :
    IsolatedZero (mixed (rotateFactors a bs) (asComplex (rotInput a U))) := by
  let ua := rotInput a U
  have tend : Tendsto (fun z : ℂ=>a*z) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id : Continuous (fun z : ℂ=>a*z)).continuousAt (x:=0)).tendsto
  have eq : mixed (rotateFactors a bs) (asComplex ua) =ᶠ[𝓝 0]
      fun z => a^bs.length * mixed bs (asComplex U) (a*z) := by
    filter_upwards [tend.eventually ha.eventually_analyticAt] with z h
    exact mixed_rotation a hu bs ((ofRealCLM.analyticAt _).comp h)
  apply (isolatedZero_congr_germ eq).mpr
  obtain ⟨h0,R,hR,hz⟩ := hi
  refine ⟨by simp [h0], R,hR,?_⟩
  intro z hp hlt
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [hu]))) (hz _
    (by simpa only [norm_mul,hu,one_mul] using hp) (by simpa only [norm_mul,hu,one_mul] using hlt))

theorem characteristicY_germ {d : ℕ} (c w : Fin d → ℝ) {F G : ℂ → ℝ} {z : ℂ}
    (h : F =ᶠ[𝓝 z] G) : characteristicY c w F =ᶠ[𝓝 z] characteristicY c w G := by
  have each (i : Fin d) := directions_congr_germ h (1::(Finset.univ.erase i).toList.map (fun j=>transDirection (c j)))
  filter_upwards [Filter.eventually_all.mpr each] with x hx
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hx i)

theorem sectorField_analytic {d : ℕ} {α : Fin d → ℂ} (D : CharacteristicData α)
    {U : ℂ→ℝ} {x : ℂ} (hu : AnalyticAt ℝ U x) : AnalyticAt ℝ (D.sectorField U) x := by
  have hH : AnalyticAt ℝ (characteristicH D.c U) x := directions_analyticAt hu _
  have hY : AnalyticAt ℝ (characteristicY D.c D.w U) x := Finset.analyticAt_sum _ (fun i _ =>
    analyticAt_const.mul (directions_analyticAt hu _))
  change AnalyticAt ℝ (fun z => (⟨characteristicH D.c U z,characteristicY D.c D.w U z⟩:ℂ)) x
  simp only [Complex.mk_eq_add_mul_I]
  exact ((ofRealCLM.analyticAt _).comp hH).fun_add (((ofRealCLM.analyticAt _).comp hY).fun_mul (analyticAt_const (v:=I)))

theorem sectorField_punctured {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0) (bs : List ℂ)
    (hb : ∀ b∈bs, ‖b‖<1) (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) :
    ∀ᶠ z in 𝓝 (0:ℂ), z≠0 → D.sectorField F z≠0 := by
  obtain ⟨_,R,hR,hz⟩ := hi
  filter_upwards [hF.eventually_analyticAt,Metric.ball_mem_nhds (0:ℂ) hR] with z hA hsmall hn
  have hm := D.mixed_operator bs.get (fun i=>hb _ (List.get_mem _ _)) hA
  simp only [List.ofFn_get] at hm
  intro zero
  have first := congrArg Complex.re zero
  have second := congrArg Complex.im zero
  apply hz z (norm_pos_iff.mpr hn) (by simpa using hsmall)
  rw [hm]
  simp only [CharacteristicData.sectorField,Complex.zero_re,Complex.zero_im] at first second
  simp [first, second]

private theorem field_germ {d : ℕ} (c w : Fin d→ℝ) (A : GermPair) {F : ℂ→ℝ} {τ : ℝ}
    (hF : AnalyticAt ℝ F 0) (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH c F ∘ tangentShear τ) :
    (fun z=> (⟨realInput A.output z, characteristicY (fun i=>c i+τ) w (realInput A.input) z⟩:ℂ))
      =ᶠ[𝓝 0] (fun z=>(⟨characteristicH c F z,characteristicY c w F z⟩:ℂ)) ∘ tangentShear τ := by
  filter_upwards [hH,(characteristicY_germ _ w hA).trans (characteristicY_tangentShear c w τ hF)] with z h1 h2
  exact Complex.ext h1 h2

/-- Each nonzero input germ and characteristic projection have a common genuine preparation
whose axis mass is the multiplicity of the rotated Taylor diagonal. -/
theorem exists_rotated_tangent_preparation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (M : ℕ) (lo : ∀ j<M, ∀z : ℂ, p j (fun _=>z)=0)
    (a : ℂ) {d : ℕ} (c : Fin d→ℝ) (hn : inputSlope (p M) a ≠ 0)
    (nF : ¬rotInput a U =ᶠ[𝓝 0] 0)
    (nH : ¬characteristicH c (rotInput a U) =ᶠ[𝓝 0] 0) :
    ∃ τ : ℝ, ∃ A : GermPair,
      A.cs = Finset.univ.toList.map (fun i=>c i+τ) ∧
      realInput A.input =ᶠ[𝓝 0] rotInput a U ∘ tangentShear τ ∧
      realInput A.output =ᶠ[𝓝 0] characteristicH c (rotInput a U) ∘ tangentShear τ ∧
      A.axisMass = (inputSlope (p M) a).rootMultiplicity 0 := by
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
  obtain ⟨τ,A,cs',ia,oa,mass,_⟩ := exists_sheared_germPair_with_mass H cs M low
    (eq ▸ hn) nF (by simpa only [cs,List.map_map,Function.comp_def,characteristicH] using nH)
  exact ⟨τ,A,by simpa [cs] using cs',ia,by simpa only [cs,List.map_map,Function.comp_def,characteristicH] using oa, mass.trans (congrArg (fun q : ℝ[X]=>q.rootMultiplicity 0) eq)⟩



/-- A sector prepared after choosing any transverse shear controls the charge
of the original unsheared input on every sufficiently narrow fixed window. -/
theorem sector_charge_le_of_sheared_preparation {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0)
    (bs : List ℂ) (hd : 0<bs.length) (hb : ∀ b∈bs, ‖b‖<1)
    (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) (nH : ¬characteristicH D.c F =ᶠ[𝓝 0] 0)
    (τ : ℝ) (A : GermPair) (cs : A.cs = Finset.univ.toList.map (fun i=>D.c i+τ))
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH D.c F ∘ tangentShear τ)
    (high : bs.length<A.axisMass) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField F) ρ) r ≤ (bs.length:ℤ)+A.axisMass-2*A.axisRealCount := by
  obtain ⟨l,hl,_,hiso⟩ := exists_tangentShear_mixed_isolated τ hF bs hb hi
  have iso := (isolatedZero_congr_germ (mixed_germ_congr l (hA.mono fun z e=>congrArg Complex.ofReal e))).mpr hiso
  obtain ⟨R,hR,bound⟩ := sector_bound_with_defect A hd (fun i=>D.c i+τ) D.w (cs ▸ List.Perm.refl _) D.total l hl iso high
  have sh := eventually_chartCharge_tangentShear (sectorField_analytic D hF) nH (sectorField_punctured hF bs hb D hi) τ
  filter_upwards [sh,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r he hr hp
  have eq := eventually_sector_charge_congr (field_germ D.c D.w A hF hA hH) r
  filter_upwards [he,eq,bound r hp hr.le] with ρ h₁ h₂ h₃
  exact h₁.le.trans (h₂.symm.le.trans h₃)

/-- A realized packet of r real input sheets forces at least r−d actual inward
zeros of the analytic angular output on that oriented ray. -/
theorem inward_of_sector_real_count {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    (r₀ : ℕ)
    (bound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ ≤
        (bs.length:ℤ)+((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0:ℤ)-2*r₀) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      r₀ ≤ rayInwardMass (outputTaylor p bs) e ρ W.rad (angle t)+bs.length := by
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp bound
  obtain ⟨δ,hpos,hlt,charge⟩ := high_tangent_sector hp bs hb e he hi t high W D hε
  have upper := hδ ⟨by simpa [Real.dist_eq,abs_of_pos hpos] using hlt,hpos⟩
  have mem := ((antipodal_output_contact bs hb e he t high.le (angle t) (Or.inl rfl)).2.1).mpr high
  filter_upwards [charge,upper] with ρ h1 h2
  rw [rayInwardMass,if_pos mem]
  omega



/-- Equality of the mixed output germs preserves the real characteristic pair
of each oriented ray, including its unscaled imaginary component. -/
theorem sectorField_rotInput_congr {u v : ℂ→ℝ} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) {a : ℂ} (ha : ‖a‖=1)
    (D : CharacteristicData (fun i=>cayley ((rotateFactors a bs).get i)))
    (h : mixed bs (asComplex u) =ᶠ[𝓝 0] mixed bs (asComplex v)) :
    D.sectorField (rotInput a u) =ᶠ[𝓝 0] D.sectorField (rotInput a v) := by
  have tend : Tendsto (fun z : ℂ=>a*z) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id : Continuous (fun z : ℂ=>a*z)).continuousAt (x:=0)).tendsto
  filter_upwards [tend.eventually hu.eventually_analyticAt,tend.eventually hv.eventually_analyticAt,tend.eventually h] with z h1 h2 e
  rw [characteristic_in_rotation bs hb ha D h1,characteristic_in_rotation bs hb ha D h2] at e
  have eq := mul_left_cancel₀ (rotPrefactor_ne bs hb ha) e
  have xy : ∀ (F : ℂ→ℝ), D.field F z=(⟨characteristicH D.c F z,D.scale*characteristicY D.c D.w F z⟩:ℂ) :=
    fun F=>by simp [CharacteristicData.field,Complex.mk_eq_add_mul_I]
  simp only [xy,Complex.ext_iff] at eq
  exact Complex.ext eq.1 (mul_left_cancel₀ D.scale_pos.ne' eq.2)

/-- Any transverse preparation of the rotated effective representative yields
a lower bound on the original input's inward count. -/
theorem ray_real_sheet_bound {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hd : 0<bs.length) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) D.c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, P.pair.axisRealCount ≤ rayInwardMass (outputTaylor p bs) e ρ W.rad (angle t)+bs.length := by
  have nH := high_tangent_projection_nonflat hp bs hb e he hi t high W D
  let u' := U-p.partialSum (e+bs.length)
  let F := rotInput (angle t) u'
  let l := rotateFactors (angle t) bs
  have hl : l.length=bs.length := by simp [l,rotateFactors]
  have hb' := rotateFactors_admissible _ (angle_norm t) bs hb
  obtain ⟨av,out,_⟩ := admissible_rows_of_effective_degree hp he (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)
  have eq := sectorField_rotInput_congr av hp.analyticAt bs hb (angle_norm t) D out
  have eqH : characteristicH D.c F =ᶠ[𝓝 0] characteristicH D.c (rotInput (angle t) U) :=
    eq.mono fun z h=>congrArg Complex.re h
  have hi' := (isolatedZero_congr_germ out).mpr hi
  have iso := mixed_rotInput_isolated av bs hi' (angle_norm t)
  have aF : AnalyticAt ℝ F 0 := rotInput_analytic (by simpa only [mul_zero] using av)
  have high' : l.length<P.pair.axisMass := by have := P.mass_eq; omega
  have B := sector_charge_le_of_sheared_preparation aF l (hl ▸ hd) hb' D iso
    (fun h=>nH (eqH.symm.trans h)) P.shear P.pair P.nodes_eq P.input_eq P.projection_eq high'
  apply inward_of_sector_real_count hp bs hb e he hi t high W D P.pair.axisRealCount
  filter_upwards [B] with r hb
  filter_upwards [hb,eventually_sector_charge_congr eq r] with ρ h₁ h₂
  rw [←h₂]
  exact h₁.trans (by have := P.mass_eq; omega)

/-- Such a preparation always exists whenever the oriented characteristic
projection is a nonzero germ. The input is normalized by subtracting the
lower homogeneous terms killed by the operator. -/
theorem effective_sheet_preparation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ)
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    (nH : ¬characteristicH D.c (rotInput (angle t) U) =ᶠ[𝓝 0] 0) :
    Nonempty (TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) D.c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)) := by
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
  obtain ⟨τ,A,hc,ha,hh,hm⟩ := exists_rotated_tangent_preparation hq M low (angle t) D.c hn
    (nonflat_of_directions_nonflat Hn) Hn
  rw [qm] at hm
  exact ⟨⟨τ,A,hc,ha,hh,hm⟩⟩



/-- Every high ray admits a preparation of the effective representative;
all preparations satisfy the bound of `ray_real_sheet_bound`. -/
theorem high_tangent_has_preparation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i))) :
    Nonempty (TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) D.c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)) :=
  effective_sheet_preparation hp bs hb e he t D (high_tangent_projection_nonflat hp bs hb e he hi t high W D)

/-- The excess on each ray is taken separately. A ray carrying fewer than
the operator order of real sheets contributes zero to this lower estimate. -/
theorem paired_real_sheet_excess {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hd : 0<bs.length) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : (s : ℝ) → CharacteristicData (fun i=>cayley ((rotateFactors (angle s) bs).get i)))
    (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) (D t).c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0))
    (Q : TangentSheetPreparation (rotInput (angle (t+Real.pi)) (U-p.partialSum (e+bs.length))) (D (t+Real.pi)).c
      ((inputSlope (p (e+bs.length)) (angle (t+Real.pi))).rootMultiplicity 0)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (P.pair.axisRealCount-bs.length) + (Q.pair.axisRealCount-bs.length) ≤
      pairedInwardMass (outputTaylor p bs) e ρ W.rad t := by
  have same := antipodal_input_multiplicity (p (e+bs.length)) (effective_input_angle_ne_zero he) t
  have other : bs.length<(inputSlope (p (e+bs.length)) (angle (t+Real.pi))).rootMultiplicity 0 := by rw [same]; exact high
  filter_upwards [ray_real_sheet_bound hp bs hd hb e he hi t high W (D t) P,
    ray_real_sheet_bound hp bs hd hb e he hi (t+Real.pi) other W (D _) Q] with ρ h₁ h₂
  unfold pairedInwardMass
  omega

/-- On a projective line, the two actual inward counts together recover at
least the excess of the two real-sheet counts over twice the operator order. -/
theorem paired_real_sheet_bound {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hd : 0<bs.length) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : (s : ℝ) → CharacteristicData (fun i=>cayley ((rotateFactors (angle s) bs).get i)))
    (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+bs.length))) (D t).c
      ((inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0))
    (Q : TangentSheetPreparation (rotInput (angle (t+Real.pi)) (U-p.partialSum (e+bs.length))) (D (t+Real.pi)).c
      ((inputSlope (p (e+bs.length)) (angle (t+Real.pi))).rootMultiplicity 0)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, P.pair.axisRealCount + Q.pair.axisRealCount ≤
      pairedInwardMass (outputTaylor p bs) e ρ W.rad t + 2*bs.length := by
  filter_upwards [paired_real_sheet_excess hp bs hd hb e he hi t high W D P Q] with ρ h
  omega

end MixedLoewner.Characteristic
