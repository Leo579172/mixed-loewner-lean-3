import MixedLoewner.AnalyticHigherExit
import MixedLoewner.OneOrderFractionalGrowth

/-! # Transferring sector estimates with a bounded tangent multiplicity -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

/-- A cap to verify in prepared pairs of order d and axis mass at most Mmax. -/
def BoundedPreparedSectorCap (d Mmax : ℕ) : Prop :=
  ∀ (A : GermPair) (c w : Fin d → ℝ), Function.Injective c → (∀ i,0<w i) →
    A.cs.Perm (Finset.univ.toList.map c) → (∑ i,w i=1) →
    ∀ (bs : List ℂ), bs.length=d → IsolatedZero (mixed bs (asComplex (realInput A.input))) →
    (∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0) →
    A.P.e*(2*d-1)≤A.P.system.chartWeight 0 A.P.e → A.cs.length<A.axisMass → A.axisMass≤Mmax →
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (fun z => (⟨realInput A.output z,characteristicY c w (realInput A.input) z⟩:ℂ)) ρ) δ ≤
        (d:ℤ)-A.axisRealCount

private theorem sheared_cap_of_bounded_preparation {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0)
    (bs : List ℂ) {Mmax : ℕ} (cap : BoundedPreparedSectorCap bs.length Mmax) (hb : ∀ b∈bs, ‖b‖<1)
    (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) (nH : ¬characteristicH D.c F =ᶠ[𝓝 0] 0)
    (τ : ℝ) (A : GermPair) (cs : A.cs = Finset.univ.toList.map (fun i=>D.c i+τ))
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH D.c F ∘ tangentShear τ)
    (high : A.cs.length<A.axisMass)
    (weight : A.P.e*(2*bs.length-1)≤A.P.system.chartWeight 0 A.P.e)
    (small : A.axisMass≤Mmax) :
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
  obtain ⟨R,hR,bound⟩ := cap A (fun i=>D.c i+τ) D.w
    (fun x y h=>D.injective (add_right_cancel h)) D.positive (cs ▸ List.Perm.refl _) D.total l hl iso ip weight high small
  have sh := eventually_chartCharge_tangentShear (sectorField_analytic D hF) nH (sectorField_punctured hF bs hb D hi) τ
  filter_upwards [sh,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r he hr hp
  filter_upwards [he,eventually_sector_charge_congr eq r,bound r hp hr.le] with ρ h₁ h₂ h₃
  exact h₁.le.trans (h₂.symm.le.trans h₃)



/-- An estimate on prepared pairs of bounded axis mass implies the
mixed bound for every analytic input satisfying that tangent bound. -/
theorem mixed_bound_of_bounded_prepared_sector {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ x∈b::bs, ‖x‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {Mmax : ℕ}
    (capTest : BoundedPreparedSectorCap (b::bs).length Mmax)
    (tangent : ∀ t : ℝ, (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0≤Mmax) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧ -((b::bs).length:ℤ)≤k := by
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt (b::bs) hi
  refine ⟨k,hk,le_of_not_gt (fun bad=>?_)⟩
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
  have massBound : P.pair.axisMass≤Mmax := mass ▸ tangent t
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
  have bound := sheared_cap_of_bounded_preparation aF rot (hl.symm ▸ capTest) hb' D iso
    (fun h=>nH (eqH.symm.trans h)) P.shear P.pair P.nodes_eq P.input_eq P.projection_eq haxis wle massBound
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


/-- A degree bound on the first effective homogeneous input implies the
same bound on every tangent multiplicity. -/
theorem mixed_bound_of_bounded_effective_input {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ x∈b::bs, ‖x‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {Mmax : ℕ}
    (capTest : BoundedPreparedSectorCap (b::bs).length Mmax) (small : e+(b::bs).length≤Mmax) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_bounded_prepared_sector hp b bs hb e he hi capTest
  intro t
  let S := inputSlope (p (e+(b::bs).length)) (angle t)
  change S.rootMultiplicity 0≤Mmax
  rw [←count_roots]
  exact ((Multiset.count_le_card 0 S.roots).trans S.card_roots').trans ((natDegree_inputSlope_le _ _).trans small)

end MixedLoewner.Characteristic
