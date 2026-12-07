import MixedLoewner.AllDegreeHomogeneousTransfer
import MixedLoewner.AnalyticBranchBound

/-! # All-degree analytic assembly for Theorem B

The local cap is evaluated at the actual first effective degree. The
angular argument principle, two antipodal rays, and intrinsic branch
count then give exactly the paper's final cancellation, without inserting
the old high-degree bound into a normalization witness.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

def DegreePreparedSectorCap (d n Mmax : ℕ) : Prop :=
  ∀ (A : GermPair) (c w : Fin d → ℝ), Function.Injective c → (∀ i,0<w i) →
    A.cs.Perm (Finset.univ.toList.map c) → (∑ i,w i=1) →
    ∀ (bs : List ℂ), bs.length=d → IsolatedZero (mixed bs (asComplex (realInput A.input))) →
    (∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0) →
    A.P.e*n≤A.P.system.chartWeight 0 A.P.e → A.cs.length<A.axisMass → A.axisMass≤Mmax →
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (fun z => (⟨realInput A.output z,characteristicY c w (realInput A.input) z⟩:ℂ)) ρ) δ ≤
        (d:ℤ)-A.axisRealCount

theorem sheared_cap_at_degree {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0)
    (bs : List ℂ) {n Mmax : ℕ} (cap : DegreePreparedSectorCap bs.length n Mmax) (hb : ∀ b∈bs, ‖b‖<1)
    (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) (nH : ¬characteristicH D.c F =ᶠ[𝓝 0] 0)
    (τ : ℝ) (A : GermPair) (cs : A.cs = Finset.univ.toList.map (fun i=>D.c i+τ))
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH D.c F ∘ tangentShear τ)
    (high : A.cs.length<A.axisMass)
    (weight : A.P.e*n≤A.P.system.chartWeight 0 A.P.e)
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

theorem ray_branch_charge_recovery_at_degree {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length))
    (hi : IsolatedZero (mixed l (asComplex U))) (r : ℝ→ℕ) (rr : RaySheetCounts U p l e r)
    (Mmax : ℕ) (cap : DegreePreparedSectorCap l.length (e+l.length) Mmax)
    (t : ℝ) (high : l.length<(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0)
    (small : (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0≤Mmax)
    (W : AngularPacketWindow (initialAngular (outputTaylor p l) e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0 +r t≤
      2*l.length + 2*rayInwardMass (outputTaylor p l) e ρ W.rad (angle t) := by
  obtain ⟨D,P,wt,realCount⟩ := (rr t).2 high
  let rot := rotateFactors (angle t) l
  have len : rot.length=l.length := by simp [rot,rotateFactors]
  have ad := rotateFactors_admissible _ (angle_norm t) l hb
  let u' := U-p.partialSum (e+l.length)
  let F := rotInput (angle t) u'
  obtain ⟨av,out,_⟩ := admissible_rows_of_effective_degree hp he (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)
  have eq := sectorField_rotInput_congr av hp.analyticAt l hb (angle_norm t) D out
  have eqH : characteristicH D.c F =ᶠ[𝓝 0] characteristicH D.c (rotInput (angle t) U) :=
    eq.mono fun z h=>congrArg Complex.re h
  have iso := mixed_rotInput_isolated av l ((isolatedZero_congr_germ out).mpr hi) (angle_norm t)
  have aF : AnalyticAt ℝ F 0 := rotInput_analytic (by simpa only [mul_zero] using av)
  have lenA : P.pair.cs.length=rot.length := by simp [P.nodes_eq,Finset.length_toList,rot]
  have mass := P.mass_eq
  have haxis : P.pair.cs.length<P.pair.axisMass := by omega
  have wle : P.pair.P.e*(e+l.length)≤P.pair.P.system.chartWeight 0 P.pair.P.e := by
    rw [wt]
  have nH := high_tangent_projection_nonflat hp l hb e he hi t high W D
  have rotCap : DegreePreparedSectorCap rot.length (e+l.length) Mmax := by rw [len]; exact cap
  have sm : P.pair.axisMass≤Mmax := by omega
  have bound := sheared_cap_at_degree aF rot rotCap ad D iso (fun h=>nH (eqH.symm.trans h))
    P.shear P.pair P.nodes_eq P.input_eq P.projection_eq haxis wle sm
  have capU : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ ≤ (l.length:ℤ)-r t := by
    filter_upwards [bound] with δ bd
    filter_upwards [bd,eventually_sector_charge_congr eq δ] with ρ h₁ h₂
    exact h₂.symm.le.trans (h₁.trans_eq (by omega))
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp capU
  obtain ⟨δ,hpos,hlt,charge⟩ := high_tangent_sector hp l hb e he hi t high W D hε
  have upper := hδ ⟨by simpa [Real.dist_eq,abs_of_pos hpos] using hlt,hpos⟩
  have mem := ((antipodal_output_contact l hb e he t high.le (angle t) (Or.inl rfl)).2.1).mpr high
  filter_upwards [charge,upper] with ρ h₁ h₂
  rw [rayInwardMass,if_pos mem]
  omega

theorem branch_index_at_degree_of_estimates {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (hdisk : HomogeneousTangentEstimate p (b::bs) e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k)
    (r : ℝ→ℕ) (rr : RaySheetCounts U p (b::bs) e r) (Mmax : ℕ)
    (cap : DegreePreparedSectorCap (b::bs).length (e+(b::bs).length) Mmax)
    (small : ∀ t, (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0≤Mmax) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
      (∀ t, t∈T ↔ t∈Ioo 0 Real.pi ∧ angularInput (p (e+(b::bs).length)) (t+s)=0) ∧
      ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+((b::bs).length:ℤ)) := by
  classical
  let l := b::bs
  let P := p (e+l.length)
  let q := outputTaylor p l
  let m (t : ℝ) := (inputSlope P (angle t)).rootMultiplicity 0
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  have each (t : ℝ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (r t:ℤ)+r (t+Real.pi) ≤
      2*(tangentCredit l.length (m t)+(pairedInwardMass q e ρ W.rad t:ℤ)) := by
    have same : m (t+Real.pi)=m t := antipodal_input_multiplicity P (effective_input_angle_ne_zero he) t
    by_cases high : l.length<m t
    · have neg : l.length<m (t+Real.pi) := same ▸ high
      filter_upwards [ray_branch_charge_recovery_at_degree hp l hb e he hi r rr Mmax cap t high (small t) W,
        ray_branch_charge_recovery_at_degree hp l hb e he hi r rr Mmax cap (t+Real.pi) neg (small _) W] with ρ h₁ h₂
      change m t+r t≤2*l.length+2*rayInwardMass q e ρ W.rad (angle t) at h₁
      change m (t+Real.pi)+r (t+Real.pi)≤2*l.length+2*rayInwardMass q e ρ W.rad (angle (t+Real.pi)) at h₂
      simp only [tangentCredit,pairedInwardMass,Nat.cast_add]
      omega
    · have pos : r t≤m t := (rr t).1
      have neg : r (t+Real.pi)≤m (t+Real.pi) := (rr _).1
      exact Eventually.of_forall fun ρ => by unfold tangentCredit; omega
  filter_upwards [analytic_paired_tangent_bound_of_disk_credit hp b bs hb e hdisk he hi hk W] with s hs
  obtain ⟨T,mem,grad⟩ := hs
  have addl := (Filter.eventually_all_finset T).mpr (fun t _ => each (t+s))
  obtain ⟨ρ,g,h⟩ := (grad.and addl).exists
  refine ⟨T,mem,?_⟩
  calc
    _ ≤ ∑ t∈T, 2*(tangentCredit l.length (m (t+s))+(pairedInwardMass q e ρ W.rad (t+s):ℤ)) :=
      Finset.sum_le_sum h
    _ = 2*∑ t∈T, (tangentCredit l.length (m (t+s))+(pairedInwardMass q e ρ W.rad (t+s):ℤ)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by decide)

theorem actual_branch_index_of_estimates
    {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    {M : ℕ} (he : EffectiveDegree p (b::bs) M) 
    (hdisk : HomogeneousTangentEstimate p (b::bs) (M-(b::bs).length))
    (cap : DegreePreparedSectorCap (b::bs).length M M)
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) :
    let d := (b::bs).length
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧
      (∃ r, ActualRayBranches U p (b::bs) (M-d) r) ∧
      ∀ r, ActualRayBranches U p (b::bs) (M-d) r → ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
        (∀ t, t∈T ↔ t∈Set.Ioo 0 Real.pi ∧ angularInput (p M) (t+s)=0) ∧
        ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+(d:ℤ)) := by
  let d := (b::bs).length
  have hd : 0<d := by simp [d]
  let e := M-d
  have eq : e+d=M := Nat.sub_add_cancel (effectiveDegree_output_order he).1
  have eff : EffectiveDegree p (b::bs) (e+d) := eq.symm ▸ he
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt (b::bs) hi
  refine ⟨k,hk,exists_actual_ray_branches hp (b::bs) hd hb e eff hi,?_⟩
  intro r rr
  have cap' : DegreePreparedSectorCap (b::bs).length (e+(b::bs).length) M := by
    rw [eq]
    exact cap
  have small (t : ℝ) : (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0≤M := by
    rw [←count_roots]
    exact ((Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)).trans
      ((natDegree_inputSlope_le _ _).trans_eq eq)
  have all := branch_index_at_degree_of_estimates hp b bs hb e hdisk eff hi hk r rr.1 M cap' small
  filter_upwards [all] with s hs
  obtain ⟨T,mem,bd⟩ := hs
  refine ⟨T,fun t=>?_,bd⟩
  have same := congrArg (fun n => angularInput (p n) (t+s)) eq
  change angularInput (p (e+(b::bs).length)) (t+s)=angularInput (p M) (t+s) at same
  rw [←same]
  exact mem t

end MixedLoewner.Characteristic

namespace MixedLoewner
open Analytic Characteristic SlopeOperator

/-- The intrinsic branch count follows from the homogeneous boundary estimate
and the physical sector cap at the actual degree. Both estimates are internal
proof obligations; neither is part of the public statement of Theorem B. -/
theorem intrinsic_branch_index_of_estimates
    {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ)
    (hb : ∀ v∈b::bs, ‖v‖<1) {n : ℕ}
    (he : EffectiveDegree p (b::bs) n)
    (hi : IsolatedZero (mixed (b::bs) (asComplex U)))
    (hdisk : HomogeneousTangentEstimate p (b::bs) (n-(b::bs).length))
    (cap : DegreePreparedSectorCap (b::bs).length n n) :
    ∃! k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧
      branchNumber (effectiveInput U p n) - ((b::bs).length:ℚ) ≤ (k:ℚ) := by
  let ops := b::bs
  let F := effectiveInput U p n
  obtain ⟨k, hk, ⟨r, hr⟩, estimate⟩ :=
    actual_branch_index_of_estimates hp b bs hb he hdisk cap hi
  obtain ⟨T, hT, bound⟩ :=
    fixed_angle_bound _ (effective_input_angle_ne_zero he) r _ (estimate r hr)
  have total : totalRealHalfBranches F ≤ 2*(k+(ops.length:ℤ)) := by
    rw [totalRealHalfBranches_eq_of_preparation he hr T hT]
    exact bound
  have rat : (totalRealHalfBranches F:ℚ) ≤ 2*((k:ℚ)+(ops.length:ℚ)) := by
    exact_mod_cast total
  refine ⟨k, ⟨hk, ?_⟩, fun _ h => localIndex_unique h.1 hk⟩
  change (totalRealHalfBranches F:ℚ)/2 - (ops.length:ℚ) ≤ k
  linarith

end MixedLoewner
