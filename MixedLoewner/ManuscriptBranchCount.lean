import MixedLoewner.BranchCountDefinitions
import MixedLoewner.BoundedTangentTransfer
import MixedLoewner.TerminalWaveSparseExit

/-! # The branch-weighted sector-to-index inequality of the manuscript

At a low tangent its full tangent multiplicity already covers the number
of real sheets. At a high tangent retain the actual real sheet counts on
the two preparations separately. This retains the branch term in the
index estimate, which an unweighted sector cap discards.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

open private sheared_cap_of_bounded_preparation from MixedLoewner.BoundedTangentTransfer

theorem axisRealCount_le_mass (A : GermPair) : A.axisRealCount≤A.axisMass := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem exists_raySheetCounts {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (l : List ℂ) (hd : 0<l.length) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) (hi : IsolatedZero (mixed l (asComplex U))) :
    ∃ r, RaySheetCounts U p l e r := by
  classical
  let m (t : ℝ) := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
  have each (t : ℝ) : ∃ n : ℕ, n≤m t ∧ (l.length<m t →
      ∃ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) l).get i)))
        (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+l.length))) D.c (m t)),
        P.pair.P.system.chartWeight 0 P.pair.P.e=P.pair.P.e*(e+l.length) ∧ P.pair.axisRealCount=n) := by
    by_cases high : l.length<m t
    · let rot := rotateFactors (angle t) l
      have len : rot.length=l.length := by simp [rot,rotateFactors]
      have ad := rotateFactors_admissible _ (angle_norm t) l hb
      obtain ⟨D⟩ := mixed_characteristic_data (len ▸ hd : 0<rot.length) rot.get (fun i=>ad _ (List.get_mem _ _))
      obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p l) e) (by norm_num : (0:ℝ)<1)
      have nH := high_tangent_projection_nonflat hp l hb e he hi t high W D
      obtain ⟨P,weight⟩ := weighted_effective_tangent_preparation hp l hb e he t D nH
      exact ⟨P.pair.axisRealCount,(axisRealCount_le_mass P.pair).trans_eq P.mass_eq,fun _=>⟨D,P,weight,rfl⟩⟩
    · exact ⟨m t,le_rfl,fun h=>(high h).elim⟩
  choose r hr using each
  exact ⟨r,hr⟩

private theorem ray_branch_charge_recovery {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (deg : 2*l.length-1≤e+l.length) (he : EffectiveDegree p l (e+l.length))
    (hi : IsolatedZero (mixed l (asComplex U))) (r : ℝ→ℕ) (rr : RaySheetCounts U p l e r)
    (Mmax : ℕ) (cap : BoundedPreparedSectorCap l.length Mmax)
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
  have wle : P.pair.P.e*(2*rot.length-1)≤P.pair.P.system.chartWeight 0 P.pair.P.e := by
    rw [wt]
    exact Nat.mul_le_mul_left _ (by omega)
  have nH := high_tangent_projection_nonflat hp l hb e he hi t high W D
  have rotCap : BoundedPreparedSectorCap rot.length Mmax := len.symm ▸ cap
  have sm : P.pair.axisMass≤Mmax := by omega
  have bound := sheared_cap_of_bounded_preparation aF rot rotCap ad D iso (fun h=>nH (eqH.symm.trans h))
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

/-- The branch-weighted index bound. The finite set contains exactly one
representative of each projective tangent in a sufficiently small seam shift.
The two ray counts retain multiplicity, including real repeated sheets. -/
theorem branch_index_of_prepared_sector {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k)
    (r : ℝ→ℕ) (rr : RaySheetCounts U p (b::bs) e r) (Mmax : ℕ)
    (cap : BoundedPreparedSectorCap (b::bs).length Mmax)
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
  have deg : 2*l.length-1≤e+l.length := by simp only [l,List.length_cons]; omega
  have each (t : ℝ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (r t:ℤ)+r (t+Real.pi) ≤
      2*(tangentCredit l.length (m t)+(pairedInwardMass q e ρ W.rad t:ℤ)) := by
    have same : m (t+Real.pi)=m t := antipodal_input_multiplicity P (effective_input_angle_ne_zero he) t
    by_cases high : l.length<m t
    · have neg : l.length<m (t+Real.pi) := same ▸ high
      filter_upwards [ray_branch_charge_recovery hp l hb e deg he hi r rr Mmax cap t high (small t) W,
        ray_branch_charge_recovery hp l hb e deg he hi r rr Mmax cap (t+Real.pi) neg (small _) W] with ρ h₁ h₂
      change m t+r t≤2*l.length+2*rayInwardMass q e ρ W.rad (angle t) at h₁
      change m (t+Real.pi)+r (t+Real.pi)≤2*l.length+2*rayInwardMass q e ρ W.rad (angle (t+Real.pi)) at h₂
      simp only [tangentCredit,pairedInwardMass,Nat.cast_add]
      omega
    · have pos : r t≤m t := (rr t).1
      have neg : r (t+Real.pi)≤m (t+Real.pi) := (rr _).1
      exact Eventually.of_forall fun ρ => by unfold tangentCredit; omega
  filter_upwards [analytic_paired_tangent_bound hp b bs hb e hm he hi hk W] with s hs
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

/-- The order-two sector estimate discharges every packet cap at this order. -/
theorem bounded_prepared_sector_two (Mmax : ℕ) : BoundedPreparedSectorCap 2 Mmax := by
  intro A c w hc hw perm hs bs hlen hi iso _ high _
  have len : A.cs.length=2 := by simpa [Finset.length_toList] using perm.length_eq
  exact sector_bound_order_two A c w hc hw perm hs bs hlen hi iso (by omega)


/-- In every order greater than one, the manuscript's branch refinement holds
when no projective tangent has multiplicity greater than d+4. -/
theorem branch_index_of_tangent_le_add_four {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hd : 1<(b::bs).length)
    (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) (hi : IsolatedZero (mixed (b::bs) (asComplex U)))
    {k : ℤ} (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k)
    (r : ℝ→ℕ) (rr : RaySheetCounts U p (b::bs) e r)
    (small : ∀ t, (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0≤(b::bs).length+4) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
      (∀ t, t∈T ↔ t∈Ioo 0 Real.pi ∧ angularInput (p (e+(b::bs).length)) (t+s)=0) ∧
      ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+((b::bs).length:ℤ)) := by
  apply branch_index_of_prepared_sector hp b bs hb e hm he hi hk r rr _ _ small
  intro A c w hc hw perm hs xs hlen hit iso weight high upper
  exact sector_bound_of_mass_add_four A hd c w hc hw perm hs xs hlen hit iso weight high upper

/-- For every isolated analytic order-two mixed output, every permitted choice
of oriented sheet counts satisfies the branch-weighted index inequality. -/
theorem branch_index_order_two (U : ℂ→ℝ) (b c : ℂ) (hU : AnalyticAt ℝ U 0)
    (hb : ‖b‖<1) (hc : ‖c‖<1) (hi : IsolatedZero (mixed [b,c] (asComplex U))) :
    ∃ (p : FormalMultilinearSeries ℝ ℂ ℝ) (e : ℕ) (k : ℤ),
      HasFPowerSeriesAt U p 0 ∧ EffectiveDegree p [b,c] (e+2) ∧ HasLocalIndex (mixed [b,c] (asComplex U)) k ∧
      (∃ r, RaySheetCounts U p [b,c] e r) ∧
      ∀ r, RaySheetCounts U p [b,c] e r → ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
        (∀ t, t∈T ↔ t∈Ioo 0 Real.pi ∧ angularInput (p (e+2)) (t+s)=0) ∧
        ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+2) := by
  obtain ⟨p,hp⟩ := hU
  obtain ⟨M,⟨he,large⟩,_⟩ := exists_unique_effectiveDegree hp [b,c] hi
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt [b,c] hi
  let e := M-2
  change 2<M at large
  have eq : e+2=M := Nat.sub_add_cancel large.le
  have eff : EffectiveDegree p [b,c] (e+2) := eq.symm ▸ he
  have ad : ∀ x∈[b,c], ‖x‖<1 := by simpa using And.intro hb hc
  refine ⟨p,e,k,hp,eff,hk,exists_raySheetCounts hp [b,c] (by simp) ad e eff hi,?_⟩
  intro r rr
  apply branch_index_of_prepared_sector hp b [c] ad e (by change 1≤e; omega) eff hi hk r rr (e+2)
    (bounded_prepared_sector_two (e+2))
  intro t
  let S := inputSlope (p (e+2)) (angle t)
  change S.rootMultiplicity 0≤e+2
  rw [←count_roots]
  exact ((Multiset.count_le_card 0 S.roots).trans S.card_roots').trans (natDegree_inputSlope_le _ _)

end MixedLoewner.Characteristic
