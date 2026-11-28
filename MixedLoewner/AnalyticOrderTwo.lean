import MixedLoewner.TerminalWaveOrderTwo
import MixedLoewner.TangentSectorRecovery
import MixedLoewner.GlobalTangentRecovery

/-! # The analytic mixed index inequality at differential order two

The prepared ray estimate applies after a rotation and a transverse shear.
It bounds each oriented crossing charge by two. The two corresponding
angular counts therefore cover the entire deficit of the projective line.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

private theorem prepared_two {d : ℕ} (hd : d=2) (A : GermPair)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm (Finset.univ.toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : IsolatedZero (mixed bs (asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (hm : d<A.axisMass) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (fun z => (⟨realInput A.output z,characteristicY c w (realInput A.input) z⟩:ℂ)) ρ) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  subst d
  exact sector_bound_order_two A c w hc hw perm hs bs hlen hi iso hm

/-- The actual, unsheared sector charge is bounded by two minus the number
of real input sheets on its prepared ray, without any restriction on the
total axis mass or its division into real and nonreal sheets. -/
theorem order_two_sheared_sector {F : ℂ→ℝ} (hF : AnalyticAt ℝ F 0)
    (bs : List ℂ) (hd : bs.length=2) (hb : ∀ b∈bs, ‖b‖<1)
    (D : CharacteristicData (fun i=>cayley (bs.get i)))
    (hi : IsolatedZero (mixed bs (asComplex F))) (nH : ¬characteristicH D.c F =ᶠ[𝓝 0] 0)
    (τ : ℝ) (A : GermPair) (cs : A.cs = Finset.univ.toList.map (fun i=>D.c i+τ))
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ tangentShear τ)
    (hH : realInput A.output =ᶠ[𝓝 0] characteristicH D.c F ∘ tangentShear τ)
    (high : bs.length<A.axisMass) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField F) ρ) r ≤ (2:ℤ)-A.axisRealCount := by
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
  obtain ⟨R,hR,bound⟩ := prepared_two hd A (fun i=>D.c i+τ) D.w
    (fun x y h=>D.injective (add_right_cancel h)) D.positive (cs ▸ List.Perm.refl _) D.total l hl iso ip high
  have sh := eventually_chartCharge_tangentShear (sectorField_analytic D hF) nH (sectorField_punctured hF bs hb D hi) τ
  filter_upwards [sh,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r he hr hp
  filter_upwards [he,eventually_sector_charge_congr eq r,bound r hp hr.le] with ρ h₁ h₂ h₃
  have rhs : (bs.length:ℤ)-A.axisRealCount=(2:ℤ)-A.axisRealCount := by omega
  exact h₁.le.trans (h₂.symm.le.trans (h₃.trans_eq rhs))

theorem order_two_ray_recovery {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hd : bs.length=2) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0 ≤
      4+2*rayInwardMass (outputTaylor p bs) e ρ W.rad (angle t) := by
  let l := rotateFactors (angle t) bs
  have hl : l.length=bs.length := by simp [l,rotateFactors]
  have hb' := rotateFactors_admissible _ (angle_norm t) bs hb
  obtain ⟨D⟩ := mixed_characteristic_data (show 0<l.length by omega) l.get (fun i=>hb' _ (List.get_mem _ _))
  obtain ⟨P⟩ := high_tangent_has_preparation hp bs hb e he hi t high W D
  have nH := high_tangent_projection_nonflat hp bs hb e he hi t high W D
  let u' := U-p.partialSum (e+bs.length)
  let F := rotInput (angle t) u'
  obtain ⟨av,out,_⟩ := admissible_rows_of_effective_degree hp he (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)
  have eq := sectorField_rotInput_congr av hp.analyticAt bs hb (angle_norm t) D out
  have eqH : characteristicH D.c F =ᶠ[𝓝 0] characteristicH D.c (rotInput (angle t) U) :=
    eq.mono fun z h=>congrArg Complex.re h
  have hi' := (isolatedZero_congr_germ out).mpr hi
  have iso := mixed_rotInput_isolated av bs hi' (angle_norm t)
  have aF : AnalyticAt ℝ F 0 := rotInput_analytic (by simpa only [mul_zero] using av)
  have B := order_two_sheared_sector aF l (hl.trans hd) hb' D iso (fun h=>nH (eqH.symm.trans h))
    P.shear P.pair P.nodes_eq P.input_eq P.projection_eq (by have := P.mass_eq; omega)
  have bound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ ≤ 2 := by
    filter_upwards [B] with r br
    filter_upwards [br,eventually_sector_charge_congr eq r] with ρ h1 h2
    exact h2.symm.le.trans (h1.trans (by omega))
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp bound
  obtain ⟨δ,hpos,hlt,charge⟩ := high_tangent_sector hp bs hb e he hi t high W D hε
  have upper := hδ ⟨by simpa [Real.dist_eq,abs_of_pos hpos] using hlt,hpos⟩
  have mem := ((antipodal_output_contact bs hb e he t high.le (angle t) (Or.inl rfl)).2.1).mpr high
  filter_upwards [charge,upper] with ρ h1 h2
  rw [rayInwardMass,if_pos mem]
  omega

/-- The local index of any isolated analytic mixed output of order two is at least minus two. -/
theorem mixed_index_bound_order_two (U : ℂ→ℝ) (b c : ℂ) (hU : AnalyticAt ℝ U 0)
    (hb : ‖b‖<1) (hc : ‖c‖<1) (hi : IsolatedZero (mixed [b,c] (asComplex U))) :
    ∃ k : ℤ, HasLocalIndex (mixed [b,c] (asComplex U)) k ∧ -2≤k := by
  obtain ⟨p,hp⟩ := hU
  obtain ⟨M,⟨he,hm⟩,_⟩ := exists_unique_effectiveDegree hp [b,c] hi
  let e := M-[b,c].length
  have ee : e+[b,c].length=M := Nat.sub_add_cancel hm.le
  rw [←ee] at he
  have allb : ∀ x∈[b,c], ‖x‖<1 := by simpa using And.intro hb hc
  apply mixed_bound_of_high_tangent_recovery hp b [c] allb e he hi
  intro t
  dsimp only
  intro _ high
  let m := (inputSlope (p (e+[b,c].length)) (angle t)).rootMultiplicity 0
  have h : [b,c].length<m := by omega
  have same := antipodal_input_multiplicity (p (e+[b,c].length)) (effective_input_angle_ne_zero he) t
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p [b,c]) e) (by norm_num : (0:ℝ)<1)
  refine ⟨W,Eventually.frequently ?_⟩
  filter_upwards [order_two_ray_recovery hp [b,c] rfl allb e he hi t h W,
    order_two_ray_recovery hp [b,c] rfl allb e he hi (t+Real.pi) (same ▸ h) W] with ρ h₁ h₂
  rw [same] at h₂
  unfold pairedInwardMass
  simp only [List.length_cons,List.length_nil] at *
  omega

end MixedLoewner.Characteristic
