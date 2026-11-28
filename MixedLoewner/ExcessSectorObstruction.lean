import MixedLoewner.AnalyticOrderTwo
import MixedLoewner.HigherJetProjectiveBound

/-! # A single oriented sector witnessing a hypothetical analytic violation

The line, the ray and the excess integer can all be fixed before the
aperture. Every sufficiently narrow range of apertures then contains one
on which the physical signed crossing charge has that exact value.
-/
noncomputable section
open Complex Real Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator

private theorem stable_ray {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (l : List ℂ) (e : ℕ) (he : EffectiveDegree p l (e+l.length))
    (hi : IsolatedZero (mixed l (asComplex U))) {k : ℤ} (hk : HasLocalIndex (mixed l (asComplex U)) k)
    (v : ℂ) (mem : v∈boundaryRoots (initialAngular (outputTaylor p l) e)) :
    ∃ a : ℕ, ∀ W : AngularPacketWindow (initialAngular (outputTaylor p l) e), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      rayInwardMass (outputTaylor p l) e ρ W.rad v=a := by
  obtain ⟨_,lo,first⟩ := effectiveDegree_output_order he
  have eq : e+l.length-l.length=e := by omega
  change (∃ z : ℂ, outputTaylor p l (e+l.length-l.length) (fun _=>z)≠0) at first
  rw [eq] at first
  let q := outputTaylor p l
  have series := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l
  have lower (j : ℕ) (hj : j<e) := lo j (eq.symm ▸ hj)
  obtain ⟨V,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  obtain ⟨a,ha⟩ := eventually_constant_inward_count series lower first hi V mem
  refine ⟨a,fun W=>?_⟩
  filter_upwards [inward_count_windows_eq series lower first hi hk W V mem,ha] with ρ h1 h2
  simpa only [rayInwardMass,if_pos mem] using h1.trans h2

theorem excess_sector_of_bad_index {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ x∈b::bs, ‖x‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k) (bad : k < -((b::bs).length:ℤ)) :
    let l := b::bs
    let P := p (e+l.length)
    3≤l.length ∧ ∃ t : ℝ, ∃ a : ℕ,
      2*l.length+2*a<(inputSlope P (angle t)).rootMultiplicity 0 ∧
      ∀ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) l).get i))) (ε : ℝ), 0<ε →
        ∃ δ : ℝ, 0<δ ∧ δ<ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
          chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) δ =
          ((inputSlope P (angle t)).rootMultiplicity 0:ℤ)-(l.length:ℤ)-2*(a:ℤ) := by
  let l := b::bs
  let q := outputTaylor p l
  let P := p (e+l.length)
  let m (t : ℝ) := (inputSlope P (angle t)).rootMultiplicity 0
  have hd : 3≤l.length := by
    cases bs with
    | nil =>
      obtain ⟨j,hj,low⟩ := mixed_bound_of_length_one hp.analyticAt (by rfl : [b].length=1) hb hi
      have eq := localIndex_unique hk hj
      norm_num at bad low
      omega
    | cons c tail =>
      cases tail with
      | nil =>
        obtain ⟨j,hj,low⟩ := mixed_index_bound_order_two U b c hp.analyticAt (hb _ (by simp)) (hb _ (by simp)) hi
        have eq := localIndex_unique hk hj
        norm_num at bad
        omega
      | cons d ds => simp [l]
  refine ⟨hd,?_⟩
  have ord := (index_bounds_by_effective_degree hp he hi hk).1
  have hm : bs.length≤e := by
    simp only [List.length_cons,Nat.add_sub_cancel] at ord bad
    omega
  obtain ⟨t,_,A,deficit,st⟩ := exists_unrecovered_tangent_of_bad_index hp b bs hb e hm he hi hk bad
  change 2*l.length+A<m t at deficit
  have same : m (t+π)=m t := antipodal_input_multiplicity P (effective_input_angle_ne_zero he) t
  have high (s : ℝ) (h : l.length<m s) := ((antipodal_output_contact l hb e he s h.le (angle s) (Or.inl rfl)).2.1).mpr h
  obtain ⟨a,ap⟩ := stable_ray hp l e he hi hk (angle t) (high t (by omega))
  obtain ⟨c,an⟩ := stable_ray hp l e he hi hk (angle (t+π)) (high _ (by omega))
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  obtain ⟨ρ,hA,hp',hn'⟩ := ((st W).and ((ap W).and (an W))).exists
  change rayInwardMass q e ρ W.rad (angle t)+rayInwardMass q e ρ W.rad (angle (t+π))=A at hA
  rw [hp',hn'] at hA
  have one : ∃ s : ℝ, ∃ n : ℕ, 2*l.length+2*n<m s ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, rayInwardMass q e r W.rad (angle s)=n := by
    by_cases good : 2*l.length+2*a<m t
    · exact ⟨t,a,good,ap W⟩
    · exact ⟨t+π,c,by omega,an W⟩
  obtain ⟨s,n,low,stable⟩ := one
  refine ⟨s,n,low,fun D ε hε=>?_⟩
  have hs : l.length<m s := by omega
  obtain ⟨δ,hδ,hle,hh⟩ := high_tangent_sector hp l hb e he hi s hs W D hε
  refine ⟨δ,hδ,hle,?_⟩
  filter_upwards [hh,stable] with r hx hy
  change rayInwardMass (outputTaylor p l) e r W.rad (angle s)=n at hy
  rw [rayInwardMass,if_pos (high s hs)] at hy
  rwa [hy] at hx

end MixedLoewner.Characteristic
