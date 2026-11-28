import MixedLoewner.CharacteristicSectorTransfer
import MixedLoewner.OutputTangentMultiplicity

/-! Every high multiple tangent of the effective homogeneous input gives
a physical characteristic sector, with no extra symbol-phase premise. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator

theorem high_tangent_sector {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (W : AngularPacketWindow (initialAngular (outputTaylor p bs) e))
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    {ε : ℝ} (hε : 0<ε) :
    let m := (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0
    let u := angle t
    ∃ r : ℝ, 0<r ∧ r<ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput u U)) ρ) r =
        (m:ℤ)-(bs.length:ℤ)-2*(inwardAnalyticCount (analyticAngular (outputTaylor p bs) e ρ) u W.rad:ℤ) := by
  let u := angle t
  let q := outputTaylor p bs
  let Q := initialAngular q e
  let m := (inputSlope (p (e+bs.length)) u).rootMultiplicity 0
  obtain ⟨mass,τ,ht,ph⟩ := output_tangent_contact bs hb e he t high.le
  change Q.roots.count u=m-bs.length at mass
  have hc : 0<Q.roots.count u := by rw [mass]; exact Nat.sub_pos_of_lt high
  have hu : u∈boundaryRoots Q := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hc),angle_norm t⟩
  obtain ⟨_,lower,first⟩ := effectiveDegree_output_order he
  have deg : e+bs.length-bs.length=e := by omega
  rw [deg] at lower
  have first' : ∃ z : ℂ, q e (fun _ => z) ≠ 0 :=
    (congrArg (fun n => ∃ z : ℂ, q n (fun _ => z) ≠ 0) deg).mp first
  have hphase : angularLeading Q e (slopeDirection u)=(τ:ℂ)*rotPrefactor bs u := by
    simpa only [rotPrefactor,mul_div_assoc] using ph
  obtain ⟨r,hr,he',hh⟩ := characteristic_sector_packet hp.analyticAt bs hb
    (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs) lower first' hi W hu D ht hphase hε
  refine ⟨r,hr,he',?_⟩
  filter_upwards [hh] with ρ hρ
  change _ = (Q.roots.count u:ℤ)-_ at hρ
  rw [mass,Int.ofNat_sub high.le] at hρ
  exact hρ

end MixedLoewner.Characteristic
