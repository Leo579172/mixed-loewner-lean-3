import MixedLoewner.PairedRayMass

/-! # Passing a homogeneous tangent estimate to analytic packet estimates

The argument principle and the antipodal pairing in §§12 and 23 do not
require a degree cutoff. This module separates that transfer from the
homogeneous estimate, so the full chain and the truncated chain can use
the same argument with their respective proved homogeneous bounds.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator Crossings
open private effective_output_data from MixedLoewner.EffectiveMultiplicityBound

/-- The weighted homogeneous boundary estimate, stated using the actual
open-disk root count of the leading output. This is an intermediate
proposition, not an additional hypothesis in either public main statement. -/
def HomogeneousTangentEstimate (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (l : List ℂ) (e : ℕ) : Prop :=
  let f := angularInput (p (e+l.length))
  let w := (enclosed (initialAngular (outputTaylor p l) e) 1:ℤ)-e
  ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ,
    (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) ∧
    ∑ t ∈ X, tangentCredit l.length (scalarData f (t+s)).1 ≤ 2*(w+(l.length:ℤ))

/-- The previously established full-chain proof supplies this estimate
in its degree range. -/
theorem homogeneousTangentEstimate_high {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (e : ℕ)
    (hm : bs.length≤e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) :
    HomogeneousTangentEstimate p (b::bs) e :=
  effective_disk_multiplicity_bound b bs hb e hm he

theorem analytic_effective_packet_credit_of_disk_credit {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (_hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hdisk : HomogeneousTangentEstimate p (b::bs) e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let f := angularInput (p (e+(b::bs).length))
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ, (∀ t, t ∈ X ↔ t ∈ Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∑ t ∈ X, tangentCredit (b::bs).length (scalarData f (t+s)).1) +
        2*(inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ 2*(k+((b::bs).length:ℤ)) := by
  let l := b::bs
  let q := outputTaylor p l
  obtain ⟨hl,hf⟩ := effective_output_data (p:=p) (l:=l) (e:=e) he
  have measured := analytic_packet_formula_at (p:=q) (e:=e)
    (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l) hl hf hi hk W
  filter_upwards [hdisk] with s hs
  obtain ⟨X,mem,bound⟩ := hs
  refine ⟨X,mem,?_⟩
  filter_upwards [measured] with ρ hρ
  have eq : k=(enclosed (initialAngular q e) 1:ℤ)-e+(inwardMass q e ρ W.rad:ℤ) := hρ.1
  change _ ≤ 2*((enclosed (initialAngular q e) 1:ℤ)-e+(l.length:ℤ)) at bound
  change _ + 2*(inwardMass q e ρ W.rad:ℤ) ≤ 2*(k+(l.length:ℤ))
  omega

theorem analytic_projective_packet_bound_of_disk_credit {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hdisk : HomogeneousTangentEstimate p (b::bs) e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let P := p (e+(b::bs).length)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        (∑ t ∈ Y, tangentCredit (b::bs).length ((inputSlope P (angle (t+s))).rootMultiplicity 0)) +
          (inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ k+((b::bs).length:ℤ) := by
  let P := p (e+(b::bs).length)
  have fn : angularInput P≠0 := effective_input_angle_ne_zero (p:=p) (bs:=b::bs) he
  filter_upwards [analytic_effective_packet_credit_of_disk_credit hp b bs hb e hdisk he hi hk W,avoid_input_zero P fn] with s hs hseam
  obtain ⟨X,mem,bounds⟩ := hs
  have zero (t : ℝ) : angularInput P (t+π)=0 ↔ angularInput P t=0 := by simp [antipode_input]
  obtain ⟨Y,mY,eq⟩ := projective_sum
    (fun t => tangentCredit (b::bs).length (scalarData (angularInput P) t).1)
    hseam zero (fun t => congrArg (tangentCredit _) (antipode_order P fn t)) X mem
  refine ⟨Y,mY,?_⟩
  filter_upwards [bounds] with ρ bound
  change (∑ t ∈ X, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1)+_≤_ at bound
  rw [eq] at bound
  have half : (∑ t ∈ Y, tangentCredit (b::bs).length (scalarData (angularInput P) (t+s)).1) +
      (inwardMass (outputTaylor p (b::bs)) e ρ W.rad:ℤ) ≤ k+((b::bs).length:ℤ) := by omega
  simpa only [angularInput_order_eq_rootMultiplicity P fn] using half

theorem analytic_paired_tangent_bound_of_disk_credit {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (hdisk : HomogeneousTangentEstimate p (b::bs) e) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    let P := p (e+(b::bs).length)
    let q := outputTaylor p (b::bs)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ Y : Finset ℝ,
      (∀ t, t∈Y ↔ t∈Ioo 0 π ∧ angularInput P (t+s)=0) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∑ t ∈ Y,
        (tangentCredit (b::bs).length ((inputSlope P (angle (t+s))).rootMultiplicity 0) +
        (pairedInwardMass q e ρ W.rad (t+s):ℤ)) ≤ k+((b::bs).length:ℤ) := by
  filter_upwards [analytic_projective_packet_bound_of_disk_credit hp b bs hb e hdisk he hi hk W] with s hs
  obtain ⟨Y,mem,bounds⟩ := hs
  refine ⟨Y,mem,?_⟩
  filter_upwards [bounds] with ρ hρ
  rw [Finset.sum_add_distrib]
  have mass := sum_pairedInwardMass_le (outputTaylor p (b::bs)) e ρ W.rad s Y (fun t ht => ((mem t).mp ht).1)
  rw [←Nat.cast_sum]
  exact (add_le_add_left (Int.ofNat_le.mpr mass) _).trans hρ

end MixedLoewner.Analytic
