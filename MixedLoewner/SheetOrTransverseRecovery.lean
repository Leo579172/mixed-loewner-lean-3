import MixedLoewner.TransverseTangentRecovery
import MixedLoewner.TangentSectorRecovery

/-! # Two criteria on the same high tangent

Checking each high tangent by either a next-coefficient calculation or
real Puiseux sheet counts gives the mixed bound for the actual analytic
input. The choice of method, shear and preparation may depend on the line. -/

noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator Characteristic

/-- Some pair of true preparations on the opposite rays has enough real
sheets above the operator order to cover the negative tangent contribution. -/
def HighTangentSheetRecovery (u : ℂ → ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (l : List ℂ) (e : ℕ) (t : ℝ) : Prop :=
  let m (s : ℝ) := (inputSlope (p (e+l.length)) (angle s)).rootMultiplicity 0
  let v := u-p.partialSum (e+l.length)
  ∃ (D : (s : ℝ) → CharacteristicData (fun i=>cayley ((rotateFactors (angle s) l).get i)))
    (P : TangentSheetPreparation (rotInput (angle t) v) (D t).c (m t))
    (Q : TangentSheetPreparation (rotInput (angle (t+π)) v) (D (t+π)).c (m (t+π))),
    m t ≤ 2*l.length+(P.pair.axisRealCount-l.length)+(Q.pair.axisRealCount-l.length)

private theorem pair_recovers_of_sheet_or_transverse {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) (t : ℝ)
    (high : 2*(b::bs).length<(inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0)
    (localData : (nextRayCoefficient (outputTaylor p (b::bs)) e (angle t)).im ≠ 0 ∨
      HighTangentSheetRecovery u p (b::bs) e t)
    (W : AngularPacketWindow (initialAngular (outputTaylor p (b::bs)) e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 ≤
      2*(b::bs).length+pairedInwardMass (outputTaylor p (b::bs)) e ρ W.rad t := by
  have high' : (b::bs).length<(inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 := by omega
  rcases localData with transverse|⟨D,P,Q,sheets⟩
  · filter_upwards [paired_mass_eq_of_transverse_next hp (b::bs) hb e he hi t high' transverse W] with ρ eq
    rw [eq]; omega
  · change (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 ≤
      2*(b::bs).length+(P.pair.axisRealCount-(b::bs).length)+(Q.pair.axisRealCount-(b::bs).length) at sheets
    filter_upwards [paired_real_sheet_excess hp (b::bs) (by simp) hb e he hi t high' W D P Q] with ρ bound
    omega

/-- An analytic mixed bound with no fixed choice of criterion across its high tangents. -/
theorem mixed_bound_of_sheet_or_transverse {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u)))
    (control : ∀ t : ℝ, angularInput (p (e+(b::bs).length)) t=0 →
      2*(b::bs).length < (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0 →
      (nextRayCoefficient (outputTaylor p (b::bs)) e (angle t)).im ≠ 0 ∨
      HighTangentSheetRecovery u p (b::bs) e t) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_high_tangent_recovery hp b bs hb e he hi
  intro t
  dsimp only
  intro zero high
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p (b::bs)) e) (by norm_num : (0:ℝ)<1)
  exact ⟨W,(pair_recovers_of_sheet_or_transverse hp b bs hb e he hi t high (control t zero high) W).frequently⟩

/-- A hypothetical bad line persists after restricting to the transversely
degenerate lines on which every real-sheet preparation falls short. -/
theorem exists_unrecovered_degenerate_tangent_of_bad_index {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) (bad : k < -((b::bs).length:ℤ)) :
    let l := b::bs
    let P := p (e+l.length)
    let q := outputTaylor p l
    ∃ t : ℝ, angularInput P t=0 ∧ (nextRayCoefficient q e (angle t)).im=0 ∧
      ¬HighTangentSheetRecovery u p l e t ∧ ∃ a : ℕ,
      2*l.length+a < (inputSlope P (angle t)).rootMultiplicity 0 ∧
      ∀ W : AngularPacketWindow (initialAngular q e), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        pairedInwardMass q e ρ W.rad t=a := by
  obtain ⟨t,zero,a,low,stable⟩ := exists_unrecovered_tangent_of_bad_index hp b bs hb e hm he hi hk bad
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p (b::bs)) e) (by norm_num : (0:ℝ)<1)
  have fail : ¬((nextRayCoefficient (outputTaylor p (b::bs)) e (angle t)).im≠0 ∨
      HighTangentSheetRecovery u p (b::bs) e t) := by
    intro good
    have h := pair_recovers_of_sheet_or_transverse hp b bs hb e he hi t (by omega) good W
    obtain ⟨ρ,bound,eq⟩ := (h.and (stable W)).exists
    rw [eq] at bound
    omega
  exact ⟨t,zero,not_ne_iff.mp (fun h => fail (Or.inl h)),fun h => fail (Or.inr h),a,low,stable⟩

/-- Only the remaining tangents need a new local comparison: the next
coefficient has zero imaginary part and every true pair of preparations
has insufficient real-sheet excess. All test inputs are normalized
polynomials with vanishing Taylor coefficients below the effective term. -/
def ResidualPolynomialTangentRecovery : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (tail : List ℂ), tail≠[] → (∀ b∈tail, ‖b‖<1) →
    let l := (0:ℂ)::tail
    let u := polynomialInput terms
    IsolatedZero (mixed l (asComplex u)) →
    ∀ p, HasFPowerSeriesAt u p 0 → ∀ e : ℕ, l.length<e →
    (∀ j<e+l.length, p j=0) → EffectiveDegree p l (e+l.length) → ∀ t : ℝ,
    let P := p (e+l.length)
    let q := outputTaylor p l
    let m := (inputSlope P (angle t)).rootMultiplicity 0
    angularInput P t=0 → 2*l.length<m →
    (nextRayCoefficient q e (angle t)).im=0 → ¬HighTangentSheetRecovery u p l e t →
      ∃ W : AngularPacketWindow (initialAngular q e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
        m ≤ 2*l.length+pairedInwardMass q e ρ W.rad t

theorem mixedIndexBound_of_residual_polynomial_tangent_recovery
    (recover : ResidualPolynomialTangentRecovery) : MixedIndexBound := by
  classical
  apply mixedIndexBound_of_normalized_polynomial_tangent_recovery
  intro terms tail nonempty admissible
  dsimp only
  intro hi p hp e hd lower he t
  intro hz high
  let l := (0:ℂ)::tail
  have hb : ∀ a∈l, ‖a‖<1 := by
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · simp [h]
    · exact admissible a h
  by_cases good : (nextRayCoefficient (outputTaylor p l) e (angle t)).im≠0 ∨
      HighTangentSheetRecovery (polynomialInput terms) p l e t
  · obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p l) e) (by norm_num : (0:ℝ)<1)
    exact ⟨W,(pair_recovers_of_sheet_or_transverse hp 0 tail hb e he hi t high good W).frequently⟩
  · exact recover terms tail nonempty admissible hi p hp e hd lower he t hz high
      (not_ne_iff.mp (fun h => good (Or.inl h))) (fun h => good (Or.inr h))

end MixedLoewner.Analytic
