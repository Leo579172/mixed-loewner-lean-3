import MixedLoewner.StableRayMass
import MixedLoewner.HighTangentSector
import MixedLoewner.AntipodalOutputContact
import MixedLoewner.AnalyticFiniteReduction
import MixedLoewner.SingleFactorIndex

/-! # Exact obstruction supported on the high real tangents
The inward multiplicity of each boundary ray is a single integer, independent
of the auxiliary window and small radius. An exact index test retains the
contributions of directions outside the high tangents. -/
noncomputable section
open Set Filter Complex Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator Characteristic

/-- The eventual inward count, simultaneously over all admissible windows.
The default only applies outside the hypotheses of the specification. -/
def stableRayCount (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∀ W : AngularPacketWindow (initialAngular p e),
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, inwardAnalyticCount (analyticAngular p e ρ) u W.rad=n
    then h.choose else 0

theorem stableRayCount_spec {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ,p j (fun _=>z)=0)
    (first : ∃ z : ℂ,p e (fun _=>z)≠0) (hi : IsolatedZero f) {u : ℂ}
    (hu : u∈boundaryRoots (initialAngular p e)) (W : AngularPacketWindow (initialAngular p e)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, inwardAnalyticCount (analyticAngular p e ρ) u W.rad=stableRayCount p e u := by
  classical
  obtain ⟨n,h⟩ := eventually_constant_inward_count hp lo first hi W hu
  obtain ⟨k,hk,_⟩ := exists_unique_localIndex_of_analyticAt hp.analyticAt hi
  have ex : ∃ n : ℕ, ∀ V : AngularPacketWindow (initialAngular p e),
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, inwardAnalyticCount (analyticAngular p e ρ) u V.rad=n := by
    refine ⟨n,fun V => ?_⟩
    filter_upwards [inward_count_windows_eq hp lo first hi hk V W hu,h] with ρ he hn
    exact he.trans hn
  simpa only [stableRayCount,dif_pos ex] using ex.choose_spec W

theorem index_eq_sum_stableRayCount {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ,p j (fun _=>z)=0)
    (first : ∃ z : ℂ,p e (fun _=>z)≠0) (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k) :
    k = (enclosed (initialAngular p e) 1:ℤ)-e+
      ∑ u ∈ boundaryRoots (initialAngular p e), (stableRayCount p e u:ℤ) := by
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular p e) (by norm_num : (0:ℝ)<1)
  have all := (eventually_all_finset (boundaryRoots (initialAngular p e))).mpr
    (fun u hu => stableRayCount_spec hp lo first hi hu W)
  obtain ⟨ρ,⟨hw,_⟩,hc⟩ := ((analytic_packet_formula_at hp lo first hi hk W).and all).exists
  simpa only [Finset.sum_congr rfl hc,Nat.cast_sum] using hw

/-- Oriented boundary rays of the first effective output that come from a real
input tangent of multiplicity strictly greater than twice the operator order. -/
def highTangentRays (p : FormalMultilinearSeries ℝ ℂ ℝ) (bs : List ℂ) (e : ℕ) : Finset ℂ :=
  (boundaryRoots (initialAngular (outputTaylor p bs) e)).filter
    (fun u => 2*bs.length < (inputSlope (p (e+bs.length)) u).rootMultiplicity 0)

/-- Limiting signed charge on a ray. At a high tangent this is exactly the
sum of signed crossings of the physical characteristic field. -/
def limitingRayCharge (q : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) : ℤ :=
  ((initialAngular q e).roots.count u:ℤ)-2*(stableRayCount q e u:ℤ)

private theorem outputOrder {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {e : ℕ}
    (he : EffectiveDegree p bs (e+bs.length)) :
    (∀ j<e, ∀ z : ℂ,outputTaylor p bs j (fun _=>z)=0) ∧
      ∃ z : ℂ,outputTaylor p bs e (fun _=>z)≠0 := by
  obtain ⟨_,hl,hf⟩ := effectiveDegree_output_order he
  let P (n : ℕ) := ∃ z : ℂ,outputTaylor p bs n (fun _=>z)≠0
  have eq : e+bs.length-bs.length=e := by omega
  rw [eq] at hl
  exact ⟨hl,(congrArg P eq).mp hf⟩

theorem highRayCharge_on_sector {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length))
    (hi : IsolatedZero (mixed bs (asComplex U))) (t : ℝ)
    (high : bs.length<(inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0)
    (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) bs).get i)))
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ r<ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      chartCharge (physicalSector (D.sectorField (rotInput (angle t) U)) ρ) r =
        limitingRayCharge (outputTaylor p bs) e (angle t) := by
  let q := outputTaylor p bs
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  obtain ⟨r,hr,hrε,sector⟩ := high_tangent_sector hp bs hb e he hi t high W D hε
  have hu := (output_boundary_iff bs hb e he t high.le).mpr high
  obtain ⟨lo,first⟩ := outputOrder he
  have stable := stableRayCount_spec (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs)
    lo first hi hu W
  have mass := (output_tangent_contact bs hb e he t high.le).1
  refine ⟨r,hr,hrε,?_⟩
  filter_upwards [sector,stable] with ρ hc hs
  change inwardAnalyticCount (analyticAngular (outputTaylor p bs) e ρ) (angle t) W.rad =
    stableRayCount (outputTaylor p bs) e (angle t) at hs
  simpa only [limitingRayCharge,mass,Int.ofNat_sub high.le,hs] using hc

/-- The complement counts contribute with a positive sign to the available
budget. Every quantity in this predicate is intrinsic to the prescribed
formal Taylor series and operator. -/
def HighRayChargeBound (p : FormalMultilinearSeries ℝ ℂ ℝ) (bs : List ℂ) (e : ℕ) : Prop :=
  let q := outputTaylor p bs
  let Q := initialAngular q e
  let H := highTangentRays p bs e
  ∑ u ∈ H, limitingRayCharge q e u ≤
    2*((enclosed Q 1:ℤ)-e+bs.length+∑ u ∈ boundaryRoots Q \ H,(stableRayCount q e u:ℤ))+
      ∑ u ∈ H,(Q.roots.count u:ℤ)

theorem index_bound_iff_highRayChargeBound {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (bs : List ℂ) (e : ℕ)
    (he : EffectiveDegree p bs (e+bs.length)) (hi : IsolatedZero (mixed bs (asComplex U)))
    {k : ℤ} (hk : HasLocalIndex (mixed bs (asComplex U)) k) :
    -(bs.length:ℤ)≤k ↔ HighRayChargeBound p bs e := by
  classical
  let q := outputTaylor p bs
  let Q := initialAngular q e
  let H := highTangentRays p bs e
  let n (u : ℂ) : ℤ := stableRayCount q e u
  have sub : H ⊆ boundaryRoots Q := Finset.filter_subset _ _
  have partition := Finset.sum_sdiff sub (f:=n)
  obtain ⟨lo,first⟩ := outputOrder he
  have eq := index_eq_sum_stableRayCount (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs)
    lo first hi hk
  change k=(enclosed Q 1:ℤ)-e+∑ u∈boundaryRoots Q,n u at eq
  change _ ↔ ∑ u∈H,((Q.roots.count u:ℤ)-2*n u) ≤
    2*((enclosed Q 1:ℤ)-e+bs.length+∑ u∈boundaryRoots Q \ H,n u)+∑ u∈H,(Q.roots.count u:ℤ)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  omega

/-- A ray belongs to the obstruction precisely when its input line has
multiplicity greater than twice the order. Both orientations occur. -/
theorem mem_highTangentRays {p : FormalMultilinearSeries ℝ ℂ ℝ} (bs : List ℂ)
    (hb : ∀ a∈bs, ‖a‖<1) (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ) :
    angle t∈highTangentRays p bs e ↔
      2*bs.length < (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0 := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hm
    have high : bs.length < (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0 := by omega
    exact Finset.mem_filter.mpr ⟨(output_boundary_iff bs hb e he t high.le).mpr high,hm⟩

theorem antipodal_highTangentRays {p : FormalMultilinearSeries ℝ ℂ ℝ} (bs : List ℂ)
    (hb : ∀ a∈bs, ‖a‖<1) (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ) :
    angle (t+Real.pi) ∈ highTangentRays p bs e ↔ angle t ∈ highTangentRays p bs e := by
  rw [mem_highTangentRays bs hb e he,mem_highTangentRays bs hb e he,
    antipodal_input_multiplicity (p (e+bs.length)) (effective_input_angle_ne_zero he) t]

/-- A finite-polynomial test for the unrestricted analytic inequality. Its
only tested inputs have at least two factors, insufficient strict interior
roots in the first output, and a line of multiplicity exceeding twice the
operator order. -/
def PolynomialHighRayChargeBound : Prop :=
  ∀ (terms : List (ℝ×ℕ×ℕ)) (bs : List ℂ), 2≤bs.length → (∀ b∈bs, ‖b‖<1) →
    IsolatedZero (mixed bs (asComplex (polynomialInput terms))) →
    ∀ p : FormalMultilinearSeries ℝ ℂ ℝ, HasFPowerSeriesAt (polynomialInput terms) p 0 →
    ∀ e : ℕ, EffectiveDegree p bs (e+bs.length) →
    bs.length+enclosed (initialAngular (outputTaylor p bs) e) 1<e →
    (highTangentRays p bs e).Nonempty → HighRayChargeBound p bs e

theorem mixedIndexBound_iff_polynomialHighRayChargeBound :
    MixedIndexBound ↔ PolynomialHighRayChargeBound := by
  constructor
  · intro bound terms bs hlen hb hi p hp e he _ _
    have pos : 0<bs.length := by omega
    obtain ⟨k,hk,hbnd⟩ := bound _ bs hp.analyticAt (List.length_pos_iff.mp pos) hb hi
    exact (index_bound_iff_highRayChargeBound hp bs e he hi hk).mp hbnd
  · intro tests
    apply analytic_mixed_iff_polynomial.mpr
    intro terms bs hn hb hi
    have ana := polynomialInput_analyticAt terms 0
    by_cases one : bs.length=1
    · exact mixed_bound_of_length_one ana one hb hi
    have len : 2≤bs.length := by have h := List.length_pos_iff.mpr hn; omega
    obtain ⟨p,hp⟩ := ana
    obtain ⟨M,⟨eff,hM⟩,_⟩ := exists_unique_effectiveDegree hp bs hi
    obtain ⟨e,rfl⟩ : ∃ e, M=e+bs.length := ⟨M-bs.length,by omega⟩
    by_cases few : bs.length+enclosed (initialAngular (outputTaylor p bs) e) 1<e
    · by_cases high : (highTangentRays p bs e).Nonempty
      · obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt bs hi
        exact ⟨k,hk,(index_bound_iff_highRayChargeBound hp bs e eff hi hk).mpr
          (tests terms bs len hb hi p hp e eff few high)⟩
      · cases bs with
        | nil => exact (hn rfl).elim
        | cons b xs =>
          apply mixed_bound_of_tangent_orders_le_twice hp b xs hb eff hi
          intro t _
          rw [angularInput_order_eq_rootMultiplicity _ (effective_input_angle_ne_zero eff)]
          apply le_of_not_gt
          exact fun h => high ⟨_,(mem_highTangentRays (b::xs) hb e eff t).mpr h⟩
    · obtain ⟨lo,first⟩ := outputOrder eff
      exact mixed_bound_of_interior_count bs
        (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs) lo first hi (le_of_not_gt few)

end MixedLoewner.Analytic
