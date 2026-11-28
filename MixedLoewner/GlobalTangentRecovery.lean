import MixedLoewner.StableRayMass
import MixedLoewner.AnalyticFiniteReduction
import MixedLoewner.Normalization
import MixedLoewner.SingleFactorIndex
import MixedLoewner.AdmissibleInputRows

/-! # A persistent two-ray obstruction for any counterexample

A local index below the mixed bound forces one fixed tangent line of the first
effective input to have multiplicity greater than twice the operator order.
The sum of its two inward counts is then strictly less than that excess,
at every sufficiently small physical radius for each admissible window.
The polynomial reduction allows a proposed local comparison to use a window
and a sequence of radii chosen separately for each line. -/

noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

private theorem rayInwardMass_stable {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (first : ∃ z : ℂ, p e (fun _=>z)≠0) (hi : IsolatedZero f) {k : ℤ}
    (hk : HasLocalIndex f k) (u : ℂ) :
    ∃ a : ℕ, ∀ W : AngularPacketWindow (initialAngular p e), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      rayInwardMass p e ρ W.rad u=a := by
  classical
  by_cases mem : u∈boundaryRoots (initialAngular p e)
  · obtain ⟨A,_⟩ := exists_packetWindow (initialAngular p e) (by norm_num : (0:ℝ)<1)
    obtain ⟨a,ha⟩ := eventually_constant_inward_count hp lo first hi A mem
    refine ⟨a, fun W => ?_⟩
    filter_upwards [inward_count_windows_eq hp lo first hi hk W A mem, ha] with ρ hW hA
    simpa only [rayInwardMass, if_pos mem] using hW.trans hA
  · exact ⟨0, fun _ => Eventually.of_forall (fun _ => if_neg mem)⟩

/-- A unique count for the two rays, independent of the admissible window. -/
theorem stable_paired_inward_mass {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (first : ∃ z : ℂ, p e (fun _=>z)≠0) (hi : IsolatedZero f) {k : ℤ}
    (hk : HasLocalIndex f k) (t : ℝ) :
    ∃! a : ℕ, ∀ W : AngularPacketWindow (initialAngular p e), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      pairedInwardMass p e ρ W.rad t=a := by
  obtain ⟨a,ha⟩ := rayInwardMass_stable hp lo first hi hk (angle t)
  obtain ⟨b,hb⟩ := rayInwardMass_stable hp lo first hi hk (angle (t+π))
  have hab (W : AngularPacketWindow (initialAngular p e)) :
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, pairedInwardMass p e ρ W.rad t=a+b := by
    filter_upwards [ha W,hb W] with ρ a' b'
    exact congrArg₂ (· + ·) a' b'
  refine ⟨a+b,hab,?_⟩
  intro c hc
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular p e) (by norm_num : (0:ℝ)<1)
  obtain ⟨_,c',ab'⟩ := ((hc W).and (hab W)).exists
  exact c'.symm.trans ab'

private theorem effective_stable_pair {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (l : List ℂ) (e : ℕ)
    (he : EffectiveDegree p l (e+l.length)) (hi : IsolatedZero (mixed l (asComplex u)))
    {k : ℤ} (hk : HasLocalIndex (mixed l (asComplex u)) k) (t : ℝ) :
    ∃ a : ℕ, ∀ W : AngularPacketWindow (initialAngular (outputTaylor p l) e),
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, pairedInwardMass (outputTaylor p l) e ρ W.rad t=a := by
  obtain ⟨_,lo,first⟩ := effectiveDegree_output_order he
  have eq : e+l.length-l.length=e := by omega
  change (∃ z : ℂ, outputTaylor p l (e+l.length-l.length) (fun _=>z)≠0) at first
  rw [eq] at first
  exact (stable_paired_inward_mass (mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l)
    (fun j hj => lo j (eq.symm ▸ hj)) first hi hk t).exists

/-- A negative index gap must persist on one actual projective tangent.
The single line and its inward count are chosen before the window and radius. -/
theorem exists_unrecovered_tangent_of_bad_index {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) (bad : k < -((b::bs).length:ℤ)) :
    let P := p (e+(b::bs).length)
    let q := outputTaylor p (b::bs)
    ∃ t : ℝ, angularInput P t=0 ∧ ∃ a : ℕ,
      2*(b::bs).length+a < (inputSlope P (angle t)).rootMultiplicity 0 ∧
      ∀ W : AngularPacketWindow (initialAngular q e), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        pairedInwardMass q e ρ W.rad t=a := by
  classical
  let l := b::bs
  let P := p (e+l.length)
  let q := outputTaylor p l
  obtain ⟨W,_⟩ := exists_packetWindow (initialAngular q e) (by norm_num : (0:ℝ)<1)
  obtain ⟨s,Y,hY,hbound⟩ := (analytic_paired_tangent_bound hp b bs hb e hm he hi hk W).exists
  choose n hn using effective_stable_pair hp l e he hi hk
  obtain ⟨ρ,bound,eq⟩ := (hbound.and ((Filter.eventually_all_finset Y).mpr
    (fun t _ => hn (t+s) W))).exists
  by_contra h
  have positive (t : ℝ) (ht : t∈Y) :
      0≤tangentCredit l.length ((inputSlope P (angle (t+s))).rootMultiplicity 0)+
        (pairedInwardMass q e ρ W.rad (t+s):ℤ) := by
    have hz := ((hY t).mp ht).2
    have enough : (inputSlope P (angle (t+s))).rootMultiplicity 0≤2*l.length+n (t+s) := by
      by_contra! high
      exact h ⟨t+s,hz,n (t+s),high,hn (t+s)⟩
    rw [eq t ht]
    unfold tangentCredit
    omega
  have sgn := Finset.sum_nonneg positive
  change (∑ t∈Y, (tangentCredit l.length ((inputSlope P (angle (t+s))).rootMultiplicity 0)+
    (pairedInwardMass q e ρ W.rad (t+s):ℤ))) ≤ k+(l.length:ℤ) at bound
  change k < -(l.length:ℤ) at bad
  omega

/-- A criterion for a single analytic germ at arbitrary mixed order and degree.
A separate window and a sequence of arbitrarily small radii suffices for each
tangent of multiplicity greater than twice the operator order. -/
theorem mixed_bound_of_high_tangent_recovery {u : ℂ → ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt u p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u)))
    (recover : ∀ t : ℝ,
      let P := p (e+(b::bs).length)
      let m := (inputSlope P (angle t)).rootMultiplicity 0
      let q := outputTaylor p (b::bs)
      angularInput P t=0 → 2*(b::bs).length<m →
        ∃ W : AngularPacketWindow (initialAngular q e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
          m ≤ 2*(b::bs).length+pairedInwardMass q e ρ W.rad t) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  by_cases low : e ≤ (b::bs).length
  · exact mixed_bound_of_effective_degree_le_two_order hp he (by omega) hi
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt (b::bs) hi
  refine ⟨k,hk,le_of_not_gt (fun bad => ?_)⟩
  obtain ⟨t,hzero,a,deficit,stable⟩ := exists_unrecovered_tangent_of_bad_index hp b bs hb e
    (by simp only [List.length_cons] at low; omega) he hi hk bad
  obtain ⟨W,freq⟩ := recover t hzero (by omega)
  obtain ⟨ρ,enough,eq⟩ := (freq.and_eventually (stable W)).exists
  rw [eq] at enough
  omega

/-- Sufficient local problem posed entirely for finite polynomial inputs.
Each tangent may be tested with its own packet window, at arbitrarily small
positive radii, with no simultaneous choice between different lines. -/
def PolynomialTangentRecovery : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (b : ℂ) (bs : List ℂ), (∀ v∈b::bs, ‖v‖<1) →
    IsolatedZero (mixed (b::bs) (asComplex (polynomialInput terms))) →
    ∀ p, HasFPowerSeriesAt (polynomialInput terms) p 0 → ∀ e : ℕ, (b::bs).length<e →
    EffectiveDegree p (b::bs) (e+(b::bs).length) → ∀ t : ℝ,
    let P := p (e+(b::bs).length)
    let q := outputTaylor p (b::bs)
    let m := (inputSlope P (angle t)).rootMultiplicity 0
    angularInput P t=0 → 2*(b::bs).length<m →
      ∃ W : AngularPacketWindow (initialAngular q e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
        m ≤ 2*(b::bs).length+pairedInwardMass q e ρ W.rad t

theorem mixedIndexBound_of_polynomial_tangent_recovery (recover : PolynomialTangentRecovery) :
    MixedIndexBound := by
  apply analytic_mixed_iff_polynomial.mpr
  intro terms bs hn hb hi
  cases bs with
  | nil => exact (hn rfl).elim
  | cons b bs =>
    let l := b::bs
    obtain ⟨p,hp⟩ := polynomialInput_analyticAt terms 0
    obtain ⟨M,⟨he,_⟩,_⟩ := exists_unique_effectiveDegree hp l hi
    by_cases small : M≤2*l.length
    · exact mixed_bound_of_effective_degree_le_two_order hp he small hi
    obtain ⟨e,rfl⟩ : ∃ e, M=e+l.length := ⟨M-l.length,by omega⟩
    have high : l.length<e := by omega
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hp.analyticAt l hi
    refine ⟨k,hk,?_⟩
    by_contra! bad
    obtain ⟨t,hzero,a,low,stable⟩ := exists_unrecovered_tangent_of_bad_index hp b bs hb e
      (by change bs.length+1<e at high; omega)
      he hi hk bad
    obtain ⟨W,freq⟩ := recover terms b bs hb hi p hp e high he t hzero (by omega)
    obtain ⟨ρ,enough,eq⟩ := (freq.and_eventually (stable W)).exists
    rw [eq] at enough
    omega

private theorem polynomialInput_sub_partialSum (terms : List (ℝ × ℕ × ℕ))
    (p : FormalMultilinearSeries ℝ ℂ ℝ) (M : ℕ) :
    ∃ ts, polynomialInput ts=polynomialInput terms-p.partialSum M := by
  obtain ⟨rest,hrest⟩ := exists_polynomialInput_partialSum p M
  let neg (v : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ := (-v.1,v.2)
  have hneg (xs : List (ℝ × ℕ × ℕ)) (z : ℂ) : polynomialInput (xs.map neg) z = -polynomialInput xs z := by
    induction xs with
    | nil => simp [polynomialInput]
    | cons x xs ih =>
      simpa [polynomialInput, neg, List.map_map, Function.comp_def, add_comm] using
        congrArg (fun r : ℝ => -(x.1 * z.re ^ x.2.1 * z.im ^ x.2.2)+r) ih
  refine ⟨terms++rest.map neg,?_⟩
  funext z
  change polynomialInput (terms++rest.map neg) z = polynomialInput terms z-p.partialSum M z
  have add : polynomialInput (terms++rest.map neg) z=polynomialInput terms z+polynomialInput (rest.map neg) z := by
    simp [polynomialInput]
  rw [add,hneg,hrest,sub_eq_add_neg]

/-- It is enough to treat true first homogeneous terms: all lower
coefficients of the tested input series vanish, the first operator parameter
is zero, and at least one more factor is present. -/
def NormalizedPolynomialTangentRecovery : Prop :=
  ∀ (terms : List (ℝ × ℕ × ℕ)) (tail : List ℂ), tail ≠ [] → (∀ b∈tail, ‖b‖<1) →
    let l := (0:ℂ)::tail
    IsolatedZero (mixed l (asComplex (polynomialInput terms))) →
    ∀ p, HasFPowerSeriesAt (polynomialInput terms) p 0 → ∀ e : ℕ, l.length<e →
    (∀ j<e+l.length, p j=0) → EffectiveDegree p l (e+l.length) → ∀ t : ℝ,
    let P := p (e+l.length)
    let q := outputTaylor p l
    let m := (inputSlope P (angle t)).rootMultiplicity 0
    angularInput P t=0 → 2*l.length<m →
      ∃ W : AngularPacketWindow (initialAngular q e), ∃ᶠ ρ : ℝ in 𝓝[>] 0,
        m ≤ 2*l.length+pairedInwardMass q e ρ W.rad t

theorem mixedIndexBound_of_normalized_polynomial_tangent_recovery
    (recover : NormalizedPolynomialTangentRecovery) : MixedIndexBound := by
  classical
  apply mixed_iff_zeroFirst.mpr
  intro u tail hu hb hzero
  let l := (0:ℂ)::tail
  have adm : ∀ b∈l, ‖b‖<1 := by
    intro b h; rcases List.mem_cons.mp h with h|h
    · simp [h]
    · exact hb b h
  by_cases empty : tail=[]
  · exact mixed_bound_of_length_one hu (by simp [empty]) adm hzero
  obtain ⟨ts,hi,preserves⟩ := exists_index_preserving_polynomial hu l hzero
  obtain ⟨p,hp⟩ := polynomialInput_analyticAt ts 0
  obtain ⟨M,⟨he,_⟩,_⟩ := exists_unique_effectiveDegree hp l hi
  by_cases small : M≤2*l.length
  · obtain ⟨k,hk,lb⟩ := mixed_bound_of_effective_degree_le_two_order hp he small hi
    exact ⟨k,(preserves k).mpr hk,lb⟩
  obtain ⟨e,rfl⟩ : ∃ e, M=e+l.length := ⟨M-l.length,by omega⟩
  let M := e+l.length
  let q := p-PowerSeriesJet.truncate p M
  obtain ⟨terms,terms_eq⟩ := polynomialInput_sub_partialSum ts p M
  have hq : HasFPowerSeriesAt (polynomialInput terms) q 0 := by
    rw [terms_eq]; exact hp.sub (PowerSeriesJet.hasFPowerSeriesAt_partialSum p M)
  have lower (j : ℕ) (hj : j<M) : q j=0 := by simp [q,PowerSeriesJet.truncate,hj]
  have atM : q M=p M := by simp [q,PowerSeriesJet.truncate]
  have eff : EffectiveDegree q l M := by
    refine ⟨fun j hj z => ?_, ?_⟩
    · have all (bs : List ℂ) : mixed bs (fun _ => 0) = fun _ => 0 := by
        induction bs with
        | nil => rfl
        | cons b bs ih => funext w; simp [mixed,ih,factor,dz,dbar]
      simpa [lower j hj, asComplex] using congrFun (all l) z
    · rw [atM]; exact he.2
  have germ : mixed l (asComplex (polynomialInput terms)) =ᶠ[𝓝 0] mixed l (asComplex (polynomialInput ts)) := by
    rw [terms_eq]
    exact (Characteristic.admissible_rows_of_effective_degree hp he
      (B:=fun _ => (0:ℝ)) analyticAt_const (by decide : 0<1)).2.1
  have iso := (isolatedZero_congr_germ germ).mpr hi
  obtain ⟨k,hkpoly,_⟩ := exists_unique_mixed_localIndex hq.analyticAt l iso
  refine ⟨k,(preserves k).mpr ((localIndex_congr_germ germ).mp hkpoly),?_⟩
  apply le_of_not_gt
  intro bad
  have high : l.length<e := by omega
  have tail_le : tail.length≤e := by change tail.length+1<e at high; omega
  obtain ⟨t,hzero',a,low,stable⟩ :=
    exists_unrecovered_tangent_of_bad_index hq 0 tail adm e tail_le eff iso hkpoly bad
  obtain ⟨W,freq⟩ := recover terms tail empty hb iso q hq e high lower eff t hzero' (by omega)
  obtain ⟨ρ,enough,eq⟩ := (freq.and_eventually (stable W)).exists
  rw [eq] at enough
  omega

end MixedLoewner.Analytic
