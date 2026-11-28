import MixedLoewner.ManuscriptTerminalTransfer
import MixedLoewner.TerminalCutoffWitness
import MixedLoewner.PaperMeasuredRawFit
import MixedLoewner.PreparedTaylorCutoff

/-! # The general index bound from the remaining primitive rows of the manuscript -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings RamifiedTrace Analytic SlopeOperator

/-- Initialization on an actual projected terminal child. Its signed witness
consists of fitted waves on the whole descendant family at every cutoff. -/
theorem GermPair.Node.issued_cutoff_witness {A : GermPair} (x : A.Node) {d : ℕ} (hl : A.cs.length=d)
    (weight : A.P.e*(d-1)+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (c w : Fin d→ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (i : Fin d) (a : ℝ) (nz : (faceLevel x.g A.cs.length (i.val+1)).eval a ≠ 0) :
    MeasuredChart.PhysicalCutoffWitness c w (realInput A.input) (x.issuedChart a) i.val
      (posSign ((faceLevel x.g A.cs.length (i.val+1)).eval a)) := by
  obtain ⟨h,G,hG,car,der⟩ := x.issued_raw_profile hl weight i a
  have ep : (x.issuedChart a).P.e=A.P.e := A.common.symm
  rw [←der]
  exact (x.issuedChart a).physicalCutoffWitness_of_raw i (ep ▸ x.beyond) (Nat.lt_succ_self _)
    x.b (fun j hj=>x.tangent j (ep ▸ hj)) (fun j hj=>by change j<x.p at hj; change nextCenter x.b x.p a j=_; simp [nextCenter,hj.ne])
    (by change nextCenter x.b x.p a x.p=a; simp [nextCenter]) c w hc hw (realInput A.input) (A.input_analytic)
    hG car (der.trans_ne nz)

namespace MeasuredChart

/-- The outstanding calculation starts precisely after a constant tie or
strict primitive dominance in F1. The polynomial G and the F2 identity use
the same physical cutoff-zero fit. The split must send every child grant
to a real measured packet with a hereditary fitted-wave witness. -/
def PrimitiveRows {d : ℕ} (D : MeasuredChart) (c w : Fin d→ℝ) (U : ℂ→ℝ)
    (L : ℕ) (sg : Bool) : Prop :=
  ∀ (F : CutoffFit c w U D 0 L sg),
    let n := D.K+(D.p-D.P.e)
    n≤F.weight → (n=F.weight → F.polynomial.natDegree=0) →
    let G := D.firstPaperPrimitive (((D.K+D.p:ℕ):ℝ)/D.P.e) F.polynomial n F.weight
    let Y := characteristicY c w U
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1) →
      D.ChildGrants (PhysicalCutoffWitness c w U) Y t L → D.SliceCap Y t L sg

open private fits_sum from MixedLoewner.FirstWeightComparison

/-- Kernel dominance and a nonconstant tie close directly; the genuine F2
row discharges the entry premise of the remaining primitive comparisons. -/
theorem decision_of_primitive_rows (D : MeasuredChart) {d : ℕ} (c w : Fin d→ℝ)
    (sum : ∑ i,w i=1) (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0)
    (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY c w U z≠0)
    (L : ℕ) (sg : Bool) (rank : 0<L) (wit : PhysicalCutoffWitness c w U D L sg) (prim : D.PrimitiveRows c w U L sg) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.ChildGrants (PhysicalCutoffWitness c w U) (characteristicY c w U) t L →
      D.SliceCap (characteristicY c w U) t L sg := by
  let n := D.K+(D.p-D.P.e)
  let Y := characteristicY c w U
  obtain ⟨F⟩ := wit.2.2.2 D .root 0 (Nat.zero_le _)
  let K := characteristicY c w (kernel c F.waves)
  have hd := Nat.zero_lt_of_lt wit.1
  have row := D.first_row_of_matched_waves hd wit.2.1 wit.2.2.1 c w sum U hU proj
    F.waves F.amplitudes F.analytic F.shape (by simpa using F.jets) F.measured
  by_cases pure : n≤F.weight ∧ (n=F.weight → F.polynomial.natDegree=0)
  · filter_upwards [(row pure.1 pure.2).2.2,prim F pure.1 pure.2] with t eq finish
    exact finish eq
  obtain ⟨S,raw,profile⟩ := D.fitted_primitive_normalized hd wit.2.1 wit.2.2.1 c w sum U hU proj
    F.waves F.amplitudes _ F.analytic F.shape (by simpa using F.jets) F.weight F.profile
    (fun a=>⟨(F.measured a).1,(F.measured a).2.2⟩)
  have ker : D.Fits K F.profile F.weight := fun a=>(F.measured a).2.2.mono fun z H ht _=>H ht
  let Z (z : ℝ×ℝ) := z.1^(n-min n F.weight)*S z+z.1^(F.weight-min n F.weight)*F.profile z
  have fit : D.Fits Y Z (min n F.weight) := by
    simpa only [K,sub_add_cancel] using fits_sum D raw ker (min n F.weight) (min_le_left _ _) (min_le_right _ _)
  have az (a : ℝ) : AnalyticAt ℝ Z (0,a) :=
    ((analyticAt_fst.pow _).mul (profile a).1).add ((analyticAt_fst.pow _).mul (F.measured a).1)
  -- These two alternatives never use a grant, so their assigned predicate can
  -- be specialized to the true child assignments once the slice is fixed.
  let noGrant : SignedInduction.Assigned := fun _ _ _=>False
  have no : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ u, SignedInduction.Split noGrant (D.packet t Y u) L sg := by
    by_cases small : F.weight<n
    · apply D.dominant_split noGrant fit iso F.polynomial F.nonzero _ F.degree F.sign
      intro a
      exact ⟨az a,by simp [Z,min_eq_right small.le,(F.measured a).2.1,zero_pow (Nat.sub_ne_zero_of_lt small)]⟩
    · have le : n≤F.weight := Nat.le_of_not_gt small
      have equal : n=F.weight := Classical.byContradiction (fun ne => pure ⟨le,fun h=>(ne h).elim⟩)
      have nonconstant : 0<F.polynomial.natDegree := Nat.pos_of_ne_zero (fun hz => pure ⟨le,fun _=>hz⟩)
      have pos : 0<((D.K+D.p:ℕ):ℝ)/D.P.e := div_pos
        (by exact_mod_cast (show 0<D.K+D.p by have := D.positive; omega)) (by exact_mod_cast D.P.positive)
      apply D.tied_split noGrant fit iso nonconstant pos (derivative_zeroPrimitive _) _ F.degree F.sign
      intro a
      exact ⟨az a,by simp [Z,equal,(profile a).2,(F.measured a).2.1]⟩
  filter_upwards [no] with t ex
  obtain ⟨u,closed⟩ := ex
  exact fun _=>closed.cap_without_grants rank

end MeasuredChart

/-- The remaining derivative rows above a reachable true terminal, restricted
to the first proper separation of a witnessed packet. The lower bounds on
Taylor weight and the isolated mixed field are available for reissuing the
witness on each child. -/
def PhysicalPrimitiveContinuation (d : ℕ) : Prop :=
  ∀ (A : GermPair) (c w : Fin d→ℝ), Function.Injective c → (∀ i,0<w i) →
    A.cs.Perm (Finset.univ.toList.map c) → (∑ i,w i=1) →
    ∀ (bs : List ℂ), bs.length=d → IsolatedZero (mixed bs (asComplex (realInput A.input))) →
    (∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0) →
    A.P.e*(2*d-1)≤A.P.system.chartWeight 0 A.P.e → ∀ (hm : A.cs.length<A.axisMass) (x : A.Node),
    (A.axisNode hm).Reaches x → ∀ i a, x.higherExit i a → i<x.childOddCount a →
    ∀ E : MeasuredChart, (x.issuedChart a).Descendant E → E.ProperSplit →
    ∀ L sg, 0<L → L<E.oddCount → MeasuredChart.PhysicalCutoffWitness c w (realInput A.input) E L sg →
      E.PrimitiveRows c w (realInput A.input) L sg

/-- True terminal initialization, simultaneous signed-packet induction and
the true input-tree induction yield the prepared branch-sensitive sector cap. -/
theorem prepared_sector_of_primitive_continuation {d : ℕ} (hd : 1<d)
    (rows : PhysicalPrimitiveContinuation d) (Mmax : ℕ) :
    BoundedPreparedSectorCap d Mmax := by
  intro A c w hc hw perm hs bs len hi iso weight high _
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have U := A.input_analytic
  have proj : characteristicH c (realInput A.input) =ᶠ[𝓝 0] realInput A.output := by
    have hh := directions_perm U (perm.map transDirection)
    apply EventuallyEq.trans _ A.projection
    simpa only [List.map_map,Function.comp_def] using hh.symm
  apply sector_bound_of_higher_exits A hd c w hc hw perm hs bs len hi iso weight high
  intro x reach i a exit many
  let s := posSign ((faceLevel x.g A.cs.length (i+1)).eval a)
  let D := x.issuedChart a
  let Y := characteristicY c w (realInput A.input)
  let W := MeasuredChart.PhysicalCutoffWitness c w (realInput A.input)
  have nz : (faceLevel x.g A.cs.length (i+1)).eval a ≠ 0 := fun hz =>
    faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp exit.2.2.2 hz)
  have wit : W D i s := x.issued_cutoff_witness hl (x.rankOne_parent_weight A hd hl weight)
    c w hc hw ⟨i,hl ▸ exit.2.1⟩ a nz
  have pos : 0 < i := lt_of_lt_of_le (by decide : 0<2) exit.1
  have result := D.measured_all_rank_induction Y W
    (fun _ _ _ _ _ _ h a _=>h.descend (MeasuredChart.Descendant.root.child a))
    (fun E path proper L sg occupied large h=>by
      have ef := (MeasuredChart.descendant_center_data path).2.1
      change E.F=A.output at ef
      have own := rows A c w hc hw perm hs bs len hi iso weight high x reach i a exit many E path proper L sg occupied large h
      exact E.decision_of_primitive_rows c w hs (realInput A.input) U (ef ▸ proj) (ef ▸ iso) L sg occupied h own) i s pos wit
  filter_upwards [result] with t h
  simpa only [MeasuredChart.SliceCap,D,x.issued_measure,x.issued_odd_count,x.issued_exterior_sign,s,
    GermPair.Node.exitCap] using h

/-- Section 6, including the branch term, for every order with completed
primitive rows. The effective Taylor degree is at least 2d-1. -/
theorem branch_index_of_primitive_continuation {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt U p 0) (b : ℂ) (bs : List ℂ) (hd : 1<(b::bs).length)
    (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) (hi : IsolatedZero (mixed (b::bs) (asComplex U)))
    {k : ℤ} (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k)
    (r : ℝ→ℕ) (rr : RaySheetCounts U p (b::bs) e r) (rows : PhysicalPrimitiveContinuation (b::bs).length) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
      (∀ t, t∈T ↔ t∈Set.Ioo 0 Real.pi ∧ SlopeOperator.angularInput (p (e+(b::bs).length)) (t+s)=0) ∧
      ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+((b::bs).length:ℤ)) := by
  apply branch_index_of_prepared_sector hp b bs hb e hm he hi hk r rr _ (prepared_sector_of_primitive_continuation hd rows _)
  intro t
  let S := SlopeOperator.inputSlope (p (e+(b::bs).length)) (angle t)
  change S.rootMultiplicity 0≤e+(b::bs).length
  rw [←count_roots]
  exact ((Multiset.count_le_card 0 S.roots).trans S.card_roots').trans (natDegree_inputSlope_le _ _)

/-- The original conjecture in exactly its all-order formulation follows
from the remaining comparisons on the first primitive of a separating
physical packet in orders at least three. -/
theorem mixedIndexBound_of_primitive_continuation
    (rows : ∀ d, 3≤d → PhysicalPrimitiveContinuation d) : MixedIndexBound := by
  intro U l hU nonempty hb hi
  by_cases small : l.length≤2
  · by_cases one : l.length=1
    · exact mixed_bound_of_length_one hU one hb hi
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (show l.length=2 by
      have := List.length_pos_iff.mpr nonempty
      omega)
    simpa using mixed_index_bound_order_two U b c hU (hb b (by simp)) (hb c (by simp)) hi
  cases l with
  | nil => exact (nonempty rfl).elim
  | cons b bs =>
    obtain ⟨p,hp⟩ := hU
    obtain ⟨M,⟨he,hm⟩,_⟩ := exists_unique_effectiveDegree hp (b::bs) hi
    let e := M-(b::bs).length
    have eq : e+(b::bs).length=M := Nat.sub_add_cancel hm.le
    exact mixed_bound_of_bounded_effective_input hp b bs hb e (eq.symm ▸ he) hi
      (prepared_sector_of_primitive_continuation (by omega) (rows _ (by omega)) M) eq.le

end MixedLoewner.PuiseuxSheets
