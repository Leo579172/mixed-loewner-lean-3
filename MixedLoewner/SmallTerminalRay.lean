import MixedLoewner.EventualRay
import MixedLoewner.AllRankZero
import MixedLoewner.MeasuredSheetPacket
import MixedLoewner.AxisAttachment

/-! # High tangent groups with small positive-rank exits

At a positive-rank exit it is enough that the number of distinct odd real
projected germs is at most the rank. These counts belong to the actual
Puiseux sheets. This condition holds automatically for a tangent of mass
one above the order of the operator.
-/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Characteristic Crossings

private def sizeComparison : ChartAssembly.Comparisons where
  assigned P k _ := P.arcs ≤ k
  charts _ _ _ _ ha hl := (Nat.not_lt_of_ge ha hl).elim

def GermPair.Node.childOddCount {A : GermPair} (x : A.Node) (a : ℝ) : ℕ :=
  (A.Q.system.oddPacket (nextCenter x.bc x.p (a:ℂ)) (x.p+1)).card

theorem GermPair.Node.childOdd_info {A : GermPair} (x : A.Node) (a : ℝ) :
    x.childOddCount a ≤ (faceLevel x.g A.cs.length 0).rootMultiplicity a ∧
    x.childOddCount a % 2 = (faceLevel x.g A.cs.length 0).rootMultiplicity a % 2 := by
  have hb : nextCenter x.b x.p a 0 = 0 := by
    simp [nextCenter,(x.beyond.trans_le' A.P.positive.le : 0 < x.p).ne,x.tangent 0 (Nat.zero_le _)]
  have hh := A.Q.odd_mass A.realOutputGerm (nextCenter x.b x.p a) (p := x.p+1) (Nat.succ_pos _) hb
  dsimp only at hh
  rw [nextCenter_coe] at hh
  simp only [GermPair.Node.childOddCount,faceLevel,Nat.sub_zero,← x.projected_child_card]
  exact hh

/-- A finite algebraic condition at each positive-rank exit. -/
def GermPair.Node.SmallExits {A : GermPair} (x : A.Node) : Prop :=
  ∀ i : ℕ, 0 < i → i < A.cs.length → ∀ a, i < (faceLevel x.g A.cs.length i).rootMultiplicity a →
    (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0 → x.childOddCount a ≤ i

private theorem small_face_terms (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (hs : x.SmallExits) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals sizeComparison x.g A.cs.length
      (x.charge (A.Q.system.sliceWeight t (A.sliceField (characteristicY c w (realInput A.input)) t))) := by
  let Y := characteristicY c w (realInput A.input)
  let r := faceLevel x.g A.cs.length 0
  let s := faceLevel x.g A.cs.length 1
  let W t := A.Q.system.sliceWeight t (A.sliceField Y t)
  have one (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, s.rootMultiplicity a=0 →
      x.charge (W t) a = ChartAssembly.alternating (r.rootMultiplicity a)
        (posSign (unitValue r a)) (posSign (s.eval a)) := by
    by_cases hn : s.rootMultiplicity a=0
    · have he : s.eval a ≠ 0 := fun hh => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hn hh)
      exact (x.all_zero_exit A hd c w perm hw a he).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [(Filter.eventually_all_finset r.roots.toFinset).mpr (fun a _ => one a),
    A.physical_unit_charges Y] with t hzero hunit
  constructor
  · intro a hr he
    have ha : a ∈ r.roots.toFinset := by
      change 0 < r.rootMultiplicity a at hr
      simpa only [Multiset.mem_toFinset,← Multiset.count_pos,Polynomial.count_roots] using hr
    exact ⟨_,rfl,hzero a ha he⟩
  · intro i hi hid a hdeep hnext
    let packet := A.Q.system.measuredPacket hunit (nextCenter x.bc x.p (a:ℂ)) (x.p+1) (posSign (unitValue r a))
    exact ⟨packet,rfl,rfl,(x.childOdd_info a).2.symm,hs i hi hid a hdeep hnext⟩

theorem ray_bound_of_small_exits (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (keep : A.Node → Prop) (start : keep x)
    (closed : ∀ y a hm, keep y → keep (y.child a hm))
    (short : ∀ y, keep y → y.SmallExits) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ) - x.inputCount := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  simpa only [hl] using eventually_physical_ray_bound_on A x bs (hlen.trans hl.symm) hi _ sizeComparison
    keep start closed (fun y h => small_face_terms A y hd c w perm hw (short y h))

private theorem multiplicity_le_degree (p : ℝ[X]) (a : ℝ) : p.rootMultiplicity a ≤ p.natDegree := by
  rw [← Polynomial.count_roots]
  exact (Multiset.count_le_card a p.roots).trans p.card_roots'

/-- For every mixed order, every high true input packet of mass d+1
satisfies the branch-refined bound without sign or splitting hypotheses. -/
theorem ray_bound_of_mass_succ (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (hm : x.g.natDegree ≤ d+1) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ) - x.inputCount := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  apply ray_bound_of_small_exits A x hd c w perm hw bs hlen hi (fun y => y.g.natDegree ≤ d+1) hm
  · intro y a h hy
    exact (y.child_degree a h) ▸ (multiplicity_le_degree y.g a).trans hy
  · intro y hy i hi _ a _ _
    have hn := faceLevel_degree y.g A.cs.length 0 y.degree
    have hb := (y.childOdd_info a).1.trans (multiplicity_le_degree _ _)
    omega

/-- One actual face suffices in every degree if it has no high input
child and its projected real roots are all simple. -/
theorem ray_bound_of_simple_projected_face (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (children : ∀ a, x.g.rootMultiplicity a ≤ A.cs.length)
    (simple : ∀ a, (faceLevel x.g A.cs.length 0).rootMultiplicity a ≤ 1) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ) - x.inputCount := by
  apply ray_bound_of_small_exits A x hd c w perm hw bs hlen hi (fun y => y=x) rfl
  · rintro y a h rfl
    exact (not_lt_of_ge (children a) h).elim
  · rintro y rfl i hi _ a _ _
    exact ((y.childOdd_info a).1.trans (simple a)).trans hi

theorem sector_bound_of_mass_succ (A : GermPair) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (hm : A.axisMass=d+1) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  let Y := characteristicY c w (realInput A.input)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have high : A.cs.length<A.axisMass := by omega
  let x := A.axisNode high
  have hx : x.g.natDegree ≤ d+1 := by
    rw [x.degree_eq_mass,← hm]
    exact le_rfl
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A high Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',ray_bound_of_mass_succ A x hd c w perm hw bs hlen hi hx] with t h hle
  exact h.le.trans hle

end MixedLoewner.PuiseuxSheets
