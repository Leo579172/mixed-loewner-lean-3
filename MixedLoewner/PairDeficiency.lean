import MixedLoewner.RealInputRay

/-! # Nonreal input sheets control the positive ranks at a genuine terminal -/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Characteristic Crossings

def GermPair.Node.missing {A : GermPair} (x : A.Node) : ℕ := x.g.natDegree-x.inputCount

theorem GermPair.Node.missing_eq {A : GermPair} (x : A.Node) :
    x.missing = ((A.P.system.contactPacket x.bc x.p).filter (fun i => ¬A.P.system.realSheet i)).card := by
  have h := Finset.card_sdiff (Finset.filter_subset A.P.system.realSheet (A.P.system.contactPacket x.bc x.p))
  rw [GermPair.Node.missing,x.degree_eq_mass,GermPair.Node.inputCount,System.realPacket]
  rw [← h]
  congr 1
  ext i
  simp only [mem_sdiff,mem_filter]
  tauto

theorem GermPair.Node.child_missing_le {A : GermPair} (x : A.Node) (a : ℝ) (hm) :
    (x.child a hm).missing ≤ x.missing := by
  rw [(x.child a hm).missing_eq,x.missing_eq,x.child_bc,show (x.child a hm).p = x.p+1 from rfl,
    A.P.system.child_packet]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- A deep exit at level i with s projected roots consumes at least
s+i−1 nonreal input sheets. This uses values of the actual face. -/
theorem GermPair.Node.free_exit_cost {A : GermPair} (x : A.Node) (i : ℕ) (hid : i < A.cs.length)
    (a : ℝ) (hdeep : i < (faceLevel x.g A.cs.length i).rootMultiplicity a)
    (hexit : (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0) :
    (faceLevel x.g A.cs.length 0).rootMultiplicity a + i ≤ x.missing+1 := by
  let p := faceLevel x.g A.cs.length (i+1)
  have hp : p.eval a ≠ 0 := fun h => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hexit h)
  have cr := order_at_free_critical_point p a hp
  have derv : p.derivative = faceLevel x.g A.cs.length i := faceLevel_derivative _ hid
  rw [derv] at cr
  have defic : p.natDegree-p.roots.card ≤ x.g.natDegree-x.g.roots.card :=
    face_deficiency _ x.degree (by omega : i+1≤A.cs.length)
  have input := x.input_count_le_roots
  have he := (projected_order_sign x.g hid.le a hdeep).1
  unfold GermPair.Node.missing
  omega

/-- Higher ranks require no analytic comparison when twice the rank
exceeds the actual number of missing real input sheets. -/
theorem GermPair.Node.small_at_large_rank {A : GermPair} (x : A.Node) (i : ℕ) (hid : i < A.cs.length)
    (a : ℝ) (hdeep : i < (faceLevel x.g A.cs.length i).rootMultiplicity a)
    (hexit : (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0) (hlarge : x.missing < 2*i) :
    x.childOddCount a ≤ i := by
  have h := x.free_exit_cost i hid a hdeep hexit
  have b := (x.childOdd_info a).1
  omega

/-- With at most one missing conjugate pair the unique type of unresolved
site has order two in the projection and order three in its primitive,
and splits into precisely two distinct odd real output sheets. -/
theorem GermPair.Node.exception_one_pair {A : GermPair} (x : A.Node) (h : x.missing ≤ 2)
    (i : ℕ) (hi : 0 < i) (hid : i < A.cs.length) (a : ℝ)
    (hm : i < (faceLevel x.g A.cs.length i).rootMultiplicity a)
    (hz : (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0) (bad : i < x.childOddCount a) :
    i=1 ∧ x.childOddCount a=2 ∧ (faceLevel x.g A.cs.length 0).rootMultiplicity a=2 ∧
      (faceLevel x.g A.cs.length i).rootMultiplicity a=3 ∧ x.missing=2 := by
  have h1 := x.free_exit_cost i hid a hm hz
  have h2 := (x.childOdd_info a).1
  have h3 := (projected_order_sign x.g hid.le a hm).1
  omega

/-- An actual sector at any order and multiplicity is settled with up to
one missing conjugate pair whenever its free triple critical points do
not produce two distinct odd real projected arcs. -/
theorem sector_bound_of_no_double_split (A : GermPair) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (high : d<A.axisMass) (missing : A.axisMass - A.axisRealCount ≤ 2)
    (nodouble : ∀ y : A.Node, y.missing=2 → ∀ a : ℝ,
      (faceLevel y.g A.cs.length 1).rootMultiplicity a=3 →
      (faceLevel y.g A.cs.length 2).rootMultiplicity a=0 → y.childOddCount a ≠ 2) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  let Y := characteristicY c w (realInput A.input)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have high' : A.cs.length<A.axisMass := by omega
  let x := A.axisNode high'
  have start : x.missing≤2 := by rw [GermPair.Node.missing,x.degree_eq_mass]; exact missing
  have hbound := ray_bound_of_small_exits A x hd c w perm hw bs hlen hi (fun y => y.missing≤2) start
    (fun y a hm hy => (y.child_missing_le a hm).trans hy) (by
      intro y hy i hpos hid a hm hz
      by_contra! bad
      obtain ⟨rfl,odd,_,mult,miss⟩ := y.exception_one_pair hy i hpos hid a hm hz bad
      exact nodouble y miss a mult hz odd)
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A high' Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',hbound] with t h hle
  exact h.le.trans hle

end MixedLoewner.PuiseuxSheets
