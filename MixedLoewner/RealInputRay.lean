import MixedLoewner.SmallTerminalRay
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-! # Tangents with only real input branches

On any input packet with all sheets real, each critical point of a face
away from the roots of its primitive is simple. Equality in Rolle's real
root count proves this simultaneously through all levels of differentiation.
-/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Characteristic Crossings

/-- The excess multiplicity of a critical point outside the roots of p
uses real-root deficiency. All counts include multiplicity. -/
theorem order_at_free_critical_point (p : ℝ[X]) (a : ℝ) (h : p.eval a ≠ 0) :
    p.roots.card + p.derivative.rootMultiplicity a ≤ p.natDegree + 1 := by
  let N := p.derivative.roots.toFinset \ p.roots.toFinset
  let R := p.roots.toFinset
  let q := p.derivative
  let v (z : ℝ) := q.roots.count z
  have hqa : q.roots.card+1 ≤ p.natDegree ∨ p.natDegree=0 := by
    by_cases hd : 0 < p.natDegree
    · exact Or.inl (by have := q.card_roots'; have eq := (derivative_degree_lc hd).1; dsimp [q] at *; omega)
    · exact Or.inr (by omega)
  rcases hqa with hqa|hp
  swap
  · have hh : p.derivative=0 := by rw [eq_C_of_natDegree_eq_zero hp,derivative_C]
    simp only [hh,rootMultiplicity_zero,add_zero]
    exact p.card_roots'.trans (Nat.le_succ _)
  by_cases ha : a ∈ q.roots.toFinset
  swap
  · simp only [Multiset.mem_toFinset] at ha
    have ho := Multiset.count_eq_zero.mpr ha
    rw [show p.derivative.rootMultiplicity a = 0 by simpa [q,count_roots] using ho,add_zero]
    exact p.card_roots'.trans (Nat.le_succ _)
  have aa : a ∈ N := mem_sdiff.mpr ⟨ha,fun hh => h ((mem_roots'.mp (Multiset.mem_toFinset.mp hh)).2)⟩
  have base : p.roots.card ≤ (∑ z ∈ R,v z) + N.card + 1 := calc
    p.roots.card = ∑ z ∈ R,p.roots.count z := (Multiset.toFinset_sum_count_eq _).symm
    _ = (∑ z ∈ R,(p.rootMultiplicity z-1)) + R.card := by
      rw [Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
      rw [count_roots] at pos ⊢
      omega
    _ ≤ (∑ z ∈ R,v z) + (N.card+1) :=
      Nat.add_le_add (Finset.sum_le_sum fun z _ => by
        simpa only [v,q,count_roots] using rootMultiplicity_sub_one_le_derivative_rootMultiplicity p z)
        p.card_roots_toFinset_le_card_roots_derivative_diff_roots_succ
    _ = _ := by omega
  have inc : (N.erase a).card ≤ ∑ z ∈ N.erase a,v z := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro z hz
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (mem_sdiff.mp (mem_of_mem_erase hz)).1)
  have total : (∑ z ∈ R,v z)+(∑ z ∈ N,v z) = q.roots.card := by
    dsimp only [R,N,v,q]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, ←
      Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
    intro z _ hz
    simpa only [Multiset.mem_toFinset,Multiset.count_eq_zero] using hz
  have he := Finset.sum_erase_add N v aa
  have hc := Finset.card_erase_add_one aa
  have hv : v a = p.derivative.rootMultiplicity a := count_roots _
  omega

theorem GermPair.Node.input_count_le_roots {A : GermPair} (x : A.Node) :
    x.inputCount ≤ x.g.roots.card := by
  have hs := A.P.system.sum_real_roots x.bc x.p A.P.nonzeroUnit x.inputFace (fun _ => (1:ℕ))
  have hcap : (∑ a ∈ x.g.roots.toFinset, x.sheets a) ≤ ∑ a ∈ x.g.roots.toFinset, x.g.rootMultiplicity a :=
    Finset.sum_le_sum (fun a _ => x.capacity a)
  have he : x.inputCount = ∑ a ∈ x.g.roots.toFinset, x.sheets a := by
    simpa [GermPair.Node.inputCount,GermPair.Node.sheets] using hs.symm
  rw [he]
  refine hcap.trans_eq ?_
  simpa only [count_roots] using Multiset.toFinset_sum_count_eq x.g.roots

/-- Real-root deficiency never increases through differentiation. -/
theorem face_deficiency (g : ℝ[X]) {d : ℕ} (hg : d<g.natDegree) {i : ℕ} (hi : i≤d) :
    (faceLevel g d i).natDegree - (faceLevel g d i).roots.card ≤ g.natDegree - g.roots.card := by
  have calcD (n : ℕ) (hn : n≤d) : ((derivative^[n]) g).natDegree - ((derivative^[n]) g).roots.card ≤
      g.natDegree - g.roots.card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      let p := (derivative^[n]) g
      have pd := faceLevel_degree g d (d-n) hg
      have hn' : d-(d-n)=n := by omega
      simp only [faceLevel,hn'] at pd
      have deg : 0<p.natDegree := by dsimp [p]; omega
      have eq := (derivative_degree_lc deg).1
      have rr := p.card_roots_le_derivative
      rw [Function.iterate_succ_apply']
      change p.derivative.natDegree-p.derivative.roots.card ≤ _
      change p.natDegree-p.roots.card ≤ _ at prev
      omega
  exact calcD (d-i) (by omega)

/-- A node with no missing real input sheets has no deep positive-rank exits. -/
theorem GermPair.Node.real_inputs_small {A : GermPair} (x : A.Node)
    (hm : ∀ i ∈ A.P.system.contactPacket x.bc x.p, A.P.system.realSheet i) : x.SmallExits := by
  have hh : A.P.system.realPacket x.bc x.p = A.P.system.contactPacket x.bc x.p :=
    Finset.filter_true_of_mem hm
  have eq : x.inputCount=x.g.natDegree := by rw [GermPair.Node.inputCount,hh,x.degree_eq_mass]
  have real := x.input_count_le_roots
  intro i hi hid a hlarge hstop
  let p := faceLevel x.g A.cs.length (i+1)
  have hp : p.eval a ≠ 0 := fun h => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hstop h)
  have cr := order_at_free_critical_point p a hp
  have derv : p.derivative = faceLevel x.g A.cs.length i := faceLevel_derivative _ hid
  rw [derv] at cr
  have deficit : p.natDegree - p.roots.card ≤ x.g.natDegree - x.g.roots.card := face_deficiency _ x.degree (by omega : i+1≤A.cs.length)
  omega

/-- No projected sign or rank condition is required, in arbitrary
operator order and arbitrary tangent multiplicity, when every actual
input Puiseux sheet of the starting packet is real. -/
theorem ray_bound_of_all_real_input (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (hreal : ∀ i ∈ A.P.system.contactPacket x.bc x.p, A.P.system.realSheet i) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ) - x.inputCount := by
  apply ray_bound_of_small_exits A x hd c w perm hw bs hlen hi
    (fun y => ∀ i ∈ A.P.system.contactPacket y.bc y.p, A.P.system.realSheet i) hreal
  · intro y a hm hy i hi
    rw [y.child_bc,show (y.child a hm).p = y.p+1 from rfl,A.P.system.child_packet] at hi
    exact hy i (mem_filter.mp hi).1
  · exact fun y h => y.real_inputs_small h

theorem sector_bound_of_all_real_input (A : GermPair) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (high : d<A.axisMass) (hreal : A.axisRealCount=A.axisMass) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisMass:ℤ) := by
  let Y := characteristicY c w (realInput A.input)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have high' : A.cs.length<A.axisMass := by omega
  let x := A.axisNode high'
  have hsub : A.P.system.realPacket x.bc x.p ⊆ A.P.system.contactPacket x.bc x.p := filter_subset _ _
  have he : A.P.system.realPacket x.bc x.p = A.P.system.contactPacket x.bc x.p :=
    Finset.eq_of_subset_of_card_le hsub hreal.ge
  have hx (i) (hi : i ∈ A.P.system.contactPacket x.bc x.p) := (mem_filter.mp (he ▸ hi : i ∈ A.P.system.realPacket x.bc x.p)).2
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A high' Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',ray_bound_of_all_real_input A x hd c w perm hw bs hlen hi hx] with t h hle
  exact h.le.trans (show _ ≤ (d:ℤ)-A.axisMass by simpa only [← hreal] using hle)

end MixedLoewner.PuiseuxSheets
