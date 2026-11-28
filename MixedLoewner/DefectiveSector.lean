import MixedLoewner.DefectiveFace

/-! # A uniform straight-sector estimate for arbitrary input and output packets

A nonreal input sheet costs at most one additional unit beyond d−r.
The proof charges derivative losses to distinct real-root deficiencies of
the intermediate input faces. The recursion uses the actual input sheets.
-/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Characteristic Crossings

private theorem rootMass_sum (g : ℝ[X]) (d : ℕ) :
    (∑ a ∈ faceRoots g d,(g.rootMultiplicity a:ℤ)) = (g.roots.card:ℤ) := by
  have hs : g.roots.toFinset ⊆ faceRoots g d := fun a ha =>
    mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_self _),by simpa [faceLevel] using ha⟩
  rw [← Finset.sum_subset hs]
  · exact_mod_cast (by simpa only [count_roots] using Multiset.toFinset_sum_count_eq g.roots :
      (∑ a ∈ g.roots.toFinset,g.rootMultiplicity a) = g.roots.card)
  · intro a _ hn
    have hz := Multiset.count_eq_zero.mpr (fun h => hn (Multiset.mem_toFinset.mpr h))
    simpa only [count_roots,Int.natCast_eq_zero] using hz

private theorem physical_face_defect (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hw : ∑ i,w i=1) :
    let Y := characteristicY c w (realInput A.input)
    let W t := A.Q.system.sliceWeight t (A.sliceField Y t)
    ∀ᶠ t : ℝ in 𝓝[>] 0, x.outputSum (W t) ≤ (A.cs.length:ℤ) +
      (∑ a ∈ faceRoots x.g A.cs.length,Ray.weight A.cs.length (x.g.rootMultiplicity a) (x.charge (W t) a)) +
      ((x.g.natDegree-x.g.roots.card:ℕ):ℤ) := by
  intro Y W
  let r := faceLevel x.g A.cs.length 0
  let s := faceLevel x.g A.cs.length 1
  have one (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, s.rootMultiplicity a=0 →
      x.charge (W t) a = ChartAssembly.alternating (r.rootMultiplicity a)
        (posSign (unitValue r a)) (posSign (s.eval a)) := by
    by_cases hn : s.rootMultiplicity a=0
    · have he : s.eval a ≠ 0 := fun hh => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hn hh)
      exact (x.all_zero_exit A hd c w perm hw a he).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [(Filter.eventually_all_finset r.roots.toFinset).mpr (fun a _ => one a),A.physical_unit_charges Y] with t hz hu
  let v := x.charge (W t)
  have zero (a : ℝ) (h : r.rootMultiplicity a=0) : v a=0 := by
    have he := x.projected_child_card a
    change ((derivative^[A.cs.length]) x.g).rootMultiplicity a=0 at h
    rw [h,Finset.card_eq_zero] at he
    simp [v,GermPair.Node.charge,System.realPacket,he]
  have cap (a : ℝ) : v a ≤ (r.rootMultiplicity a:ℤ) := by
    let P := A.Q.system.measuredPacket hu (nextCenter x.bc x.p (a:ℂ)) (x.p+1) true
    have hh : v a ≤ (x.childOddCount a:ℤ) := P.sizeBound
    exact hh.trans (by exact_mod_cast (x.childOdd_info a).1)
  have bound := defective_face_bound x.degree v zero cap (by
    intro a hr he
    have ha : a∈r.roots.toFinset := by
      change 0<r.rootMultiplicity a at hr
      simpa only [Multiset.mem_toFinset,←Multiset.count_pos,count_roots] using hr
    exact hz a ha he)
  rw [←x.weight_eq (W t),face_totalWeight_sum]
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) bound
  by_cases ha : r.rootMultiplicity a=0
  · simp [v,Ray.weight,zero a ha,show (faceLevel x.g A.cs.length 0).rootMultiplicity a=0 from ha]
  · simp [v,Ray.weight,show (faceLevel x.g A.cs.length 0).rootMultiplicity a≠0 from ha]

/-- Every high packet satisfies D ≤ d−r+(m−r), including arbitrarily
deep repeated input/projected tangencies and arbitrary nonreal sheets. -/
theorem physical_ray_with_defect (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input)))) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ) + x.g.natDegree - 2*x.inputCount := by
  intro Y
  let W t := A.Q.system.sliceWeight t (A.sliceField Y t)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have hext : Analytic.asComplex (realInput A.input) =ᶠ[𝓝 0] fun z => A.input ((z.re:ℂ),(z.im:ℂ)) := by
    have hcont : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0,0)) :=
      Complex.continuous_re.continuousAt.tendsto.prodMk_nhds Complex.continuous_im.continuousAt.tendsto
    filter_upwards [hcont.eventually A.realInputGerm] with z hz
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
  obtain ⟨N,hN⟩ := A.P.system.depth_bound_of_real_multiplicity d
    (fun i h => hlen ▸ A.P.real_multiplicity_le bs hext hi i h)
  have bound (y : A.Node) : y.p<N := hN y.b y.p (hl ▸ y.mass)
  have all (h : ℕ) : ∀ y : A.Node, N-y.p < h →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.outputSum (W t) ≤ (d:ℤ)+y.g.natDegree-2*y.inputCount := by
    induction h with
    | zero => intro y hy; omega
    | succ h ih =>
      intro y hy
      let S := faceRoots y.g A.cs.length
      have per (a : ℝ) :
          ∀ᶠ t : ℝ in 𝓝[>] 0, Ray.weight A.cs.length (y.g.rootMultiplicity a) (y.charge (W t) a) ≤
          (y.g.rootMultiplicity a:ℤ)-2*y.sheets a := by
        by_cases high : A.cs.length < y.g.rootMultiplicity a
        · let z := y.child a high
          have zh : N-z.p<h := by
            have := bound y
            change N-(y.p+1)<h
            omega
          filter_upwards [ih z zh] with t ht
          have hc : z.outputSum (W t) = y.charge (W t) a := by
            simp only [z,GermPair.Node.outputSum,GermPair.Node.charge,y.child_bc]
            rfl
          have hr : z.inputCount = y.sheets a := by
            simp only [z,GermPair.Node.inputCount,GermPair.Node.sheets,y.child_bc]
            rfl
          have deg : z.g.natDegree=y.g.rootMultiplicity a := y.child_degree a high
          rw [hc,hr,deg] at ht
          rw [Ray.weight,if_neg (by omega),if_neg (by omega)]
          omega
        · have cap := y.capacity a
          apply Eventually.of_forall
          intro t
          by_cases hz : y.g.rootMultiplicity a=0
          · simp [Ray.weight,hz,show y.sheets a=0 by omega]
          · simp only [Ray.weight,if_neg hz,if_pos (Nat.le_of_not_lt high)]
            omega
      filter_upwards [(Filter.eventually_all_finset S).mpr (fun a _ => per a),
        physical_face_defect A y hd c w perm hw] with t hlc hs
      have localSum := Finset.sum_le_sum hlc
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,rootMass_sum,
        ←face_realCount_sum y.g A.cs.length (y.charge (W t)) y.sheets,y.realCount_eq] at localSum
      have deg := y.g.card_roots'
      dsimp only [S] at localSum
      change y.outputSum (W t) ≤ (A.cs.length:ℤ) + (∑ a ∈ faceRoots y.g A.cs.length, Ray.weight A.cs.length (y.g.rootMultiplicity a) (y.charge (W t) a)) + _ at hs
      omega
  filter_upwards [A.Q.system.good_slices,all (N-x.p+1) x (by omega)] with t ht h
  rw [← A.Q.system.physical_sum ht x.bc x.p (A.sliceField Y t)]
  exact h

theorem sector_bound_with_defect (A : GermPair) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (high : d<A.axisMass) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)+A.axisMass-2*A.axisRealCount := by
  let Y := characteristicY c w (realInput A.input)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have high' : A.cs.length<A.axisMass := by omega
  let x := A.axisNode high'
  have hx : x.g.natDegree = A.axisMass := x.degree_eq_mass
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A high' Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',physical_ray_with_defect A x hd c w perm hw bs hlen hi] with t h hle
  rw [hx] at hle
  exact h.le.trans hle

end MixedLoewner.PuiseuxSheets
