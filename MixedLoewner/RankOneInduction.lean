import MixedLoewner.RankOneDecision

/-! # The complete rank-one induction on true measured projected sheets

At a primitive split, the contribution of a root of G is at most the
half-jump of G times the inherited sign. The sum telescopes. Finite
separation of distinct odd germs terminates the recursion, including
prefixes at which all odd germs still have the same coefficient.
-/
noncomputable section
open Complex Polynomial Filter Finset Set
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites Drift

/-- All centers below this particular physical projected packet. -/
inductive Descendant (D : MeasuredChart) : MeasuredChart → Prop
  | root : Descendant D D
  | child {E : MeasuredChart} (h : Descendant D E) (a : ℝ) : Descendant D (E.child a)

private def witnessScalar (w : Bool) : ℝ := if w then 1 else -1
private lemma witness_nonzero (w : Bool) : witnessScalar w≠0 := by cases w <;> norm_num [witnessScalar]
private lemma witness_positive (w : Bool) : posSign (witnessScalar w)=w := by cases w <;> norm_num [witnessScalar,posSign]

theorem measure_child (D : MeasuredChart) (Y : ℂ → ℝ) (t a : ℝ) :
    D.P.childMeasure D.b D.p Y t a=(D.child a).measure Y t := by
  have he : (D.child a).bc=nextCenter D.bc D.p (a:ℂ) := nextCenter_coe _ _ _
  unfold PreparedGerm.childMeasure measure
  rw [he]
  rfl

private theorem degree_parity (D : MeasuredChart) : D.oddCount%2=D.face.natDegree%2 := by
  have he := (D.P.real_face D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent).choose_spec.2
  have hs := (D.P.odd_mass D.realGerm D.b (by have := D.positive; omega : 0<D.p) D.tangent).2
  exact hs.trans (congrArg (·%2) he.symm)

private theorem primitive_local_jump (D : MeasuredChart) {G : ℝ[X]} (gd : G.derivative=D.face)
    {a : ℝ} (hr : a∈G.roots.toFinset) (w : Bool) :
    (D.child a).rankOneCap w = 1+faceJump G (C (witnessScalar w)) a := by
  have gne : G≠0 := fun h => D.face_ne (by simpa [h] using gd.symm)
  have hm : 0<G.rootMultiplicity a := by simpa [←Multiset.count_pos,count_roots] using hr
  have side := derivative_order_and_unit hm
  rw [gd] at side
  have positive : 0<((G.rootMultiplicity a:ℕ):ℝ) := by exact_mod_cast hm
  have sg : posSign (unitValue D.face a)=posSign (unitValue G a) := by
    simp [side.2,posSign,mul_pos_iff_of_pos_left positive]
  have parity : (D.child a).oddCount%2=D.face.rootMultiplicity a%2 := D.child_arc_parity a
  have hc : (C (witnessScalar w)).rootMultiplicity a = 0 :=
    rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using witness_nonzero w)
  have sc : unitValue (C (witnessScalar w)) a = witnessScalar w := by simp [unitValue,reduced,hc]
  have order : ((D.child a).oddCount+1)%2=G.rootMultiplicity a%2 := by omega
  rw [rankOneCap,signedCap,D.child_face_unit,sg,faceJump_eq_productJump gne (C_ne_zero.mpr (witness_nonzero w)),hc,sc,witness_positive]
  simp [productJump,order]

private theorem primitive_total_jump (D : MeasuredChart) {G : ℝ[X]} (gd : G.derivative=D.face) (w : Bool) :
    1+∑ a∈G.roots.toFinset,faceJump G (C (witnessScalar w)) a=D.rankOneCap w := by
  have gne : G≠0 := fun h => D.face_ne (by simpa [h] using gd.symm)
  have gpos : 0<G.natDegree := by
    by_contra! hz
    exact D.face_ne (gd.symm.trans (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hz)))
  have d := derivative_degree_lc gpos
  rw [gd] at d
  have pos : 0<(G.natDegree:ℝ) := by exact_mod_cast gpos
  have sg : posSign D.face.leadingCoeff=posSign G.leadingCoeff := by simp [d.2,posSign,mul_pos_iff_of_pos_right pos]
  have par := D.degree_parity
  have parity : G.natDegree%2=(D.oddCount+1)%2 := by omega
  rw [faceJump_sum_on gne (C_ne_zero.mpr (witness_nonzero w)) _ (by simp),rankOneCap,signedCap,sg]
  simp [productJump,witness_positive,parity]

/-- One primitive row closes from the signed estimates of its actual children,
with no restriction on their number, multiplicities, signs or masses. -/
theorem rankOne_primitive (D : MeasuredChart) (Y : ℂ→ℝ) (w : Bool) {G : ℝ[X]} (gd : G.derivative=D.face)
    (row : ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1))
    (children : ∀ a∈G.roots.toFinset, ∀ᶠ t : ℝ in 𝓝[>] 0, (D.child a).measure Y t≤(D.child a).rankOneCap w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t≤D.rankOneCap w := by
  filter_upwards [row,(eventually_all_finset G.roots.toFinset).mpr children] with t ht hc
  rw [ht,←D.primitive_total_jump gd w]
  apply add_le_add_left
  refine sum_le_sum fun a ha => ?_
  have h := hc a ha
  rw [D.primitive_local_jump gd ha w] at h
  rw [D.measure_child]
  omega

private theorem finite_odd_depth (D : MeasuredChart) : ∃ N : ℕ, ∀ (b : ℕ→ℝ) p, N≤p →
    (D.P.system.oddPacket (fun j => (b j:ℂ)) p).card≤1 := by
  classical
  obtain ⟨N,hN⟩ := D.P.system.finite_real_resolution
  refine ⟨N,fun b p hp => Finset.card_le_one.mpr (fun i hi j hj => ?_)⟩
  obtain ⟨hip,hoi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjp,hoj⟩ := Finset.mem_filter.mp hj
  rw [(hN _ hp b i hip).2] at hjp
  have eq_ji := (Finset.mem_filter.mp hjp).2
  exact (D.P.system.odd_distinct hoi hoj).mp eq_ji.symm

/-- Once each active descendant has its measured first-weight comparison,
all branching and equal-sign transfers are automatic. Only this issuing
packet and its descendants are quantified, and each radius is allowed to
depend on its center. -/
theorem rankOne_induction (D : MeasuredChart) (Y : ℂ→ℝ) (w : Bool)
    (choices : ∀ E : MeasuredChart, D.Descendant E → 1<E.oddCount → E.RankOneDecision Y w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t≤D.rankOneCap w := by
  obtain ⟨N,hN⟩ := D.finite_odd_depth
  let finiteAt (E : MeasuredChart) := ∀ (b : ℕ→ℝ) p, N≤p → (E.P.system.oddPacket (fun j => (b j:ℂ)) p).card≤1
  have all (n : ℕ) : ∀ E : MeasuredChart, D.Descendant E → finiteAt E → N-E.p≤n →
      ∀ᶠ t : ℝ in 𝓝[>] 0, E.measure Y t≤E.rankOneCap w := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro E reached finite depth
      by_cases small : E.oddCount≤1
      · filter_upwards [E.unit_charges Y] with t hu
        let packet := E.packet t Y hu
        have hs : E.measure Y t ≤ (E.oddCount:ℤ) := packet.sizeBound
        exact SignedInduction.cap_of_charge_le packet 1 w (by change E.measure Y t ≤ (1:ℤ); omega)
      have low : E.p<N := by
        by_contra! h
        exact small (finite E.b E.p h)
      rcases choices E reached (lt_of_not_ge small) with h|⟨G,gd,h⟩
      · exact h
      · apply E.rankOne_primitive Y w gd h
        intro a _
        have dlt : N-(E.child a).p<n := by change N-(E.p+1)<n; omega
        exact ih _ dlt (E.child a) (reached.child a) finite le_rfl
  exact all (N-D.p) D .root hN le_rfl

end MixedLoewner.PuiseuxSheets.MeasuredChart
