import MixedLoewner.TerminalWaveRankOne
import MixedLoewner.SeparatedFirstWeight

/-! The first primitive alone suffices for packets of at most L+2 odd
arcs. At a genuine split its exact measured identity forces at least
one loss, and parity forces a second. Before the first split all charge
and the exterior sign pass to the unique child containing the odd arcs. -/
noncomputable section
open Complex Polynomial Filter Finset Classical
open scoped Topology BigOperators
namespace MixedLoewner

namespace SignedInduction

private theorem Chain.of_no_grants {p L w sites rows k} (assigned : Assigned)
    (h : Chain (fun _ _ _ => False) p L w sites rows k) : Chain assigned p L w sites rows k := by
  induction h with
  | stop k t leRank same conditions grants exterior =>
    exact .stop k t leRank same conditions (fun s hs hkind large => (grants s hs hkind large).elim) exterior
  | pure k conditions nextKindAt leading grants exterior _ ih =>
    exact .pure k conditions nextKindAt leading (fun s hs hkind hz large => (grants s hs hkind hz large).elim) exterior ih
  | drift k r C R sg leRank same conditions leading exits child budget exterior =>
    exact .drift k r C R sg leRank same conditions leading
      (fun s hs hkind hz large => (exits s hs hkind hz large).elim)
      (fun s hs hkind hz less large => (child s hs hkind hz less large).elim) budget exterior

private theorem Split.of_no_grants {p L w} (assigned : Assigned) (h : Split (fun _ _ _ => False) p L w) :
    Split assigned p L w := by
  cases h with
  | dominated a b c s v l hd hw run variation => exact .dominated a b c s v l hd hw run variation
  | tied a b c m l hd hw pieces count => exact .tied a b c m l hd hw pieces count
  | measured l s hd hw bound es => exact .measured l s hd hw bound es
  | primitive sites rows smaller first chain => exact .primitive sites rows smaller first (chain.of_no_grants assigned)

theorem Split.cap_without_grants {p L w} (h : Split (fun _ _ _ => False) p L w) (hp : 0<L) :
    p.charge ≤ Drift.signedCap p.arcs L p.rightSign w := by
  let certified : Assigned := fun q k t => Split (fun _ _ _ => False) q k t
  exact signedPacketInduction certified (fun _ _ _ _ grant _ => grant.of_no_grants certified) p L w hp h

end SignedInduction

namespace PuiseuxSheets.MeasuredChart
open Characteristic PolynomialSites

private theorem child_count_sum_le (D : MeasuredChart) (s : Finset ℝ) :
    (∑ a∈s, (D.child a).oddCount) ≤ D.oddCount := by
  let S := D.P.system
  let u := S.oddPacket D.bc D.p
  let f (i : Fin S.sheets.length) := (S.coefficients i D.p).re
  have eq (a : ℝ) : (D.child a).oddCount = (u.filter (fun i => f i=a)).card := by
    have hb : (D.child a).bc=nextCenter D.bc D.p (a:ℂ) := nextCenter_coe D.b D.p a
    simp only [oddCount,hb,show (D.child a).p=D.p+1 from rfl]
    change (S.oddPacket (nextCenter D.bc D.p (a:ℂ)) (D.p+1)).card=_
    rw [S.odd_child]
    congr 1
    apply Finset.filter_congr
    intro i hi
    have real := S.real_coeff i (mem_filter.mp hi).2.1 D.p
    have hr := conj_eq_iff_re.mp (conj_eq_iff_im.mpr real)
    exact ⟨fun he => congrArg Complex.re he,fun he => hr.symm.trans (congrArg Complex.ofReal he)⟩
  simp_rw [eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A first primitive at any actual split with more than one odd arc
can never charge every arc positively. -/
theorem primitive_at_proper_split (D : MeasuredChart) {Y : ℂ→ℝ} {t : ℝ}
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (many : 1<D.oddCount) (proper : ∀ a : ℝ, (D.child a).oddCount<D.oddCount)
    (G : ℝ[X]) (row : D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1)) :
    D.measure Y t≤(D.oddCount:ℤ)-2 := by
  let s := G.roots.toFinset
  have each (a : ℝ) : D.P.childMeasure D.b D.p Y t a ≤ ((D.child a).oddCount:ℤ) := by
    rw [D.measure_child]
    exact ((D.child a).packet t Y unit).sizeBound
  have strict : D.measure Y t < (D.oddCount:ℤ) := by
    rcases lt_trichotomy s.card 1 with h|h|h
    · have emp : s=∅ := Finset.card_eq_zero.mp (by omega)
      change D.measure Y t=1+∑ a∈s,_ at row
      simp [emp] at row; omega
    · obtain ⟨a,eq⟩ := Finset.card_eq_one.mp h
      change D.measure Y t=1+∑ a∈s,_ at row
      simp [eq] at row
      have := each a
      have := proper a
      omega
    · have hs := Finset.sum_le_sum (s:=s) (fun a _ => each a)
      have hc : (∑ a∈s, ((D.child a).oddCount:ℤ))≤D.oddCount := by exact_mod_cast D.child_count_sum_le s
      change D.measure Y t=1+∑ a∈s,_ at row
      rw [Finset.sum_sub_distrib] at row
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at row
      omega
  have parity : D.measure Y t%2=(D.oddCount:ℤ)%2 := (D.packet t Y unit).parity
  omega

theorem same_odd_child (D : MeasuredChart) (a : ℝ)
    (same : ∀ i∈D.P.system.oddPacket D.bc D.p, D.P.system.coefficients i D.p=(a:ℂ)) :
    (D.child a).P.system.oddPacket (D.child a).bc (D.child a).p = D.P.system.oddPacket D.bc D.p := by
  have hb : (D.child a).bc=nextCenter D.bc D.p (a:ℂ) := nextCenter_coe D.b D.p a
  change D.P.system.oddPacket (D.child a).bc (D.p+1)=_
  rw [hb,D.P.system.odd_child,Finset.filter_eq_self.mpr same]

theorem only_or_proper (D : MeasuredChart) :
    (∃ a : ℝ, ∀ i∈D.P.system.oddPacket D.bc D.p,D.P.system.coefficients i D.p=(a:ℂ)) ∨
      ∀ a : ℝ, (D.child a).oddCount<D.oddCount := by
  by_cases h : ∃ a : ℝ, ∀ i∈D.P.system.oddPacket D.bc D.p,D.P.system.coefficients i D.p=(a:ℂ)
  · exact Or.inl h
  right
  intro a
  have hb : (D.child a).bc=nextCenter D.bc D.p (a:ℂ) := nextCenter_coe D.b D.p a
  change (D.P.system.oddPacket (D.child a).bc (D.p+1)).card<_
  rw [hb,D.P.system.odd_child]
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩)
  intro eq
  exact h ⟨a,Finset.filter_eq_self.mp eq⟩

theorem finite_odd_depth (D : MeasuredChart) : ∃ N : ℕ, ∀ (b : ℕ→ℝ) p, N≤p →
    (D.P.system.oddPacket (fun j => (b j:ℂ)) p).card≤1 := by
  obtain ⟨N,hN⟩ := D.P.system.finite_real_resolution
  refine ⟨N,fun b p hp => Finset.card_le_one.mpr (fun i hi j hj => ?_)⟩
  obtain ⟨hip,hoi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjp,hoj⟩ := Finset.mem_filter.mp hj
  rw [(hN _ hp b i hip).2] at hjp
  exact (D.P.system.odd_distinct hoi hoj).mp (Finset.mem_filter.mp hjp).2.symm

/-- The proper-split first-primitive argument closes every assigned
packet with at most L+2 odd sheets. -/
theorem cap_at_most_rank_add_two (D : MeasuredChart) (L : ℕ) (hL : 0<L) (w : Bool) (Y : ℂ→ℝ)
    (small : D.oddCount≤L+2)
    (choices : ∀ E : MeasuredChart, D.Descendant E → L<E.oddCount →
      ∀ᶠ t : ℝ in 𝓝[>] 0, E.FirstAlternative (fun _ _ _ => False) L w Y t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t ≤ Drift.signedCap D.oddCount L (posSign D.face.leadingCoeff) w := by
  obtain ⟨N,hN⟩ := D.finite_odd_depth
  let finiteAt (E : MeasuredChart) := ∀ (b : ℕ→ℝ) p, N≤p →
    (E.P.system.oddPacket (fun j => (b j:ℂ)) p).card≤1
  have all (n : ℕ) : ∀ E : MeasuredChart, D.Descendant E → finiteAt E → E.oddCount≤L+2 → N-E.p≤n →
      ∀ᶠ t : ℝ in 𝓝[>] 0, E.measure Y t ≤ Drift.signedCap E.oddCount L (posSign E.face.leadingCoeff) w := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro E reach finite size depth
      by_cases few : E.oddCount≤L
      · filter_upwards [E.unit_charges Y] with t unit
        let p := E.packet t Y unit
        exact SignedInduction.cap_of_charge_le p L w (p.sizeBound.trans (by exact_mod_cast few))
      have large := lt_of_not_ge few
      have low : E.p<N := by
        by_contra! h
        have := finite E.b E.p h
        change E.oddCount≤1 at this
        omega
      rcases E.only_or_proper with ⟨a,same⟩|proper
      · have odd := E.same_odd_child a same
        have count : (E.child a).oddCount=E.oddCount := congrArg Finset.card odd
        have dlt : N-(E.child a).p<n := by change N-(E.p+1)<n; omega
        have next := ih _ dlt (E.child a) (reach.child a) finite (count ▸ size) le_rfl
        filter_upwards [next,E.unit_charges Y] with t h unit
        have eq : (E.child a).measure Y t=E.measure Y t := by
          let W := E.P.system.sliceWeight t (E.field Y t)
          change (∑ i∈E.P.system.realPacket (E.child a).bc (E.child a).p, W i)=∑ i∈E.P.system.realPacket E.bc E.p, W i
          rw [←E.P.system.sum_oddPacket unit (E.child a).bc (E.child a).p,←E.P.system.sum_oddPacket unit E.bc E.p]
          change E.P.system.oddPacket (E.child a).bc (E.child a).p = E.P.system.oddPacket E.bc E.p at odd
          rw [odd]
        rwa [eq,count,E.child_same_sign a same] at h
      · filter_upwards [choices E reach large,E.unit_charges Y] with t alt unit
        rcases alt with ⟨_,hs⟩|⟨G,_,_,_,row⟩
        · exact hs.cap_without_grants hL
        · have drop := E.primitive_at_proper_split unit (by omega) proper G row
          exact SignedInduction.cap_of_charge_le (E.packet t Y unit) L w (by change E.measure Y t≤(L:ℤ); omega)
  exact all (N-D.p) D .root hN small le_rfl

end PuiseuxSheets.MeasuredChart
end MixedLoewner
