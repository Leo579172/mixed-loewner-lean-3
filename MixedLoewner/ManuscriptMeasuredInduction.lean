import MixedLoewner.TerminalWaveFirstSplit

/-!
# Simultaneous induction at the first separating Puiseux coefficient

The witness is a chart predicate indexed by its rank and sign. At a separating
chart the polynomial calculation can request the estimates for several ranks
and both signs on several different children at the same positive slice.
The induction supplies those estimates simultaneously.
-/
noncomputable section
open Complex Polynomial Filter Finset Classical
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic PolynomialSites

theorem Descendant.trans {D E H : MeasuredChart}
    (h : D.Descendant E) (g : E.Descendant H) : D.Descendant H := by
  induction g with
  | root => exact h
  | child _ a ih => exact ih.child a

/-- All the surviving odd sheets follow the coefficient at this center. -/
def CommonCoefficient (D : MeasuredChart) (a : ℝ) : Prop :=
  ∀ i ∈ D.P.system.oddPacket D.bc D.p, D.P.system.coefficients i D.p = (a : ℂ)

/-- Each real child is smaller than the incoming odd packet. -/
def ProperSplit (D : MeasuredChart) : Prop :=
  ∀ a : ℝ, (D.child a).oddCount < D.oddCount

theorem common_measure (D : MeasuredChart) (Y : ℂ → ℝ) {a : ℝ}
    (same : D.CommonCoefficient a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (D.child a).measure Y t = D.measure Y t := by
  filter_upwards [D.unit_charges Y] with t unit
  let W := D.P.system.sliceWeight t (D.field Y t)
  change (∑ i ∈ D.P.system.realPacket (D.child a).bc (D.child a).p, W i) =
    ∑ i ∈ D.P.system.realPacket D.bc D.p, W i
  rw [← D.P.system.sum_oddPacket unit (D.child a).bc (D.child a).p,
    ← D.P.system.sum_oddPacket unit D.bc D.p]
  have odd := D.same_odd_child a same
  change D.P.system.oddPacket (D.child a).bc (D.child a).p = _ at odd
  rw [odd]

/-- A witness transported along common coefficients reaches the first genuine
split with the same charge, odd count and exterior sign. The finite separation
depth is taken from the prepared Puiseux system. -/
theorem first_proper_with_witness (D : MeasuredChart) (Y : ℂ → ℝ)
    (W : MeasuredChart → Prop) (large : 1 < D.oddCount) (start : W D)
    (carry : ∀ E : MeasuredChart, D.Descendant E → E.oddCount = D.oddCount →
      W E → ∀ a : ℝ, E.CommonCoefficient a → W (E.child a)) :
    ∃ E : MeasuredChart, D.Descendant E ∧ W E ∧ E.ProperSplit ∧
      E.oddCount = D.oddCount ∧ posSign E.face.leadingCoeff = posSign D.face.leadingCoeff ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, E.measure Y t = D.measure Y t := by
  obtain ⟨N,hN⟩ := D.finite_odd_depth
  let finiteAt (E : MeasuredChart) := ∀ (b : ℕ → ℝ) p, N ≤ p →
    (E.P.system.oddPacket (fun j => (b j : ℂ)) p).card ≤ 1
  let target := ∃ E : MeasuredChart, D.Descendant E ∧ W E ∧ E.ProperSplit ∧
    E.oddCount = D.oddCount ∧ posSign E.face.leadingCoeff = posSign D.face.leadingCoeff ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, E.measure Y t = D.measure Y t
  have descend (n : ℕ) : ∀ E : MeasuredChart, D.Descendant E → W E →
      E.oddCount = D.oddCount → posSign E.face.leadingCoeff = posSign D.face.leadingCoeff →
      (∀ᶠ t : ℝ in 𝓝[>] 0, E.measure Y t = D.measure Y t) →
      finiteAt E → N - E.p ≤ n → target := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro E reach witness count sign charge finite depth
      rcases E.only_or_proper with ⟨a,same⟩ | proper
      · have p_lt : E.p < N := by
          by_contra! h
          have bound := finite E.b E.p h
          change E.oddCount ≤ 1 at bound
          omega
        have decrease : N - (E.child a).p < n := by
          change N - (E.p+1) < n
          omega
        exact ih _ decrease (E.child a) (reach.child a) (carry E reach count witness a same)
          ((congrArg Finset.card (E.same_odd_child a same)).trans count)
          ((E.child_same_sign a same).trans sign)
          ((E.common_measure Y same).and charge |>.mono fun _ h => h.1.trans h.2) finite le_rfl
      · exact ⟨E,reach,witness,proper,count,sign,charge⟩
  exact descend (N-D.p) D .root start rfl rfl (Eventually.of_forall fun _ => rfl) hN le_rfl

/-- The positions containing any odd real sheet form a finite set. -/
def oddSites (D : MeasuredChart) : Finset ℝ :=
  (D.P.system.oddPacket D.bc D.p).image (fun i => (D.P.system.coefficients i D.p).re)

theorem mem_oddSites_of_child_pos (D : MeasuredChart) {a : ℝ}
    (h : 0 < (D.child a).oddCount) : a ∈ D.oddSites := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp h
  have hb : (D.child a).bc = nextCenter D.bc D.p (a : ℂ) := nextCenter_coe D.b D.p a
  change i ∈ D.P.system.oddPacket (D.child a).bc (D.p+1) at hi
  rw [hb,D.P.system.odd_child] at hi
  obtain ⟨hi,coeff⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image.mpr ⟨i,hi,congrArg Complex.re coeff⟩

/-- The signed estimate for the measured packet at a single slice. -/
def SliceCap (D : MeasuredChart) (Y : ℂ → ℝ) (t : ℝ) (L : ℕ) (w : Bool) : Prop :=
  D.measure Y t ≤ Drift.signedCap D.oddCount L (posSign D.face.leadingCoeff) w

/-- Below the cutoff, every witnessed positive rank through L is available at
the same slice. The smaller packets close directly by size and parity. -/
def ChildGrants (W : MeasuredChart → ℕ → Bool → Prop) (D : MeasuredChart)
    (Y : ℂ → ℝ) (t : ℝ) (L : ℕ) : Prop :=
  ∀ (a : ℝ) (j : ℕ) (s : Bool), 0 < j → j ≤ L → j < (D.child a).oddCount →
    W (D.child a) j s → (D.child a).SliceCap Y t j s

/-- Induct on the number of odd real sheets for all positive ranks and both
signs together. The local inputs are witness transport through a common
coefficient and the calculation on an actual separating chart. -/
theorem measured_all_rank_induction
    (D : MeasuredChart) (Y : ℂ → ℝ) (W : MeasuredChart → ℕ → Bool → Prop)
    (carry : ∀ (E : MeasuredChart), D.Descendant E → ∀ (L : ℕ) (w : Bool),
      0 < L → L < E.oddCount → W E L w →
      ∀ a : ℝ, E.CommonCoefficient a → W (E.child a) L w)
    (split : ∀ (E : MeasuredChart), D.Descendant E → E.ProperSplit →
      ∀ (L : ℕ) (w : Bool), 0 < L → L < E.oddCount → W E L w →
        ∀ᶠ t : ℝ in 𝓝[>] 0, E.ChildGrants W Y t L → E.SliceCap Y t L w)
    (L : ℕ) (w : Bool) (rank : 0 < L) (witness : W D L w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.SliceCap Y t L w := by
  have all (n : ℕ) : ∀ E : MeasuredChart, D.Descendant E → E.oddCount = n →
      ∀ (k : ℕ) (s : Bool), 0 < k → W E k s → ∀ᶠ t : ℝ in 𝓝[>] 0, E.SliceCap Y t k s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro E reach count k s hk ws
      by_cases few : E.oddCount ≤ k
      · filter_upwards [E.unit_charges Y] with t unit
        let packet := E.packet t Y unit
        exact SignedInduction.cap_of_charge_le packet k s (packet.sizeBound.trans (by exact_mod_cast few))
      have many := lt_of_not_ge few
      obtain ⟨B,path,wb,proper,arcs,sign,charge⟩ :=
        E.first_proper_with_witness Y (fun H => W H k s) (by omega) ws
          (fun H path eq wh => carry H (reach.trans path) k s hk (eq ▸ many) wh)
      have reachB := reach.trans path
      have each (a : ℝ) (j : ℕ) (v : Bool) :
          ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < j → W (B.child a) j v → (B.child a).SliceCap Y t j v := by
        by_cases hj : 0 < j
        · by_cases hw : W (B.child a) j v
          · exact (ih _ ((proper a).trans_eq (arcs.trans count)) _ (reachB.child a) rfl j v hj hw).mono
              fun _ cap _ _ => cap
          · exact Eventually.of_forall (fun _ _ wv => (hw wv).elim)
        · exact Eventually.of_forall (fun _ hp _ => (hj hp).elim)
      have together : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ B.oddSites, ∀ j ∈ Finset.range (k+1),
          ∀ v : Bool, 0 < j → W (B.child a) j v → (B.child a).SliceCap Y t j v :=
        (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun j _ =>
          eventually_all.mpr (each a j)
      filter_upwards [together,split B reachB proper k s hk (arcs ▸ many) wb,charge] with t grants close eq
      have cap := close (fun a j v hpos hle hlt hw => grants a
        (B.mem_oddSites_of_child_pos (hpos.trans hlt)) j (Finset.mem_range.mpr (by omega)) v hpos hw)
      simpa only [SliceCap,eq,arcs,sign] using cap
  exact all D.oddCount D .root rfl L w rank witness

end MixedLoewner.PuiseuxSheets.MeasuredChart
