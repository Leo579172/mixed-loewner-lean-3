import MixedLoewner.AnalyticOutputOrder

/-! # The index interval from the first nonzero Taylor term

For Q(w)=q(w²), where q represents the first nonzero Taylor term of degree e,
the local index lies between the number of roots of Q in the open unit disk
minus e and the number of roots of Q in the closed unit disk minus e.
Multiplicity is included at both ends. The estimate allows vanishing of
the leading term on any number of real directions.
-/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.Analytic

def enclosedClosed (p : Polynomial ℂ) (r : ℝ) : ℕ :=
  (p.roots.toList.filter (fun z => decide (‖z‖ ≤ r))).length

private theorem root_gap (xs : List ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z ∈ xs, ‖z‖ = 1 ∨ δ < |‖z‖-1| := by
  induction xs with
  | nil => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | cons w xs ih =>
    obtain ⟨a,ha,ha1,h⟩ := ih
    by_cases hw : ‖w‖ = 1
    · exact ⟨a,ha,ha1,fun z hz => (List.mem_cons.mp hz).elim (fun eq => Or.inl (eq ▸ hw)) (h z)⟩
    · let δ := min a (|‖w‖-1|/2)
      have hpos := abs_pos.mpr (sub_ne_zero.mpr hw)
      have hδa : δ ≤ a := min_le_left _ _
      refine ⟨δ,lt_min ha (half_pos hpos),hδa.trans_lt ha1,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr ((min_le_right _ _).trans_lt (half_lt_self hpos))
      · exact (h z hz).imp_right (hδa.trans_lt ·)

/-- Zero-free comparison circles just inside and outside the unit circle
carry the open- and closed-disk counts, respectively. -/
theorem polynomial_unit_gaps (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      (∀ z : ℂ, ‖z‖ = a → P.eval z ≠ 0) ∧ (∀ z : ℂ, ‖z‖ = b → P.eval z ≠ 0) ∧
      enclosed P a = enclosed P 1 ∧ enclosed P b = enclosedClosed P 1 := by
  obtain ⟨δ,hδ,hδ1,h⟩ := root_gap P.roots.toList
  have hclass (z : ℂ) (hz : z ∈ P.roots.toList) :
      ‖z‖ < 1-δ ∨ ‖z‖ = 1 ∨ 1+δ < ‖z‖ := by
    rcases h z hz with hu | hfar
    · exact Or.inr (Or.inl hu)
    · rcases le_total ‖z‖ 1 with hneg | hpos
      · rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hfar
        exact Or.inl (by linarith)
      · rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hfar
        exact Or.inr (Or.inr (by linarith))
  refine ⟨1-δ,1+δ,by linarith,by linarith,by linarith,?_,?_,?_,?_⟩
  · intro z hz hx
    have hmem := (Polynomial.mem_roots hP).mpr hx
    rcases hclass z (by simpa using hmem) with h | h | h <;> linarith
  · intro z hz hx
    have hmem := (Polynomial.mem_roots hP).mpr hx
    rcases hclass z (by simpa using hmem) with h | h | h <;> linarith
  · unfold enclosed
    apply congrArg List.length (List.filter_congr _)
    intro z hz
    have hp : ‖z‖ < 1-δ ↔ ‖z‖ < 1 := by
      rcases hclass z hz with h | h | h <;> constructor <;> intro <;> linarith
    simp only [hp]
  · unfold enclosed enclosedClosed
    apply congrArg List.length (List.filter_congr _)
    intro z hz
    have hp : ‖z‖ < 1+δ ↔ ‖z‖ ≤ 1 := by
      rcases hclass z hz with h | h | h <;> constructor <;> intro <;> linarith
    simp only [hp]

theorem analytic_index_upper_at_outer_radius {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k) {s : ℝ} (hs : 1 < s)
    (hg : ∀ w : ℂ, ‖w‖ = s → (angularInitial e (fun j => diagonalCoefficients (p j))).eval w ≠ 0) :
    k ≤ (enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) s : ℤ) - e := by
  obtain ⟨_,P,h1,h2⟩ := analytic_angular_counts_at_radius hp lower hi hk (zero_lt_one.trans hs) hg
  have hm := enclosed_mono P hs.le
  omega

theorem analytic_index_interval {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) :
    let Q := angularInitial e (fun j => diagonalCoefficients (p j))
    (enclosed Q 1 : ℤ) - e ≤ k ∧ k ≤ (enclosedClosed Q 1 : ℤ) - e := by
  let cs := fun j => diagonalCoefficients (p j)
  let Q := angularInitial e cs
  obtain ⟨z,hz⟩ := first
  have hfirst : ∃ z, realCoordinateForm e (cs e) z ≠ 0 :=
    ⟨z, by simpa [cs,←diagonal_eq_realCoordinateForm] using hz⟩
  obtain ⟨t,ht,_,ht0⟩ := angularInitial_gap (cs := cs) hfirst
  have hQ : Q ≠ 0 := by
    intro h
    exact ht0 (t:ℂ) (by simp [abs_of_pos ht]) (by change Q.eval _ = 0; rw [h,eval_zero])
  obtain ⟨a,b,ha,ha1,hb1,hnA,hnB,hA,hB⟩ := polynomial_unit_gaps Q hQ
  have low := analytic_index_lower_at_inner_radius hp lower hi hk ha ha1 hnA
  have high := analytic_index_upper_at_outer_radius hp lower hi hk hb1 hnB
  change (enclosed Q a : ℤ) - e ≤ k at low
  change k ≤ (enclosed Q b : ℤ) - e at high
  exact ⟨hA ▸ low,hB ▸ high⟩

end MixedLoewner.Analytic
