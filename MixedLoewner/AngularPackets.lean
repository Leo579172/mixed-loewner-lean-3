import MixedLoewner.AngularAnnulus

/-! # Geometric neighborhoods of the boundary roots of an angular polynomial

All sectors are ordinary, disjoint Euclidean disks in the angular w-plane.
Their common radius may be bounded by any prescribed positive tolerance.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def boundaryRoots (Q : Polynomial ℂ) : Finset ℂ :=
  Q.roots.toFinset.filter (fun z => ‖z‖ = 1)

structure AngularPacketWindow (Q : Polynomial ℂ) where
  inner : ℝ
  rad : ℝ
  inner_pos : 0 < inner
  inner_lt : inner < 1
  rad_pos : 0 < rad
  rad_inside : rad < 1-inner
  open_gap : ∀ z ∈ Q.roots, ‖z‖ < 1 → ‖z‖ < inner
  separated : ∀ x ∈ Q.roots, ∀ y ∈ Q.roots, x ≠ y → 2*rad < dist x y

theorem exists_packetWindow (Q : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : AngularPacketWindow Q, W.rad < ε := by
  classical
  have inner : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ z ∈ Q.roots.toFinset, ‖z‖ < 1 → ‖z‖ < a := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases hz : ‖z‖ < 1
    · exact ((eventually_gt_nhds hz).filter_mono nhdsWithin_le_nhds).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ hh => (hz hh).elim)
  obtain ⟨a,hgap,ha,ha1⟩ := (inner.and
    (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have pair : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ Q.roots.toFinset, ∀ y ∈ Q.roots.toFinset,
      x ≠ y → 2*δ < dist x y := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall (fun _ h => (h hxy).elim)
    · have hd := dist_pos.mpr hxy
      have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < dist x y / 2 := (eventually_lt_nhds (half_pos hd)).filter_mono nhdsWithin_le_nhds
      exact h.mono fun _ hd2 _ => by linarith
  have hf : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min ε (1-a) :=
    (eventually_lt_nhds (lt_min hε (sub_pos.mpr ha1))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hsep,hδ,hsmall⟩ := (pair.and (hpos.and hf)).exists
  exact ⟨⟨a,δ,ha,ha1,hδ,(lt_min_iff.mp hsmall).2,
    fun z hz => hgap z (by simpa using hz),
    fun x hx y hy => hsep x (by simpa using hx) y (by simpa using hy)⟩,(lt_min_iff.mp hsmall).1⟩

namespace AngularPacketWindow
variable {Q : Polynomial ℂ} (W : AngularPacketWindow Q)

theorem root_mem (_W : AngularPacketWindow Q) {z : ℂ} (hz : z ∈ boundaryRoots Q) :
    z ∈ Q.roots ∧ ‖z‖ = 1 := by simpa [boundaryRoots] using hz

theorem disjoint_at {u v z : ℂ} (hu : u ∈ boundaryRoots Q) (hv : v ∈ boundaryRoots Q)
    (hzu : dist z u < W.rad) (hzv : dist z v < W.rad) : u = v := by
  by_contra hn
  have hh := W.separated u (W.root_mem hu).1 v (W.root_mem hv).1 hn
  have ht := dist_triangle u z v
  rw [dist_comm u z] at ht
  linarith

theorem disk_outside_inner {u z : ℂ} (hu : u ∈ boundaryRoots Q) (hz : dist z u ≤ W.rad) :
    W.inner < ‖z‖ := by
  have ht := dist_triangle (0:ℂ) z u
  simp only [dist_zero_left,(W.root_mem hu).2] at ht
  linarith [W.rad_inside]

theorem eval_inner_ne {x : ℂ} (hQ : Q ≠ 0) (hx : ‖x‖ = W.inner) : Q.eval x ≠ 0 := by
  intro hz
  have hm := (Polynomial.mem_roots hQ).mpr hz
  exact (lt_irrefl _) (hx ▸ W.open_gap x hm (hx.trans_lt W.inner_lt))

theorem enclosed_eq : enclosed Q W.inner = enclosed Q 1 := by
  unfold enclosed
  apply congrArg List.length (List.filter_congr _)
  intro z hz
  have h : ‖z‖ < W.inner ↔ ‖z‖ < 1 :=
    ⟨(·.trans W.inner_lt), W.open_gap z (by simpa using hz)⟩
  simp only [h]

/-- The closed annulus with the open root neighborhoods deleted. -/
def outside : Set ℂ :=
  {z | W.inner ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ∀ u ∈ boundaryRoots Q, W.rad ≤ dist z u}

theorem outside_compact : IsCompact W.outside := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
  · have hi : IsClosed {z : ℂ | W.inner ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have ho : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    have hd : IsClosed {z : ℂ | ∀ u ∈ boundaryRoots Q, W.rad ≤ dist z u} := by
      simp only [Set.setOf_forall]
      apply isClosed_iInter
      intro u
      apply isClosed_iInter
      intro _
      exact isClosed_le continuous_const (continuous_id.dist continuous_const)
    exact hi.inter (ho.inter hd)
  · intro z hz
    simpa only [mem_closedBall,dist_zero_right] using hz.2.1

theorem outside_nonzero (hQ : Q ≠ 0) {z : ℂ} (hz : z ∈ W.outside) : Q.eval z ≠ 0 := by
  intro he
  have hm := (Polynomial.mem_roots hQ).mpr he
  rcases lt_or_eq_of_le hz.2.1 with h | h
  · exact (not_lt_of_ge hz.1) (W.open_gap z hm h)
  · have hc : z ∈ boundaryRoots Q := by simp [boundaryRoots,hm,h]
    have hh := hz.2.2 z hc
    simp only [dist_self] at hh
    exact (not_lt_of_ge hh) W.rad_pos

end AngularPacketWindow
end MixedLoewner.Analytic
