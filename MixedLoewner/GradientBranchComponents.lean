import MixedLoewner.GradientBranchArcs

/-! Each parametrized half-branch is one actual connected component of the
punctured critical level. Thus the recovered count is independent of labels. -/
noncomputable section
open Set
namespace MixedLoewner.Analytic.Gradient.LevelHalfBranches

variable {u : ℂ → ℝ} {n : ℕ} (A : LevelHalfBranches u n)

def puncturedLevel := {z : ℂ | ‖z‖∈Ioo 0 A.radius ∧ u z=u 0}

private def sheet (i : Fin n) : Set A.puncturedLevel :=
  { z | A.arc i ‖(z:ℂ)‖=(z:ℂ) }

private theorem sheet_unique {i j : Fin n} {z : A.puncturedLevel}
    (hi : z∈A.sheet i) (hj : z∈A.sheet j) : i=j :=
  (A.exhausts z z.property.1 z.property.2).unique hi hj

private theorem closed_sheet (i : Fin n) : IsClosed (A.sheet i) := by
  have hh : Continuous (fun z : A.puncturedLevel => A.arc i ‖(z:ℂ)‖) :=
    (A.regular i).continuousOn.comp_continuous continuous_subtype_val.norm (fun z => z.property.1)
  exact isClosed_eq hh continuous_subtype_val

private theorem clopen_sheet (i : Fin n) : IsClopen (A.sheet i) := by
  refine ⟨A.closed_sheet i,isOpen_iff_mem_nhds.mpr ?_⟩
  intro z hz
  have ev (j : Fin n) : ∀ᶠ w in nhds z, j≠i → w∉A.sheet j := by
    by_cases h : j=i
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn h))
    · exact ((A.closed_sheet j).isOpen_compl.mem_nhds
        (fun hj => h (A.sheet_unique hj hz)) : (A.sheet j)ᶜ ∈ nhds z) |> fun H =>
          Filter.Eventually.mono H (fun _ hw _ => hw)
  filter_upwards [Filter.eventually_all.mpr ev] with w hw
  obtain ⟨j,hj,_⟩ := A.exhausts w w.property.1 w.property.2
  by_cases h : j=i
  · exact h ▸ hj
  · exact False.elim (hw j h hj)

private def param (i : Fin n) (r : Ioo 0 A.radius) : A.puncturedLevel :=
  ⟨A.arc i r,by rw [show ‖A.arc i r‖=(r:ℝ) from A.norm_eq i r r.property]; exact r.property,
    A.level i r r.property⟩

private theorem param_mem (i : Fin n) (r : Ioo 0 A.radius) : A.param i r∈A.sheet i := by
  change A.arc i ‖A.arc i (r:ℝ)‖=A.arc i (r:ℝ); rw [A.norm_eq _ _ r.property]

private theorem connected_sheet (i : Fin n) : IsPreconnected (A.sheet i) := by
  haveI : PreconnectedSpace (Ioo 0 A.radius) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have cont : Continuous (A.param i) :=
    continuous_induced_rng.mpr (A.regular i).continuousOn.restrict
  have range : Set.range (A.param i) = A.sheet i := by
    ext z; constructor
    · rintro ⟨r,rfl⟩; exact A.param_mem i r
    · intro h
      exact ⟨⟨‖(z:ℂ)‖, z.property.1⟩,Subtype.ext h⟩
  rw [←range]; exact isPreconnected_range cont

private theorem sheet_at {i : Fin n} {z : A.puncturedLevel} (hz : z∈A.sheet i) :
    connectedComponent z = A.sheet i :=
  Set.Subset.antisymm ((A.clopen_sheet i).connectedComponent_subset hz)
    ((A.connected_sheet i).subset_connectedComponent hz)

/-- A bijection to the connected components of the original punctured
level set, using the topology inherited from the plane. -/
def componentEquiv : Fin n ≃ ConnectedComponents A.puncturedLevel := by
  let r : Ioo 0 A.radius := ⟨A.radius/2,half_pos A.radius_pos,half_lt_self A.radius_pos⟩
  let f (i : Fin n) := ConnectedComponents.mk (A.param i r)
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    have h := ConnectedComponents.coe_eq_coe'.mp eq
    rw [A.sheet_at (A.param_mem j r)] at h
    exact A.sheet_unique (A.param_mem i r) h
  · intro κ
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe κ
    obtain ⟨i,hi,_⟩ := A.exhausts z z.property.1 z.property.2
    exact ⟨i,ConnectedComponents.coe_eq_coe'.mpr ((A.sheet_at (i:=i) hi) ▸ A.param_mem i r)⟩

end MixedLoewner.Analytic.Gradient.LevelHalfBranches
