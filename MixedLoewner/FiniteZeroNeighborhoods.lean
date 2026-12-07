import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Finite separating neighborhoods of the projective zero set

A single positive radius separates any finite set inside an open real interval.
The packaged radii may then be shrunk independently for the local perturbation
estimates, while retaining closed-ball separation and exclusion of other zeros.
-/
noncomputable section
open Set Finset Metric
namespace MixedLoewner.Analytic

/-- Closed neighborhoods with strict separation and no endpoint crossings. -/
structure SeparatingRadii (Z : Finset ℝ) (a b : ℝ) where
  radius : Z → ℝ
  positive : ∀ z, 0 < radius z
  inside : ∀ z, closedBall z.val (radius z) ⊆ Ioo a b
  disjoint : Pairwise (fun z w : Z => Disjoint
    (closedBall z.val (radius z)) (closedBall w.val (radius w)))

/-- Finite metric separation, with room to shrink every chosen neighborhood. -/
theorem separatingRadii_exists (Z : Finset ℝ) (a b : ℝ)
    (hZ : ∀ z∈Z, z∈Ioo a b) : Nonempty (SeparatingRadii Z a b) := by
  classical
  let D : Finset ℝ := {1} ∪ Z.image (fun z => z-a) ∪ Z.image (fun z => b-z) ∪
    ((Z.product Z).filter (fun p => p.1≠p.2)).image (fun p => dist p.1 p.2)
  have hD : D.Nonempty := ⟨1,by simp [D]⟩
  have hpos : ∀ t∈D,0<t := by
    intro t ht
    simp only [D,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_filter,Finset.mem_product] at ht
    rcases ht with ((rfl | ⟨z,hz,rfl⟩) | ⟨z,hz,rfl⟩) | ⟨⟨x,y⟩,⟨hmem,hne⟩,rfl⟩
    · norm_num
    · exact sub_pos.mpr (hZ z hz).1
    · exact sub_pos.mpr (hZ z hz).2
    · exact dist_pos.mpr hne
  let δ := D.min' hD
  have hd : 0<δ := (Finset.lt_min'_iff D hD).mpr hpos
  have hleft (z : Z) : δ ≤ z.val-a := D.min'_le _ (by simp [D,z.property])
  have hright (z : Z) : δ ≤ b-z.val := D.min'_le _ (by simp [D,z.property])
  have hdist (z w : Z) (hne : z≠w) : δ ≤ dist z.val w.val := by
    apply D.min'_le
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(z.val,w.val),?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨z.property,w.property⟩,
      fun he => hne (Subtype.ext he)⟩
  refine ⟨⟨fun _=>δ/3,fun _=>by positivity,?_,?_⟩⟩
  · intro z x hx
    have hx' : |x-z.val|≤δ/3 := by simpa only [mem_closedBall,Real.dist_eq] using hx
    have hxlo := (abs_le.mp hx').1
    have hxhi := (abs_le.mp hx').2
    have hl := hleft z
    have hr := hright z
    constructor <;> linarith
  · intro z w hne
    apply closedBall_disjoint_closedBall
    have he := hdist z w hne
    linarith

namespace SeparatingRadii
variable {Z : Finset ℝ} {a b : ℝ}

/-- Arbitrary independent smaller positive radii preserve all separation. -/
def shrink (R : SeparatingRadii Z a b) (r : Z → ℝ)
    (hr : ∀z,0<r z) (hle : ∀z,r z≤R.radius z) : SeparatingRadii Z a b where
  radius := r
  positive := hr
  inside z := (closedBall_subset_closedBall (hle z)).trans (R.inside z)
  disjoint z w hne := (R.disjoint hne).mono
    (closedBall_subset_closedBall (hle z)) (closedBall_subset_closedBall (hle w))

/-- The only point of the finite set in each neighborhood is its center. -/
theorem center_unique (R : SeparatingRadii Z a b) (z : Z) {x : ℝ}
    (hx : x∈closedBall z.val (R.radius z)) (hZ : x∈Z) : x=z.val := by
  by_contra hne
  let w : Z := ⟨x,hZ⟩
  have he : z≠w := fun he => hne (congrArg Subtype.val he).symm
  exact Set.disjoint_left.mp (R.disjoint he) hx
    (mem_closedBall_self (R.positive w).le)

/-- Each punctured neighborhood excludes all zeros of either component. -/
theorem punctured_nonzero (R : SeparatingRadii Z a b) (g h : ℝ→ℝ)
    (hzeros : ∀x∈Ico a b, (g x=0 ∨ h x=0) ↔ x∈Z)
    (z : Z) {x : ℝ} (hx : x∈closedBall z.val (R.radius z)) (hne : x≠z.val) :
    g x≠0 ∧ h x≠0 := by
  have hi := R.inside z hx
  have hn : ¬ (g x=0 ∨ h x=0) := fun hz =>
    hne (R.center_unique z hx ((hzeros x ⟨hi.1.le,hi.2⟩).mp hz))
  exact not_or.mp hn

/-- Away from the union of neighborhoods, both components are nonzero. -/
theorem outside_nonzero (R : SeparatingRadii Z a b) (g h : ℝ→ℝ)
    (hzeros : ∀x∈Ico a b, (g x=0 ∨ h x=0) ↔ x∈Z)
    {x : ℝ} (hx : x∈Ico a b)
    (hout : x∉⋃ z:Z,closedBall z.val (R.radius z)) : g x≠0 ∧ h x≠0 := by
  have hn : ¬ (g x=0 ∨ h x=0) := by
    intro hz
    have hm := (hzeros x hx).mp hz
    apply hout
    exact Set.mem_iUnion.mpr ⟨⟨x,hm⟩,mem_closedBall_self (R.positive ⟨x,hm⟩).le⟩
  exact not_or.mp hn

/-- The stronger exterior statement also includes all neighborhood boundaries. -/
theorem outside_open_nonzero (R : SeparatingRadii Z a b) (g h : ℝ→ℝ)
    (hzeros : ∀x∈Ico a b, (g x=0 ∨ h x=0) ↔ x∈Z)
    {x : ℝ} (hx : x∈Ico a b)
    (hout : x∉⋃ z:Z,ball z.val (R.radius z)) : g x≠0 ∧ h x≠0 := by
  have hn : ¬ (g x=0 ∨ h x=0) := by
    intro hz
    have hm := (hzeros x hx).mp hz
    apply hout
    exact Set.mem_iUnion.mpr ⟨⟨x,hm⟩,mem_ball_self (R.positive ⟨x,hm⟩)⟩
  exact not_or.mp hn

/-- In particular the boundary of every chosen closed neighborhood is zero-free. -/
theorem boundary_nonzero (R : SeparatingRadii Z a b) (g h : ℝ→ℝ)
    (hzeros : ∀x∈Ico a b, (g x=0 ∨ h x=0) ↔ x∈Z)
    (z : Z) {x : ℝ} (hx : dist x z.val=R.radius z) : g x≠0 ∧ h x≠0 := by
  apply R.punctured_nonzero g h hzeros z (mem_closedBall.mpr hx.le)
  intro he
  have hz : R.radius z=0 := hx.symm.trans (by rw [he,dist_self])
  exact (R.positive z).ne' hz

end SeparatingRadii
end MixedLoewner.Analytic
