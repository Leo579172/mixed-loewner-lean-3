import MixedLoewner.WeightedRolleGluing

/-! # Smooth parameter families in the weighted Rolle construction

The cutoff family is jointly smooth in its small parameter and space.
Consequently every actual differential-row jet varies continuously, and
compact transition annuli remain zero-free simultaneously for input and
output. This supplies the uniform gluing step of §14.4.
-/
noncomputable section
open Filter Set Metric Finset
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.AngularSubresultant

/-- Taking a spatial derivative preserves joint smoothness in the parameter. -/
theorem smooth_spatial_derivative {F : ℝ×ℝ→ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => deriv (fun x=>F (p.1,x)) p.2) := by
  have hu : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ×ℝ => fun x : ℝ => F (p.1,x))) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  simpa only [deriv] using hu.fderiv_apply contDiff_snd (contDiff_const (c:=(1:ℝ))) (by simp)

/-- All spatial jets of the actual family are jointly smooth. -/
theorem smooth_spatial_jets {F : ℝ×ℝ→ℝ} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => iteratedDeriv j (fun x=>F (p.1,x)) p.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ j ih => simpa only [iteratedDeriv_succ] using smooth_spatial_derivative ih

/-- The differential row acts continuously on a jointly smooth family. -/
theorem applyRow_family_continuous (k : ℕ) (A : Row)
    (hA : ∀ j≤k, Continuous (A j)) {F : ℝ×ℝ→ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun p : ℝ×ℝ => applyRow k A (fun x=>F (p.1,x)) p.2) := by
  apply continuous_finset_sum
  intro j hj
  exact ((hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).comp continuous_snd).mul
    (smooth_spatial_jets hF (k-j)).continuous

/-- The finite cutoff construction is jointly smooth for any jointly smooth
local replacement families. -/
theorem finiteCutoffPatch_family_smooth {ι : Type*} [Fintype ι]
    (g : ℝ→ℝ) (c : ι→ℝ) (β : ∀ i, ContDiffBump (c i)) (F : ι→ℝ×ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ=>finiteCutoffPatch g c β (fun i x=>F i (p.1,x)) p.2) := by
  apply (hg.comp contDiff_snd).add
  apply ContDiff.sum
  intro i _
  exact ((β i).contDiff.comp contDiff_snd).mul ((hF i).sub (hg.comp contDiff_snd))

/-- At parameter zero the genuine patch is exactly the original function. -/
theorem finiteCutoffPatch_family_zero {ι : Type*} [Fintype ι]
    (g : ℝ→ℝ) (c : ι→ℝ) (β : ∀ i, ContDiffBump (c i)) (F : ι→ℝ×ℝ→ℝ)
    (h0 : ∀ i x, F i (0,x)=g x) :
    finiteCutoffPatch g c β (fun i x=>F i (0,x))=g := by
  funext x
  simp [finiteCutoffPatch,h0]

/-- Compact transition regions stay free of both input and output zeros
for one common, sufficiently small cutoff parameter. -/
theorem finiteCutoffPatch_eventually_zero_free {ι : Type*} [Fintype ι]
    (g : ℝ→ℝ) (c : ι→ℝ) (β : ∀ i, ContDiffBump (c i)) (F : ι→ℝ×ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (h0 : ∀ i x, F i (0,x)=g x) (k : ℕ) (A : Row)
    (hA : ∀ j≤k, Continuous (A j)) {K : Set ℝ} (hK : IsCompact K)
    (input : ∀ x∈K, g x≠0) (output : ∀ x∈K, applyRow k A g x≠0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K,
      finiteCutoffPatch g c β (fun i x=>F i (ε,x)) x≠0 ∧
      applyRow k A (finiteCutoffPatch g c β (fun i x=>F i (ε,x))) x≠0 := by
  let H : ℝ×ℝ→ℝ := fun p=>finiteCutoffPatch g c β (fun i x=>F i (p.1,x)) p.2
  have hs : ContDiff ℝ ∞ H := finiteCutoffPatch_family_smooth g c β F hg hF
  have eq0 : (fun x=>H (0,x))=g := finiteCutoffPatch_family_zero g c β F h0
  have hi : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K, H (ε,x)≠0 := by
    apply compact_eventually_zero_free hK (fun _ _=>hs.continuous.continuousAt)
    intro x hx
    rw [congrFun eq0 x]
    exact input x hx
  have ho : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K, applyRow k A (fun y=>H (ε,y)) x≠0 := by
    apply compact_eventually_zero_free hK (fun _ _=>(applyRow_family_continuous k A hA hs).continuousAt)
    intro x hx
    rw [eq0]
    exact output x hx
  filter_upwards [hi,ho] with ε hi ho
  exact fun x hx=>⟨hi x hx,ho x hx⟩

/-- Every finite cutoff changes the original function by an actual compactly
supported smooth correction, ready for signed periodization. -/
theorem finiteCutoffPatch_compact_correction {ι : Type*} [Fintype ι]
    (g : ℝ→ℝ) (c : ι→ℝ) (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ) :
    HasCompactSupport (fun x=>finiteCutoffPatch g c β f x-g x) := by
  classical
  have hsum : ∀ s : Finset ι, HasCompactSupport (fun x=>∑ i∈s, β i x*(f i x-g x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (fun _ : ℝ=>(0:ℝ)))
    | @insert i s hi ih =>
      simpa only [sum_insert hi] using ((β i).hasCompactSupport.mul_right (f':=fun x=>f i x-g x)).add ih
  convert hsum Finset.univ using 1
  funext x
  simp [finiteCutoffPatch]

end MixedLoewner.AngularSubresultant
