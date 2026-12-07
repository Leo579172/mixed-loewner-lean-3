import MixedLoewner.WeightedRolleFamilies
import MixedLoewner.WeightedRolleGlobalGluing

/-! # A local replacement with its genuine smooth cutoff

The compact annulus is checked for the actual patched function. Its
zero-freeness persists in any jointly smooth parameter family, even when
the zero-parameter local replacement differs from the original function.
This accommodates the successive two parameters in §14.4.
-/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace MixedLoewner.AngularSubresultant

def singleCutoffPatch (g : ℝ→ℝ) {c : ℝ} (β : ContDiffBump c)
    (f : ℝ→ℝ) (x : ℝ) : ℝ := g x+β x*(f x-g x)

theorem singleCutoffPatch_smooth (g : ℝ→ℝ) {c : ℝ} (β : ContDiffBump c)
    (f : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (singleCutoffPatch g β f) :=
  hg.add (β.contDiff.mul (hf.sub hg))

theorem singleCutoffPatch_support (g : ℝ→ℝ) {c : ℝ} (β : ContDiffBump c)
    (f : ℝ→ℝ) :
    tsupport (fun x=>singleCutoffPatch g β f x-g x)⊆closedBall c β.rOut := by
  have eq : (fun x=>singleCutoffPatch g β f x-g x)=(fun x=>β x*(f x-g x)) := by
    funext x
    simp only [singleCutoffPatch,add_sub_cancel_left]
  rw [eq,←β.tsupport_eq]
  exact tsupport_mul_subset_left

theorem singleCutoffPatch_inner_germ (g : ℝ→ℝ) {c : ℝ} (β : ContDiffBump c)
    (f : ℝ→ℝ) {x : ℝ} (hx : x∈ball c β.rIn) :
    singleCutoffPatch g β f =ᶠ[𝓝 x] f := by
  filter_upwards [β.eventuallyEq_one_of_mem_ball hx] with y hy
  simp [singleCutoffPatch,hy]

theorem singleCutoffPatch_family_smooth (g : ℝ→ℝ) {c : ℝ} (β : ContDiffBump c)
    (F : ℝ×ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ=>singleCutoffPatch g β (fun x=>F (p.1,x)) p.2) :=
  (hg.comp contDiff_snd).add
    ((β.contDiff.comp contDiff_snd).mul (hF.sub (hg.comp contDiff_snd)))

/-- The base point is the actual initial patch, so a preceding perturbation
parameter is permitted. No equality of that base point with `g` is assumed. -/
theorem singleCutoffPatch_eventually_zero_free (g : ℝ→ℝ) {c : ℝ}
    (β : ContDiffBump c) (F : ℝ×ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F) (k : ℕ) (A : Row)
    (hA : ∀j≤k,Continuous (A j)) {K : Set ℝ} (hK : IsCompact K)
    (input : ∀x∈K,singleCutoffPatch g β (fun y=>F (0,y)) x≠0)
    (output : ∀x∈K,applyRow k A (singleCutoffPatch g β (fun y=>F (0,y))) x≠0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀x∈K,
      singleCutoffPatch g β (fun y=>F (ε,y)) x≠0 ∧
      applyRow k A (singleCutoffPatch g β (fun y=>F (ε,y))) x≠0 := by
  let H : ℝ×ℝ→ℝ := fun p=>singleCutoffPatch g β (fun x=>F (p.1,x)) p.2
  have hs : ContDiff ℝ ∞ H := singleCutoffPatch_family_smooth g β F hg hF
  have hi : ∀ᶠ ε : ℝ in 𝓝 0,∀x∈K,H (ε,x)≠0 :=
    compact_eventually_zero_free hK (fun _ _=>hs.continuous.continuousAt) input
  have ho : ∀ᶠ ε : ℝ in 𝓝 0,∀x∈K,applyRow k A (fun y=>H (ε,y)) x≠0 :=
    compact_eventually_zero_free hK
      (fun _ _=>(applyRow_family_continuous k A hA hs).continuousAt) output
  filter_upwards [hi,ho] with ε hi ho
  exact fun x hx=>⟨hi x hx,ho x hx⟩

def localRolleBump (r : ℝ) (hr : 0<r) : ContDiffBump (0:ℝ) where
  rIn := r
  rOut := 2*r
  rIn_pos := hr
  rIn_lt_rOut := by linarith

def localRolleAnnulus (r : ℝ) : Set ℝ := closedBall 0 (2*r) \ ball 0 (r/2)

theorem localRolleAnnulus_compact (r : ℝ) : IsCompact (localRolleAnnulus r) :=
  (isCompact_closedBall (0:ℝ) (2*r)).diff isOpen_ball

/-- Exact simple local zero sets survive the genuine cutoff. The proof
checks the inner germs and rules out additional zeros on the whole compact
transition annulus, including both boundary circles. -/
theorem cutoff_patch_of_local_zeros (k : ℕ) (A : Row) (g f : ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (r : ℝ) (hr : 0<r)
    (S T : Finset ℝ)
    (hS : ∀x,x∈S ↔ x∈closedBall 0 r ∧ f x=0)
    (hT : ∀x,x∈T ↔ x∈closedBall 0 r ∧ applyRow k A f x=0)
    (Sin : ∀x∈S,x∈ball 0 (r/2)) (Tin : ∀x∈T,x∈ball 0 (r/2))
    (Ss : ∀x∈S,deriv f x≠0) (Ts : ∀x∈T,deriv (applyRow k A f) x≠0)
    (free : ∀x∈localRolleAnnulus r,
      singleCutoffPatch g (localRolleBump r hr) f x≠0 ∧
      applyRow k A (singleCutoffPatch g (localRolleBump r hr) f) x≠0) :
    ∃P : LocalRollePatch k A g 0 (2*r), P.inputZeros=S ∧ P.outputZeros=T := by
  let v := singleCutoffPatch g (localRolleBump r hr) f
  have half_le : r/2≤r := by linarith
  have r_le : r≤2*r := by linarith
  have inner {x : ℝ} (hx : x∈ball (0:ℝ) (r/2)) : v =ᶠ[𝓝 x] f :=
    singleCutoffPatch_inner_germ g (localRolleBump r hr) f
      (ball_subset_ball half_le hx)
  have inner_closed {x : ℝ} (hx : x∈ball (0:ℝ) (r/2)) : x∈closedBall 0 r :=
    mem_closedBall.mpr ((mem_ball.mp hx).le.trans half_le)
  have input_exact : ∀x,x∈S ↔ x∈closedBall 0 (2*r) ∧ v x=0 := by
    intro x
    constructor
    · intro hx
      exact ⟨closedBall_subset_closedBall r_le ((hS x).mp hx).1,
        (inner (Sin x hx)).eq_of_nhds.trans ((hS x).mp hx).2⟩
    · rintro ⟨hx,hz⟩
      have hi : x∈ball (0:ℝ) (r/2) := by
        by_contra hn
        exact (free x ⟨hx,hn⟩).1 hz
      exact (hS x).mpr ⟨inner_closed hi,(inner hi).eq_of_nhds.symm.trans hz⟩
  have output_exact : ∀x,x∈T ↔ x∈closedBall 0 (2*r) ∧ applyRow k A v x=0 := by
    intro x
    constructor
    · intro hx
      exact ⟨closedBall_subset_closedBall r_le ((hT x).mp hx).1,
        (applyRow_input_germ k A (inner (Tin x hx))).eq_of_nhds.trans ((hT x).mp hx).2⟩
    · rintro ⟨hx,hz⟩
      have hi : x∈ball (0:ℝ) (r/2) := by
        by_contra hn
        exact (free x ⟨hx,hn⟩).2 hz
      exact (hT x).mpr ⟨inner_closed hi,
        (applyRow_input_germ k A (inner hi)).eq_of_nhds.symm.trans hz⟩
  refine ⟨⟨v,singleCutoffPatch_smooth g _ f hg hf,
    singleCutoffPatch_support g _ f,S,T,input_exact,output_exact,?_,?_⟩,rfl,rfl⟩
  · intro x hx
    rw [(inner (Sin x hx)).deriv_eq]
    exact Ss x hx
  · intro x hx
    rw [(applyRow_input_germ k A (inner (Tin x hx))).deriv_eq]
    exact Ts x hx

end MixedLoewner.AngularSubresultant
