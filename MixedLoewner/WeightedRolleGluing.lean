import MixedLoewner.SmoothJetChange
import MixedLoewner.AngularChainEvaluation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Actual smooth cutoff gluing for the weighted Rolle argument

The patched function is an explicit finite sum. On every inner interval
it agrees as a germ with the prescribed replacement, including all operator
jets. Outside the cutoff supports it agrees as a germ with the old function.
-/
noncomputable section
open Filter Set Metric Finset
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.AngularSubresultant

/-- The genuine finite cutoff replacement used in the proof of §14.4. -/
def finiteCutoffPatch {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ) (x : ℝ) : ℝ :=
  g x + ∑ i, β i x * (f i x-g x)

theorem finiteCutoffPatch_smooth {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ)
    (hg : ContDiff ℝ ∞ g) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (finiteCutoffPatch g c β f) := by
  apply hg.add
  exact ContDiff.sum fun i _ => (β i).contDiff.mul ((hf i).sub hg)

/-- Differential rows are local in the actual function germ. -/
theorem applyRow_input_germ (k : ℕ) (A : Row) {f g : ℝ→ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : applyRow k A f =ᶠ[𝓝 x] applyRow k A g := by
  have jets : ∀ j, iteratedDeriv j f =ᶠ[𝓝 x] iteratedDeriv j g := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
  filter_upwards [(Filter.eventually_all_finset (Finset.range (k+1))).mpr (fun j _ => jets (k-j))] with t ht
  exact Finset.sum_congr rfl (fun j hj => by rw [ht j hj])

private theorem bump_zero_germ {c x : ℝ} (β : ContDiffBump c)
    (hx : x ∉ closedBall c β.rOut) : β =ᶠ[𝓝 x] (fun _=>0) := by
  have near : ∀ᶠ y in 𝓝 x, y ∉ closedBall c β.rOut := isClosed_closedBall.isOpen_compl.mem_nhds hx
  filter_upwards [near] with y hy
  apply β.zero_of_le_dist
  exact (lt_of_not_ge hy).le

/-- Disjoint closed supports make the prescribed inner replacement exact. -/
theorem finiteCutoffPatch_inner_germ {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ)
    (sep : Pairwise fun i j => Disjoint (closedBall (c i) (β i).rOut) (closedBall (c j) (β j).rOut))
    (i : ι) {x : ℝ} (hx : x ∈ ball (c i) (β i).rIn) :
    finiteCutoffPatch g c β f =ᶠ[𝓝 x] f i := by
  classical
  have outer : x ∈ closedBall (c i) (β i).rOut :=
    mem_closedBall.mpr ((mem_ball.mp hx).le.trans (β i).rIn_lt_rOut.le)
  have zeros (j : ι) (hj : j≠i) : β j =ᶠ[𝓝 x] (fun _=>0) := by
    apply bump_zero_germ
    intro h
    exact Set.disjoint_left.mp (sep hj.symm) outer h
  have all : ∀ᶠ y in 𝓝 x, ∀ j, j≠i → β j y=0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j=i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (zeros j hj).mono fun _ h _=>h
  filter_upwards [(β i).eventuallyEq_one_of_mem_ball hx,all] with y hi hy
  change g y + ∑ j, β j y*(f j y-g y)=f i y
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    rw [hy j hji,zero_mul]
  · simp

/-- Outside every closed cutoff support, the original function and its entire
operator jet are unchanged, rather than merely close. -/
theorem finiteCutoffPatch_outer_germ {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ) {x : ℝ}
    (hx : ∀ i, x ∉ closedBall (c i) (β i).rOut) :
    finiteCutoffPatch g c β f =ᶠ[𝓝 x] g := by
  filter_upwards [eventually_all.mpr fun i => bump_zero_germ (β i) (hx i)] with y hy
  simp [finiteCutoffPatch,hy]

/-- Simplicity of input and operator-output zeros is preserved at each
replacement point because the two full germs agree there. -/
theorem finiteCutoffPatch_inner_jets {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ)
    (sep : Pairwise fun i j => Disjoint (closedBall (c i) (β i).rOut) (closedBall (c j) (β j).rOut))
    (k : ℕ) (A : Row) (i : ι) {x : ℝ} (hx : x ∈ ball (c i) (β i).rIn) :
    finiteCutoffPatch g c β f x=f i x ∧ deriv (finiteCutoffPatch g c β f) x=deriv (f i) x ∧
      applyRow k A (finiteCutoffPatch g c β f) x=applyRow k A (f i) x ∧
      deriv (applyRow k A (finiteCutoffPatch g c β f)) x=deriv (applyRow k A (f i)) x := by
  have h := finiteCutoffPatch_inner_germ g c β f sep i hx
  have out := applyRow_input_germ k A h
  exact ⟨h.eq_of_nhds,h.deriv_eq,out.eq_of_nhds,out.deriv_eq⟩

/-- Exact counting for finitely many disjoint local replacements. The zero
set of the glued function is constructed as the union of the actual local
zero sets; no zero-counting property is postulated for the glued function. -/
theorem finite_local_zero_gluing {ι : Type*} [Fintype ι]
    (F : ℝ→ℝ) (f : ι→ℝ→ℝ) (core : ι→Set ℝ) (K : Set ℝ)
    (sep : Pairwise fun i j => Disjoint (core i) (core j))
    (inside : ∀ i, core i ⊆ K)
    (germs : ∀ i x, x∈core i → F =ᶠ[𝓝 x] f i)
    (outside : ∀ x∈K, (∀ i, x∉core i) → F x≠0)
    (Z : ι→Finset ℝ)
    (zeros : ∀ i x, x∈Z i ↔ x∈core i ∧ f i x=0)
    (simple : ∀ i x, x∈Z i → deriv (f i) x≠0) :
    ∃ S : Finset ℝ,
      (∀ x, x∈S ↔ x∈K ∧ F x=0) ∧ S.card=∑ i, (Z i).card ∧
      ∀ x∈S, deriv F x≠0 := by
  classical
  let S := Finset.univ.biUnion Z
  have disjoint : (Finset.univ : Finset ι).toSet.PairwiseDisjoint Z := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (sep ne) ((zeros i x).mp hi).1 ((zeros j x).mp hj).1
  refine ⟨S,?_,Finset.card_biUnion disjoint,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hc,hz⟩ := (zeros i x).mp hi
      exact ⟨inside i hc,((germs i x hc).eq_of_nhds).trans hz⟩
    · rintro ⟨hx,hz⟩
      have ex : ∃ i, x∈core i := by
        by_contra! hn
        exact outside x hx hn hz
      obtain ⟨i,hi⟩ := ex
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_univ _,(zeros i x).mpr ⟨hi,(germs i x hi).eq_of_nhds.symm.trans hz⟩⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    rw [(germs i x ((zeros i x).mp hi).1).deriv_eq]
    exact simple i x hi

/-- Compact annuli remain zero-free under an actual jointly continuous
parameter family. This is the uniform step needed to choose the cutoff
parameters simultaneously, with no root-loss assumption. -/
theorem compact_eventually_zero_free {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ×ℝ→ℝ} (hF : ∀ x∈K, ContinuousAt F (0,x))
    (zero : ∀ x∈K, F (0,x)≠0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x∈K, F (ε,x)≠0 := by
  exact hK.eventually_forall_of_forall_eventually (fun x hx => (hF x hx).eventually_ne (zero x hx))

/-- The input and output counts in a finite cutoff patch are simultaneous.
Both are the sums of their simple local zero counts once the compact
transition region has been made zero-free. -/
theorem finiteCutoffPatch_counts {ι : Type*} [Fintype ι] (g : ℝ→ℝ) (c : ι→ℝ)
    (β : ∀ i, ContDiffBump (c i)) (f : ι→ℝ→ℝ)
    (sep : Pairwise fun i j => Disjoint (closedBall (c i) (β i).rOut) (closedBall (c j) (β j).rOut))
    (k : ℕ) (A : Row) (K : Set ℝ)
    (inside : ∀ i, ball (c i) (β i).rIn ⊆ K)
    (outside : ∀ x∈K, (∀ i, x∉ball (c i) (β i).rIn) →
      finiteCutoffPatch g c β f x≠0 ∧ applyRow k A (finiteCutoffPatch g c β f) x≠0)
    (Z O : ι→Finset ℝ)
    (inputZeros : ∀ i x, x∈Z i ↔ x∈ball (c i) (β i).rIn ∧ f i x=0)
    (outputZeros : ∀ i x, x∈O i ↔ x∈ball (c i) (β i).rIn ∧ applyRow k A (f i) x=0)
    (inputSimple : ∀ i x, x∈Z i → deriv (f i) x≠0)
    (outputSimple : ∀ i x, x∈O i → deriv (applyRow k A (f i)) x≠0) :
    ∃ S T : Finset ℝ,
      (∀ x, x∈S ↔ x∈K ∧ finiteCutoffPatch g c β f x=0) ∧
      (∀ x, x∈T ↔ x∈K ∧ applyRow k A (finiteCutoffPatch g c β f) x=0) ∧
      S.card=∑ i, (Z i).card ∧ T.card=∑ i, (O i).card ∧
      (∀ x∈S, deriv (finiteCutoffPatch g c β f) x≠0) ∧
      (∀ x∈T, deriv (applyRow k A (finiteCutoffPatch g c β f)) x≠0) := by
  have sep' : Pairwise fun i j => Disjoint (ball (c i) (β i).rIn) (ball (c j) (β j).rIn) := by
    intro i j ne
    apply (sep ne).mono
    · exact fun x hx => mem_closedBall.mpr ((mem_ball.mp hx).le.trans (β i).rIn_lt_rOut.le)
    · exact fun x hx => mem_closedBall.mpr ((mem_ball.mp hx).le.trans (β j).rIn_lt_rOut.le)
  have germs := finiteCutoffPatch_inner_germ g c β f sep
  obtain ⟨S,hS,cardS,simpleS⟩ := finite_local_zero_gluing (finiteCutoffPatch g c β f) f
    (fun i=>ball (c i) (β i).rIn) K sep' inside (fun i x hx=>germs i hx)
    (fun x hx hi=>(outside x hx hi).1) Z inputZeros inputSimple
  obtain ⟨T,hT,cardT,simpleT⟩ := finite_local_zero_gluing (applyRow k A (finiteCutoffPatch g c β f))
    (fun i=>applyRow k A (f i)) (fun i=>ball (c i) (β i).rIn) K sep' inside
    (fun i x hx=>applyRow_input_germ k A (germs i hx))
    (fun x hx hi=>(outside x hx hi).2) O outputZeros outputSimple
  exact ⟨S,T,hS,hT,cardS,cardT,simpleS,simpleT⟩

end MixedLoewner.AngularSubresultant
