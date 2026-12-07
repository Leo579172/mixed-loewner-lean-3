import MixedLoewner.WeightedRolleGluing
import MixedLoewner.SmoothPeriodization
import MixedLoewner.FinitePeriodRotation

/-! # Finite local replacements give a genuine periodic perturbation

The correction is the finite sum of the actual compactly supported local
corrections, followed by signed periodization. Both zero sets and all local
operator jets are transported by equality of function germs.
-/
noncomputable section
open Set Filter Finset Metric
open scoped Topology ContDiff BigOperators
namespace MixedLoewner.AngularSubresultant
open Analytic

/-- A concrete local replacement after applying its smooth cutoff. The
finite sets are the exact zero sets of the actual functions on the support
ball; cardinality estimates are supplied by the local construction. -/
structure LocalRollePatch (k : ℕ) (A : Row) (g : ℝ→ℝ) (c r : ℝ) where
  function : ℝ→ℝ
  smooth : ContDiff ℝ ∞ function
  support : tsupport (fun x=>function x-g x)⊆closedBall c r
  inputZeros : Finset ℝ
  outputZeros : Finset ℝ
  input_exact : ∀x,x∈inputZeros ↔ x∈closedBall c r ∧ function x=0
  output_exact : ∀x,x∈outputZeros ↔ x∈closedBall c r ∧ applyRow k A function x=0
  input_simple : ∀x∈inputZeros,deriv function x≠0
  output_simple : ∀x∈outputZeros,deriv (applyRow k A function) x≠0

def localPatchSum {ι : Type*} [Fintype ι] {k : ℕ} {A : Row} {g : ℝ→ℝ}
    {c r : ι→ℝ} (P : ∀i,LocalRollePatch k A g (c i) (r i)) (x : ℝ) : ℝ :=
  g x+∑i,((P i).function x-g x)

lemma localPatchSum_inner {ι : Type*} [Fintype ι] {k : ℕ} {A : Row} {g : ℝ→ℝ}
    {c r : ι→ℝ} (P : ∀i,LocalRollePatch k A g (c i) (r i))
    (sep : Pairwise fun i j=>Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (i : ι) {x : ℝ} (hx : x∈closedBall (c i) (r i)) :
    localPatchSum P =ᶠ[𝓝 x] (P i).function := by
  classical
  have other (j : ι) (hj : j≠i) :
      (fun y=>(P j).function y-g y) =ᶠ[𝓝 x] (0:ℝ→ℝ) := by
    apply not_mem_tsupport_iff_eventuallyEq.mp
    intro h
    exact Set.disjoint_left.mp (sep hj.symm) hx ((P j).support h)
  have all : ∀ᶠ y in 𝓝 x, ∀j,j≠i → (P j).function y-g y=0 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j=i
    · exact Filter.Eventually.of_forall (fun _ h=>(h hj).elim)
    · exact (other j hj).mono (fun _ h _=>h)
  filter_upwards [all] with y hy
  rw [localPatchSum,Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    exact hy j hji
  · simp

lemma localPatchSum_outer {ι : Type*} [Fintype ι] {k : ℕ} {A : Row} {g : ℝ→ℝ}
    {c r : ι→ℝ} (P : ∀i,LocalRollePatch k A g (c i) (r i)) {x : ℝ}
    (hx : ∀i,x∉closedBall (c i) (r i)) : localPatchSum P =ᶠ[𝓝 x] g := by
  have z (i : ι) : (fun y=>(P i).function y-g y) =ᶠ[𝓝 x] (0:ℝ→ℝ) :=
    not_mem_tsupport_iff_eventuallyEq.mp (fun h=>hx i ((P i).support h))
  filter_upwards [Filter.eventually_all.mpr z] with y hy
  simp [localPatchSum,hy]

lemma period_extension_germ {a T : ℝ} (_hT : 0<T) {C c : ℝ→ℝ}
    (support : tsupport c⊆Ioo a (a+T)) (eq : EqOn C c (Icc a (a+T)))
    (seam : ∀n:ℤ,C =ᶠ[𝓝 (a+(n:ℝ)*T)] (0:ℝ→ℝ))
    {x : ℝ} (hx : x∈Icc a (a+T)) : C =ᶠ[𝓝 x] c := by
  by_cases ha : x=a
  · subst x
    have hC : C =ᶠ[𝓝 a] (0:ℝ→ℝ) := by simpa using seam 0
    exact hC.trans (not_mem_tsupport_iff_eventuallyEq.mp
      (fun h=>(lt_irrefl a) (support h).1)).symm
  by_cases hb : x=a+T
  · subst x
    have hC : C =ᶠ[𝓝 (a+T)] (0:ℝ→ℝ) := by simpa using seam 1
    exact hC.trans (not_mem_tsupport_iff_eventuallyEq.mp
      (fun h=>(lt_irrefl (a+T)) (support h).2)).symm
  exact eq.eventuallyEq_of_mem (Icc_mem_nhds (lt_of_le_of_ne hx.1 (Ne.symm ha))
    (lt_of_le_of_ne hx.2 hb))

/-- The global finite gluing step. Only actual local functions and their
proved zero sets are inputs; the global perturbation is constructed here. -/
theorem glue_local_rolle_patches {ι : Type*} [Fintype ι]
    {k : ℕ} {A : Row} {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g)
    {a T σ : ℝ} (hT : 0<T) (hσ : σ≠0) (gp : ∀x,g (x+T)=σ*g x)
    (c r : ι→ℝ) (P : ∀i,LocalRollePatch k A g (c i) (r i))
    (sep : Pairwise fun i j=>Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (inside : ∀i,closedBall (c i) (r i)⊆Ioo a (a+T))
    (outside : ∀x∈Ico a (a+T),(∀i,x∉closedBall (c i) (r i)) →
      g x≠0 ∧ applyRow k A g x≠0) :
    ∃ (v : ℝ→ℝ) (S H : Finset ℝ), ContDiff ℝ ∞ v ∧
      (∀x,v (x+T)=σ*v x) ∧
      (∀x,x∈S ↔ x∈Ico a (a+T) ∧ v x=0) ∧
      (∀x,x∈H ↔ x∈Ico a (a+T) ∧ applyRow k A v x=0) ∧
      S.card=∑i,(P i).inputZeros.card ∧ H.card=∑i,(P i).outputZeros.card ∧
      (∀x∈S,deriv v x≠0) ∧ (∀x∈H,deriv (applyRow k A v) x≠0) := by
  classical
  let u := localPatchSum P
  let correction : ℝ→ℝ := fun x=>∑i,((P i).function x-g x)
  have csmooth : ContDiff ℝ ∞ correction :=
    ContDiff.sum (fun i _=>(P i).smooth.sub hg)
  have supp : tsupport correction⊆⋃i,closedBall (c i) (r i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun _=>isClosed_closedBall))
    intro x hx
    by_contra! hn
    have hn : ∀i,x∉closedBall (c i) (r i) := by simpa using hn
    have z (i : ι) : (P i).function x-g x=0 :=
      image_eq_zero_of_nmem_tsupport (f:=fun y=>(P i).function y-g y)
        (fun h=>hn i ((P i).support h))
    apply hx
    change (∑i,((P i).function x-g x))=0
    exact Finset.sum_eq_zero (fun i _=>z i)
  have suppperiod : tsupport correction⊆Ioo a (a+T) := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (supp hx)
    exact inside i hi
  obtain ⟨C,hC,pC,eC,zC⟩ := smooth_signed_periodization hT hσ csmooth suppperiod
  let v : ℝ→ℝ := fun x=>g x+C x
  have veq (x : ℝ) (hx : x∈Icc a (a+T)) : v =ᶠ[𝓝 x] u := by
    exact (Filter.EventuallyEq.rfl (f:=g)).add (period_extension_germ hT suppperiod eC zC hx)
  have inn (i : ι) (x : ℝ) (hx : x∈closedBall (c i) (r i)) :
      v =ᶠ[𝓝 x] (P i).function :=
    (veq x (Ioo_subset_Icc_self (inside i hx))).trans (localPatchSum_inner P sep i hx)
  have out (x : ℝ) (hx : x∈Ico a (a+T)) (hn : ∀i,x∉closedBall (c i) (r i)) :
      v =ᶠ[𝓝 x] g :=
    (veq x ⟨hx.1,hx.2.le⟩).trans (localPatchSum_outer P hn)
  have inperiod (i : ι) : closedBall (c i) (r i)⊆Ico a (a+T) :=
    fun x hx=>⟨(inside i hx).1.le,(inside i hx).2⟩
  obtain ⟨S,hs,sc,ss⟩ := finite_local_zero_gluing v (fun i=>(P i).function)
    (fun i=>closedBall (c i) (r i)) (Ico a (a+T)) sep inperiod inn
    (fun x hx hn=>by rw [(out x hx hn).eq_of_nhds]; exact (outside x hx hn).1)
    (fun i=>(P i).inputZeros) (fun i=>(P i).input_exact) (fun i=>(P i).input_simple)
  obtain ⟨H,hh,hc,hsimple⟩ := finite_local_zero_gluing (applyRow k A v)
    (fun i=>applyRow k A (P i).function) (fun i=>closedBall (c i) (r i))
    (Ico a (a+T)) sep inperiod (fun i x hx=>applyRow_input_germ k A (inn i x hx))
    (fun x hx hn=>by rw [(applyRow_input_germ k A (out x hx hn)).eq_of_nhds]; exact (outside x hx hn).2)
    (fun i=>(P i).outputZeros) (fun i=>(P i).output_exact) (fun i=>(P i).output_simple)
  refine ⟨v,S,H,hg.add hC,?_,hs,hh,sc,hc,ss,hsimple⟩
  intro x
  dsimp [v]
  rw [gp,pC]
  ring

end MixedLoewner.AngularSubresultant
