import MixedLoewner.NewtonBranch
import MixedLoewner.WeightedRolleGluing

/-! # Persistence of finitely many simple real zeros

The analytic implicit-function theorem constructs the actual root branches.
Compactness excludes additional roots uniformly in the parameter. This is
the real-zero part of the local replacements in Theorem 14.4.
-/
noncomputable section
open Set Filter Finset
open scoped Topology
namespace MixedLoewner.Analytic

lemma spatial_deriv_of_analyticAt {F : ℝ×ℝ→ℝ} {p : ℝ×ℝ}
    (h : AnalyticAt ℝ F p) :
    deriv (fun x=>F (p.1,x)) p.2 = fderiv ℝ F p (0,1) := by
  have hs : HasDerivAt (fun x : ℝ => (p.1,x)) (0,1) p.2 :=
    hasDerivAt_const p.2 p.1 |>.prodMk (hasDerivAt_id p.2)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hs).deriv

/-- All simple roots in a compact interval persist, with the exact same
number and with nonzero derivative. The interval endpoints are zero-free. -/
theorem compact_simple_root_persistence (F : ℝ×ℝ→ℝ) (a b : ℝ) (Z : Finset ℝ)
    (hA : ∀x∈Icc a b, AnalyticAt ℝ F (0,x))
    (hZ : ∀x, x∈Z ↔ x∈Icc a b ∧ F (0,x)=0)
    (hinside : ∀x∈Z, x∈Ioo a b)
    (hsimple : ∀x∈Z, fderiv ℝ F (0,x) (0,1)≠0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∃ S : Finset ℝ,
      (∀x, x∈S ↔ x∈Icc a b ∧ F (ε,x)=0) ∧ S.card=Z.card ∧
      ∀x∈S, deriv (fun t=>F (ε,t)) x≠0 := by
  classical
  let I := {z : ℝ // z∈Z}
  have root (z : I) : F (0,z.val)=0 := ((hZ z.val).mp z.property).2
  have ana (z : I) : AnalyticAt ℝ F (0,z.val) :=
    hA z.val ((hZ z.val).mp z.property).1
  choose g g0 ga gz gu using fun z : I =>
    NewtonBranch.analytic_implicit_branch (ana z) (root z) (hsimple z.val z.property)
  have simple_near (z : I) : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,z.val),
      deriv (fun t=>F (p.1,t)) p.2≠0 := by
    have hev : Continuous (fun L : (ℝ×ℝ→L[ℝ]ℝ) => L (0,1)) :=
      continuous_id.clm_apply continuous_const
    have hn := (hev.continuousAt.comp (ana z).fderiv.continuousAt).eventually_ne
      (hsimple z.val z.property)
    filter_upwards [(ana z).eventually_analyticAt,hn] with p hp hn
    simpa only [spatial_deriv_of_analyticAt hp] using hn
  have coverage : ∀ᶠ ε : ℝ in 𝓝 0, ∀x∈Icc a b, F (ε,x)=0 →
      (∃z : I, x=g z ε) ∧ deriv (fun t=>F (ε,t)) x≠0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    by_cases hroot : F (0,x)=0
    · let z : I := ⟨x,(hZ x).mpr ⟨hx,hroot⟩⟩
      filter_upwards [gu z,simple_near z] with p hp hs
      exact fun hz => ⟨⟨z,hp hz⟩,hs⟩
    · filter_upwards [(hA x hx).continuousAt.eventually_ne hroot] with p hp
      exact fun hz => False.elim (hp hz)
  have branches (z : I) : ∀ᶠ ε : ℝ in 𝓝 0,
      g z ε∈Icc a b ∧ F (ε,g z ε)=0 := by
    have hin : ∀ᶠ ε : ℝ in 𝓝 0, g z ε∈Ioo a b :=
      (ga z).continuousAt.eventually (Ioo_mem_nhds (by rw [g0 z]; exact (hinside z.val z.property).1)
        (by rw [g0 z]; exact (hinside z.val z.property).2))
    filter_upwards [hin,gz z] with ε hi hz
    exact ⟨Ioo_subset_Icc_self hi,hz⟩
  have inj : ∀ᶠ ε : ℝ in 𝓝 0, Function.Injective (fun z : I=>g z ε) := by
    have pair (z w : I) : ∀ᶠ ε : ℝ in 𝓝 0, g z ε=g w ε → z=w := by
      by_cases he : z=w
      · exact Filter.Eventually.of_forall (fun _ _=>he)
      · have ne : g z 0≠g w 0 := by rw [g0 z,g0 w]; exact fun h=>he (Subtype.ext h)
        filter_upwards [((ga z).continuousAt.sub (ga w).continuousAt).eventually_ne
          (sub_ne_zero.mpr ne)] with ε hε
        exact fun heq => False.elim (hε (sub_eq_zero.mpr heq))
    simpa only [Function.Injective] using Filter.eventually_all.mpr (fun z=>
      Filter.eventually_all.mpr (fun w=>pair z w))
  filter_upwards [coverage,Filter.eventually_all.mpr branches,inj] with ε hc hb hi
  let S := Finset.univ.image (fun z : I=>g z ε)
  refine ⟨S,fun x=>?_,?_,fun x hx=>?_⟩
  · constructor
    · intro hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact hb z
    · intro hx
      obtain ⟨z,hz⟩ := (hc x hx.1 hx.2).1
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hz.symm⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
    exact Fintype.card_coe Z
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hc (g z ε) (hb z).1 (hb z).2).2

end MixedLoewner.Analytic
