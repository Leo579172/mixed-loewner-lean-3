import MixedLoewner.GermPreparation
import MixedLoewner.ChartDivision

/-! # A joint analytic unit in the ramified Puiseux factorization

Each analytic root graph divides the pulled-back bivariate germ by analytic
coordinate division. The fiberwise factorizations permit cancellation
on the graph by continuity in the second variable, also for repeated graphs.
The last quotient is a joint analytic unit. -/

noncomputable section
open Complex Metric Set Filter
open scoped Topology
namespace MixedLoewner.Analytic

private def graphProduct (hs : List (ℂ → ℂ)) (z : ℂ × ℂ) :=
  (hs.map (fun h => z.2-h z.1)).prod

private theorem graphProduct_slice (hs : List (ℂ → ℂ)) (x : ℂ) :
    Continuous (fun y => graphProduct hs (x,y)) := by
  induction hs with
  | nil => exact continuous_const
  | cons h hs ih =>
    simpa [graphProduct] using (continuous_id.sub (continuous_const (y := h x))).mul ih

/-- Analytic division by a general root graph, via translation and exchange of axes. -/
theorem divide_analytic_graph {F : ℂ × ℂ → ℂ} {a : ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (ha : AnalyticAt ℂ a 0) (h0 : a 0 = 0) (hz : ∀ᶠ t in 𝓝 0, F (t,a t)=0) :
    ∃ Q : ℂ × ℂ → ℂ, AnalyticAt ℂ Q (0,0) ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), F z = (z.2-a z.1)*Q z := by
  let A (z : ℂ × ℂ) : ℂ × ℂ := (z.2,z.1+a z.2)
  let B (z : ℂ × ℂ) : ℂ × ℂ := (z.2-a z.1,z.1)
  have hS : AnalyticAt ℂ (fun z : ℂ × ℂ => a z.2) (0,0) := ha.comp_of_eq analyticAt_snd rfl
  have hT : AnalyticAt ℂ (fun z : ℂ × ℂ => a z.1) (0,0) := ha.comp_of_eq analyticAt_fst rfl
  have hA : AnalyticAt ℂ A (0,0) := analyticAt_snd.prod (analyticAt_fst.add hS)
  have hB : AnalyticAt ℂ B (0,0) := (analyticAt_snd.sub hT).prod analyticAt_fst
  have hA0 : A (0,0) = (0,0) := by simp [A,h0]
  have hB0 : B (0,0) = (0,0) := by simp [B,h0]
  obtain ⟨g,hg,he⟩ := MixedLoewner.ChartDivision.exists_analytic_divide_of_boundary_zero
    (hF.comp_of_eq hA hA0) (show ∀ᶠ t : ℂ in 𝓝 0, (F ∘ A) (0,t)=0 by simpa [A] using hz)
  refine ⟨g ∘ B,hg.comp_of_eq hB hB0,?_⟩
  have ht : Tendsto B (𝓝 (0,0)) (𝓝 (0,0)) := by simpa only [hB0] using hB.continuousAt.tendsto
  filter_upwards [ht.eventually he] with z hz
  simpa [A,B] using hz

private def verticalContinuous (G : ℂ × ℂ → ℂ) : Prop :=
  ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), ContinuousAt (fun y => G (z.1,y)) z.2

private theorem cancel_graph {a : ℂ → ℂ} {F G : ℂ × ℂ → ℂ}
    (hf : verticalContinuous F) (hg : verticalContinuous G)
    (he : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), (z.2-a z.1)*F z=(z.2-a z.1)*G z) :
    F =ᶠ[𝓝 (0,0)] G := by
  filter_upwards [hf,hg,he.eventually_nhds] with z hF hG hloc
  by_cases hz : z.2 = a z.1
  · have hs : Tendsto (fun y : ℂ => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have ev : (fun y => F (z.1,y)) =ᶠ[𝓝[≠] z.2] fun y => G (z.1,y) := by
      filter_upwards [(hs.eventually hloc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hne
      exact mul_left_cancel₀ (sub_ne_zero.mpr (fun h => hne (h.trans hz.symm))) hy
    exact tendsto_nhds_unique_of_eventuallyEq hF.continuousWithinAt hG.continuousWithinAt ev
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hz) hloc.self_of_nhds

private theorem joint_quotient_of_slices (hs : List (ℂ → ℂ))
    (ha : ∀ a ∈ hs, AnalyticAt ℂ a 0 ∧ a 0=0) {F V : ℂ × ℂ → ℂ}
    (hF : AnalyticAt ℂ F (0,0)) (hV : verticalContinuous V)
    (he : F =ᶠ[𝓝 (0,0)] fun z => graphProduct hs z * V z) :
    AnalyticAt ℂ V (0,0) := by
  induction hs generalizing F with
  | nil =>
    apply hF.congr
    simpa only [graphProduct,List.map_nil,List.prod_nil,one_mul] using he
  | cons a hs ih =>
    have ha' := ha a (by simp)
    have hmap : Tendsto (fun t => (t,a t)) (𝓝 0) (𝓝 (0,0)) := by
      simpa only [ha'.2] using (continuousAt_id.prodMk ha'.1.continuousAt).tendsto
    obtain ⟨Q,hQ,hdiv⟩ := divide_analytic_graph hF ha'.1 ha'.2 (by
      filter_upwards [hmap.eventually he] with t ht
      simpa [graphProduct] using ht)
    have cq : verticalContinuous Q := by
      filter_upwards [hQ.eventually_continuousAt] with z hz
      exact hz.comp (continuous_const.prodMk continuous_id).continuousAt
    have cv : verticalContinuous (fun z => graphProduct hs z * V z) :=
      hV.mono (fun z hz => (graphProduct_slice hs z.1).continuousAt.mul hz)
    apply ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hQ
    apply cancel_graph cq cv (a := a)
    filter_upwards [hdiv,he] with z h1 h2
    simpa only [graphProduct,List.map_cons,List.prod_cons,mul_assoc] using h1.symm.trans h2

/-- Any convergent ramification that enumerates the correct fiber root multiset
gives a factorization by a single jointly analytic nonvanishing unit. -/
theorem ramified_unit_of_fiberRoots {F : ℂ × ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) r))
    (hn : ∀ z ∈ sphere (0:ℂ) r, F (0,z)≠0)
    {E : ℕ} (hE : 0<E) (hs : List (ℂ → ℂ)) (ha : ∀ a ∈ hs, AnalyticAt ℂ a 0 ∧ a 0=0)
    (hroots : ∀ᶠ t : ℂ in 𝓝 0, fiberRoots F 0 r (t^E) = (hs.map (fun h => h t) : List ℂ)) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,0) ∧ U (0,0) ≠ 0 ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), F (z.1^E,z.2)=U z*(hs.map (fun a => z.2-a z.1)).prod := by
  classical
  obtain ⟨δ,hδ,hδR,hclose⟩ := disk_parameter_close hr hR hF.continuousOn hn
  let Good (t : ℂ) (g : ℂ → ℂ) := AnalyticOnNhd ℂ g (closedBall (0:ℂ) r) ∧
      (∀ y ∈ closedBall (0:ℂ) r, g y ≠ 0) ∧
      ∀ y : ℂ, F (t^E,y)=graphProduct hs (t,y)*g y
  have ht : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using (continuousAt_id.pow E : ContinuousAt (fun t : ℂ => t^E) 0).tendsto
  have hab : ∀ᶠ t : ℂ in 𝓝 0, ∃ g, Good t g := by
    filter_upwards [ht.eventually (closedBall_mem_nhds (0:ℂ) hδ),hroots] with t hδt hrt
    have hA : AnalyticOnNhd ℂ (fun z => F (t^E,z)) (closedBall (0:ℂ) r) := fun z h =>
      (hF (t^E,z) ⟨closedBall_subset_closedBall hδR hδt,h⟩).comp (analyticAt_const.prod analyticAt_id)
    have hB (z : ℂ) (hz : ‖z‖=r) : F (t^E,z) ≠ 0 := by
      intro h
      have H := hclose _ hδt z (by simpa using hz)
      simp [h] at H
    obtain ⟨g,hg,hgn,he⟩ := exists_disk_unit r hr hA hB
    refine ⟨g,hg,hgn,fun y => ?_⟩
    have hh := he y
    change F (t^E,y) = rootProduct (fiberRoots F 0 r (t^E)) y * g y at hh
    rw [hrt] at hh
    simpa [rootProduct,graphProduct,List.map_map,Function.comp_def] using hh
  let V (p : ℂ × ℂ) := if h : ∃ g, Good p.1 g then h.choose p.2 else 1
  have hgood : ∀ᶠ t : ℂ in 𝓝 0, Good t (fun y => V (t,y)) := by
    filter_upwards [hab] with t h
    simpa only [V,dif_pos h] using h.choose_spec
  have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (0,0)) (𝓝 0) := continuous_fst.continuousAt.tendsto
  have hsnd : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (0,0)) (𝓝 0) := continuous_snd.continuousAt.tendsto
  have cv : verticalContinuous V := by
    filter_upwards [hfst.eventually hgood,hsnd.eventually (closedBall_mem_nhds (0:ℂ) hr)] with z hz hy
    exact (hz.1 z.2 hy).continuousAt
  have heq : (fun z : ℂ × ℂ => F (z.1^E,z.2)) =ᶠ[𝓝 (0,0)] fun z => graphProduct hs z * V z :=
    (hfst.eventually hgood).mono (fun z h => h.2.2 z.2)
  have hF0 := hF (0,0) ⟨mem_closedBall_self hR.le,mem_closedBall_self hr.le⟩
  have hmap : AnalyticAt ℂ (fun z : ℂ × ℂ => (z.1^E,z.2)) (0,0) :=
    (analyticAt_fst.pow E).prod analyticAt_snd
  exact ⟨V, joint_quotient_of_slices hs ha (hF0.comp_of_eq hmap (by simp [zero_pow hE.ne'])) cv heq,
    hgood.self_of_nhds.2.1 0 (mem_closedBall_self hr.le), heq.mono fun z h => h.trans (mul_comm _ _)⟩

theorem germ_puiseux_unit_factorization {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hreg : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z)=0) :
    ∃ E : ℕ, 0<E ∧ ∃ hs : List (ℂ → ℂ), (∀ a ∈ hs, AnalyticAt ℂ a 0 ∧ a 0=0) ∧
      ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,0) ∧ U (0,0) ≠ 0 ∧
        ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), F (z.1^E,z.2)=U z*(hs.map (fun a => z.2-a z.1)).prod := by
  obtain ⟨r,R,hr,hR,hA,hiso⟩ := exists_germ_preparation_disk hF hreg
  have hn (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : F (0,z)≠0 := by
    have h : ‖z‖=r := by simpa using hz
    exact hiso z (h.symm ▸ hr) h.le
  obtain ⟨E,hE,hs,_,ha,he⟩ := convergent_analytic_fiber_roots F 0 hr hR hA hn
  have h0 : fiberRoots F 0 r 0 = (hs.map (fun a => a 0) : List ℂ) := by
    simpa [zero_pow hE.ne'] using he.self_of_nhds
  have hslice : AnalyticOnNhd ℂ (fun z : ℂ => F (0,z)) (closedBall (0:ℂ) r) := fun z hz =>
    (hA (0,z) ⟨mem_closedBall_self hR.le,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hreg0 (a : ℂ → ℂ) (h : a ∈ hs) : a 0=0 := by
    by_contra hz
    have hm : a 0 ∈ fiberRoots F 0 r 0 := by rw [h0]; exact List.mem_map.mpr ⟨a,h,rfl⟩
    have ha' := (mem_analyticDiskRootMultiset 0 hr hslice (fun z hz => hn _ (by simpa using hz)) _).mp hm
    have hh : ‖a 0‖ < r := by simpa using ha'.1
    exact hiso _ (norm_pos_iff.mpr hz) hh.le ha'.2
  have hbranches := fun a h => And.intro (ha a h) (hreg0 a h)
  exact ⟨E,hE,hs,hbranches,ramified_unit_of_fiberRoots hr hR hA hn hE hs hbranches he⟩

end MixedLoewner.Analytic
