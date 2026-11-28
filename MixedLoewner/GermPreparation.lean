import MixedLoewner.ContourPreparation
import Mathlib.Analysis.Complex.AbsMax

/-! # Germ preparation with uniform control of the unit

An analytic germ whose central fiber is nontrivial supplies its own
isolating disk, a single common ramification, and a complete list of analytic
root germs there. The modulus of the residual unit is uniformly bounded
below, by the maximum modulus principle applied to its reciprocal on each fiber.
-/

noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

/-- A small common polydisk where the central fiber has no root away from the center. -/
theorem exists_germ_preparation_disk {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hreg : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z) = 0) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) r) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r → F (0,z) ≠ 0 := by
  have hs : AnalyticAt ℂ (fun z : ℂ => F (0,z)) 0 := hF.comp (analyticAt_const.prod analyticAt_id)
  have hnear := eventually_nhdsWithin_iff.mp (hs.eventually_eq_zero_or_eventually_ne_zero.resolve_left hreg)
  obtain ⟨d, hd, hdz⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨R,hR,hpol⟩ := hF.exists_ball_analyticOnNhd
  let r := min R d / 2
  have hp : 0 < r := half_pos (lt_min hR hd)
  have hmin : r < min R d := half_lt_self (lt_min hR hd)
  have hrR := hmin.trans_le (min_le_left _ _)
  have hrd := hmin.trans_le (min_le_right _ _)
  refine ⟨r,r,hp,hp,hpol.mono ?_,?_⟩
  · intro z hz
    have h1 : dist z.1 (0:ℂ) < R := (mem_closedBall.mp hz.1).trans_lt hrR
    have h2 : dist z.2 (0:ℂ) < R := (mem_closedBall.mp hz.2).trans_lt hrR
    change max (dist z.1 (0:ℂ)) (dist z.2 (0:ℂ)) < R
    exact max_lt h1 h2
  · intro z h0 hle
    exact hdz (by simpa using hle.trans_lt hrd) (norm_pos_iff.mp h0)

/-- Exact multiset support, for all isolated or multiple zeros in the disk. -/
theorem mem_analyticDiskRootMultiset {f : ℂ → ℂ} (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hn : ∀ z : ℂ, ‖z-c‖=r → f z≠0) (a : ℂ) :
    a ∈ analyticDiskRootMultiset f c r ↔ ‖a-c‖<r ∧ f a=0 := by
  have hZ := (analytic_disk_winding c hr hf hn).1
  rw [analyticDiskRootMultiset,Multiset.mem_bind]
  constructor
  · rintro ⟨b,hb,h⟩
    exact (Multiset.eq_of_mem_replicate h) ▸ ((hZ b).mp hb)
  · rintro ⟨ha,hz⟩
    refine ⟨a,(hZ a).mpr ⟨ha,hz⟩,Multiset.mem_replicate.mpr ⟨?_,rfl⟩⟩
    have hb : c+(r:ℂ) ∈ closedBall c r := by simp [mem_closedBall,dist_eq_norm,abs_of_pos hr]
    have hgerm : (hf _ hb).order ≠ ⊤ := by
      rw [(hf _ hb).order_eq_zero_iff.mpr (hn _ (by simp [abs_of_pos hr]))]; simp
    have haK : a ∈ closedBall c r := by simpa [mem_closedBall,dist_eq_norm] using ha.le
    have hnt := hf.order_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hb haK hgerm
    rw [analyticMultiplicity_eq (hf _ haK)]
    intro h
    have he := ENat.coe_toNat hnt
    rw [h, Nat.cast_zero] at he
    exact ((hf a haK).order_eq_zero_iff.mp he.symm) hz

def rootProduct (S : Multiset ℂ) (z : ℂ) : ℂ := (S.map (fun a => z-a)).prod

private theorem product_bind (T : Multiset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    rootProduct (T.bind (fun a => Multiset.replicate (m a) a)) z =
      (T.map (fun a => (z-a)^m a)).prod := by
  induction T using Multiset.induction_on with
  | empty => simp [rootProduct]
  | cons a T ih => simpa [rootProduct] using congrArg (fun u : ℂ => (z-a)^m a * u) ih

theorem exists_disk_unit {f : ℂ → ℂ} (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) r)) (hn : ∀ z : ℂ, ‖z‖=r → f z≠0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0:ℂ) r) ∧
      (∀ z ∈ closedBall (0:ℂ) r, g z ≠ 0) ∧
      ∀ y, f y = rootProduct (analyticDiskRootMultiset f 0 r) y * g y := by
  have hb : (r:ℂ) ∈ closedBall (0:ℂ) r := by simp [abs_of_pos hr]
  have hgerm : (hf _ hb).order ≠ ⊤ := by
    rw [(hf _ hb).order_eq_zero_iff.mpr (hn _ (by simp [abs_of_pos hr]))]; simp
  have ord (a : ℂ) (ha : a ∈ closedBall (0:ℂ) r) : (hf a ha).order ≠ ⊤ :=
    hf.order_ne_top_of_isPreconnected (convex_closedBall (0:ℂ) r).isPreconnected hb ha hgerm
  obtain ⟨T,g,hT,hg,hgn,he⟩ := factor_analytic_zeros_with_unit (isCompact_closedBall _ _) hf ord
  have ht : T = analyticDiskZeros f 0 r := by
    ext a
    rw [hT,(analytic_disk_winding 0 hr hf (by simpa using hn)).1]
    simp only [mem_closedBall,dist_zero_right,sub_zero]
    exact ⟨fun ⟨h,hz⟩ => ⟨h.lt_of_ne (fun hh => hn _ hh hz),hz⟩, fun ⟨h,hz⟩ => ⟨h.le,hz⟩⟩
  refine ⟨g,hg,hgn,fun y => ?_⟩
  rw [he y, analyticDiskRootMultiset,product_bind,←ht]
  rfl

private theorem product_bound (S : Multiset ℂ) (r : ℝ) (hr : 0 ≤ r) (hS : ∀ a ∈ S, ‖a‖≤r)
    (z : ℂ) (hz : ‖z‖ ≤ r) : ‖rootProduct S z‖ ≤ (2*r)^S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [rootProduct]
  | cons a S ih =>
    have hb : ‖z-a‖ ≤ 2*r := (norm_sub_le z a).trans (by linarith [hS a (by simp)])
    have hrec := ih (fun b h => hS b (Multiset.mem_cons_of_mem h))
    simpa only [rootProduct,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ',
      norm_mul] using mul_le_mul hb hrec (norm_nonneg _) (by linarith : 0≤2*r)

theorem uniform_fiber_product_lower (F : ℂ × ℂ → ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) r))
    (hn : ∀ z ∈ sphere (0:ℂ) r, F (0,z) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:ℂ),
      (∀ a : ℂ, a ∈ fiberRoots F 0 r x ↔ ‖a‖ < r ∧ F (x,a)=0) ∧
      ∀ y : ℂ, ‖y‖ ≤ r → C * ‖rootProduct (fiberRoots F 0 r x) y‖ ≤ ‖F (x,y)‖ := by
  obtain ⟨δ,hδ,hδR,hclose⟩ := disk_parameter_close hr hR hF.continuousOn hn
  let K := closedBall (0:ℂ) δ ×ˢ sphere (0:ℂ) r
  have hsub : K ⊆ closedBall (0:ℂ) R ×ˢ closedBall (0:ℂ) r :=
    fun _ h => ⟨closedBall_subset_closedBall hδR h.1,sphere_subset_closedBall h.2⟩
  have hKne : K.Nonempty := ⟨(0,circleMap 0 r 0),mem_closedBall_self hδ.le,circleMap_mem_sphere _ hr.le _⟩
  have hfree (p : ℂ × ℂ) (hp : p ∈ K) : F p ≠ 0 := by
    have h := hclose _ hp.1 _ hp.2
    intro hz
    simp [hz] at h
  obtain ⟨p,hp,hmin⟩ := ((isCompact_closedBall (0:ℂ) δ).prod (isCompact_sphere (0:ℂ) r)).exists_isMinOn
    hKne ((hF.continuousOn.mono hsub).norm)
  let B := (2*r)^(fiberRoots F 0 r 0).card
  have hB : 0<B := pow_pos (by linarith) _
  have hp0 : 0<‖F p‖ := norm_pos_iff.mpr (hfree p hp)
  refine ⟨‖F p‖/B,div_pos hp0 hB,?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℂ) hδ, (fiber_card_and_moments F 0 hr hR hF hn).1] with x hx hcard
  have hs : AnalyticOnNhd ℂ (fun z => F (x,z)) (closedBall (0:ℂ) r) := fun z hz =>
    (hF (x,z) ⟨closedBall_subset_closedBall hδR hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hns (z : ℂ) (hz : ‖z‖=r) : F (x,z) ≠ 0 := hfree _ ⟨hx,by simpa using hz⟩
  have support (a : ℂ) : a ∈ fiberRoots F 0 r x ↔ ‖a‖<r ∧ F (x,a)=0 := by
    simpa only [fiberRoots,sub_zero] using mem_analyticDiskRootMultiset 0 hr hs (by simpa using hns) a
  obtain ⟨g,hg,hgn,he⟩ := exists_disk_unit r hr hs hns
  let u (z : ℂ) := (g z)⁻¹
  have hu : AnalyticOnNhd ℂ u (closedBall (0:ℂ) r) := fun z hz => (hg z hz).inv (hgn z hz)
  have hbd (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) r)) : ‖u z‖ ≤ B/‖F p‖ := by
    have hzs : z ∈ sphere (0:ℂ) r := frontier_ball (0:ℂ) hr.ne' ▸ hz
    have hz' : ‖z‖=r := by simpa using hzs
    have hmin' : ‖F p‖ ≤ ‖F (x,z)‖ := hmin (show (x,z) ∈ K from ⟨hx,hzs⟩)
    have hprod := product_bound (fiberRoots F 0 r x) r hr.le (fun a ha => ((support a).mp ha).1.le) z hz'.le
    rw [hcard] at hprod
    have hprod' : ‖rootProduct (fiberRoots F 0 r x) z‖ ≤ B := hprod
    rw [he z,norm_mul] at hmin'
    change ‖(g z)⁻¹‖ ≤ B/‖F p‖
    rw [norm_inv,inv_eq_one_div,div_le_div_iff₀ (norm_pos_iff.mpr (hgn z (sphere_subset_closedBall hzs))) hp0,one_mul]
    exact hmin'.trans (mul_le_mul_of_nonneg_right hprod' (norm_nonneg _))
  refine ⟨support,?_⟩
  intro y hy
  have hyK : y ∈ closedBall (0:ℂ) r := by simpa using hy
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := r))
    (hu.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl hbd
    (show y ∈ closure (ball (0:ℂ) r) by rwa [closure_ball _ hr.ne'])
  change ‖(g y)⁻¹‖ ≤ B/‖F p‖ at H
  rw [norm_inv,inv_eq_one_div,div_le_div_iff₀ (norm_pos_iff.mpr (hgn y hyK)) hp0, one_mul] at H
  have hlow : ‖F p‖/B ≤ ‖g y‖ := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using H)
  rw [he y,norm_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlow (norm_nonneg (rootProduct (fiberRoots F 0 r x) y))

/-- Root-germ preparation including exact support, multiplicities, branch origins
and a positive uniform lower bound for the remaining unit. -/
theorem germ_puiseux_product_full {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hreg : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z)=0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), (∀ a ∈ hs, AnalyticAt ℂ a 0 ∧ a 0=0) ∧
      ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ t in 𝓝 (0:ℂ),
        fiberRoots F 0 r (t^E) = (hs.map (fun a => a t) : List ℂ) ∧
        (∀ y : ℂ, y ∈ hs.map (fun a => a t) ↔ ‖y‖<r ∧ F (t^E,y)=0) ∧
        ∀ y : ℂ, ‖y‖≤r → C*‖(hs.map (fun a => y-a t)).prod‖ ≤ ‖F (t^E,y)‖ := by
  obtain ⟨r,R,hr,hR,hF',hiso⟩ := exists_germ_preparation_disk hF hreg
  have hn (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : F (0,z) ≠ 0 := by
    have h : ‖z‖=r := by simpa using hz
    exact hiso z (h.symm ▸ hr) h.le
  obtain ⟨E,hE,hs,_,ha,hroots⟩ := convergent_analytic_fiber_roots F 0 hr hR hF' hn
  obtain ⟨C,hC,hlower⟩ := uniform_fiber_product_lower F hr hR hF' hn
  have h0 : fiberRoots F 0 r 0 = (hs.map (fun a => a 0) : List ℂ) := by
    simpa [zero_pow hE.ne'] using hroots.self_of_nhds
  have roots0 := hlower.self_of_nhds
  have ha0 (a : ℂ → ℂ) (ha : a ∈ hs) : a 0=0 := by
    by_contra h
    have hm : a 0 ∈ fiberRoots F 0 r 0 := by
      rw [h0]
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
    have hh := (roots0.1 (a 0)).mp hm
    exact hiso (a 0) (norm_pos_iff.mpr h) hh.1.le hh.2
  refine ⟨E,hE,hs,fun a h => ⟨ha a h,ha0 a h⟩,C,r,hC,hr,?_⟩
  have ht : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using (continuousAt_id.pow E : ContinuousAt (fun t : ℂ => t^E) 0).tendsto
  filter_upwards [hroots,ht.eventually hlower] with t he hb
  refine ⟨he,?_,?_⟩
  · intro y
    have hy := hb.1 y
    rwa [he] at hy
  · intro y hy
    have hh := hb.2 y hy
    rw [he] at hh
    simpa [rootProduct,List.map_map,Function.comp_def] using hh

/-- A germ useful for uniform real lower estimates: every branch is an actual
zero and the product has a uniform positive unit bound. -/
theorem germ_puiseux_product_lower {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hreg : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z)=0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ), (∀ a ∈ hs, AnalyticAt ℂ a 0 ∧ a 0=0) ∧
      ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ t in 𝓝 (0:ℂ),
        (∀ a ∈ hs, F (t^E,a t)=0 ∧ ‖a t‖<r) ∧
        ∀ y : ℂ, ‖y‖≤r → C*‖(hs.map (fun a => y-a t)).prod‖ ≤ ‖F (t^E,y)‖ := by
  obtain ⟨E,hE,hs,ha,C,r,hC,hr,h⟩ := germ_puiseux_product_full hF hreg
  refine ⟨E,hE,hs,ha,C,r,hC,hr,?_⟩
  filter_upwards [h] with t h
  refine ⟨fun a ha => ?_,h.2.2⟩
  have H := (h.2.1 (a t)).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  exact ⟨H.2,H.1⟩

end MixedLoewner.Analytic
