import MixedLoewner.RealGermPair
import MixedLoewner.GradientBranchPreparation

/-! A determinant-one change of transverse coordinate fixing the horizontal
tangent pointwise. Both real characteristic components transform with no scalar
factor. A common transverse direction makes both nonzero analytic germs regular
on the preparation fiber. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

/-- The linear map `(x,y) ↦ (x+τy,y)`. -/
def tangentShear (τ : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + τ • (ofRealCLM.comp imCLM)

@[simp] theorem tangentShear_apply (τ : ℝ) (z : ℂ) :
    tangentShear τ z = z + ((τ * z.im : ℝ) : ℂ) := by
  simp [tangentShear, Complex.real_smul]

@[simp] theorem tangentShear_one (τ : ℝ) : tangentShear τ 1 = 1 := by simp
@[simp] theorem tangentShear_transDirection (τ c : ℝ) :
    tangentShear τ (transDirection (c+τ)) = transDirection c := by
  simp [transDirection]
  ring

/-- Pull back iterated constant directional derivatives by a real linear map. -/
theorem directions_linear_pullback (L : ℂ →L[ℝ] ℂ) (vs : List ℂ)
    {u : ℂ → ℝ} {z : ℂ} (hu : AnalyticAt ℝ u (L z)) :
    directions vs (u ∘ L) =ᶠ[𝓝 z] directions (vs.map L) u ∘ L := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have he := ih.fderiv (𝕜 := ℝ)
    have ht := L.continuous.continuousAt.tendsto.eventually (directions_analyticAt hu (vs.map L)).eventually_analyticAt
    filter_upwards [he,ht] with x hx ax
    change fderiv ℝ (directions vs (u ∘ L)) x v = fderiv ℝ (directions (vs.map L) u) (L x) (L v)
    rw [hx, (ax.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    rfl

theorem directions_tangentShear (τ : ℝ) (cs : List ℝ) {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) :
    directions ((cs.map (· + τ)).map transDirection) (u ∘ tangentShear τ) =ᶠ[𝓝 0]
      directions (cs.map transDirection) u ∘ tangentShear τ := by
  have ha : AnalyticAt ℝ u (tangentShear τ 0) := by simpa only [map_zero] using hu
  simpa only [List.map_map, Function.comp_def,tangentShear_transDirection] using
    directions_linear_pullback (tangentShear τ) ((cs.map (· + τ)).map transDirection) ha

theorem characteristicH_tangentShear {d : ℕ} (c : Fin d → ℝ) (τ : ℝ)
    {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) :
    characteristicH (fun i => c i + τ) (u ∘ tangentShear τ) =ᶠ[𝓝 0]
      characteristicH c u ∘ tangentShear τ := by
  have h := directions_tangentShear τ (Finset.univ.toList.map c) hu
  simpa only [characteristicH,List.map_map,Function.comp_def] using h

theorem characteristicY_tangentShear {d : ℕ} (c w : Fin d → ℝ) (τ : ℝ)
    {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) :
    characteristicY (fun i => c i + τ) w (u ∘ tangentShear τ) =ᶠ[𝓝 0]
      characteristicY c w u ∘ tangentShear τ := by
  have ha : AnalyticAt ℝ u (tangentShear τ 0) := by simpa only [map_zero] using hu
  have each (i : Fin d) :
      directions (1 :: (Finset.univ.erase i).toList.map (fun j => transDirection (c j+τ))) (u ∘ tangentShear τ)
        =ᶠ[𝓝 0] directions (1 :: (Finset.univ.erase i).toList.map (fun j => transDirection (c j))) u ∘ tangentShear τ := by
    simpa only [List.map_cons,List.map_map,Function.comp_def,tangentShear_transDirection,tangentShear_one] using
      directions_linear_pullback (tangentShear τ)
        (1 :: (Finset.univ.erase i).toList.map (fun j => transDirection (c j+τ))) ha
  filter_upwards [Filter.eventually_all.mpr each] with x hx
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (w i * ·) (hx i)

private theorem nonflat_mul {u v : ℂ → ℝ} (au : AnalyticAt ℝ u 0) (av : AnalyticAt ℝ v 0)
    (nu : ¬u=ᶠ[𝓝 0] 0) (nv : ¬v=ᶠ[𝓝 0] 0) : ¬(fun z => u z * v z)=ᶠ[𝓝 0] 0 := by
  intro e
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (au.eventually_analyticAt.and (av.eventually_analyticAt.and e))
  let B := ball (0:ℂ) r
  have b0 : B ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ hr
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ B, u z ≠ 0 := by
    by_contra! h
    exact nu (Filter.mem_of_superset b0 (fun x hx => h x hx))
  have br : B ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have ax (x : ℂ) (hx : x ∈ B) := hh (show dist x 0 < r from hx)
  have locally : v=ᶠ[𝓝 z] 0 := by
    filter_upwards [br,(ax z hz).1.continuousAt.eventually_ne hn] with x hx hu
    exact (mul_eq_zero.mp (ax x hx).2.2).resolve_left hu
  have eq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := v) (g := 0) (fun x hx => (ax x hx).2.1) (fun _ _ => analyticAt_const)
    (convex_ball (0:ℂ) r).isPreconnected hz locally
  exact nv (Filter.mem_of_superset b0 fun _ hx => eq hx)

theorem exists_common_transverse {u v : ℂ → ℝ} (au : AnalyticAt ℝ u 0) (av : AnalyticAt ℝ v 0)
    (nu : ¬u=ᶠ[𝓝 0] 0) (nv : ¬v=ᶠ[𝓝 0] 0) :
    ∃ τ : ℝ, (¬∀ᶠ y : ℝ in 𝓝 0, u (tangentShear τ ⟨0,y⟩)=0) ∧
      (¬∀ᶠ y : ℝ in 𝓝 0, v (tangentShear τ ⟨0,y⟩)=0) := by
  have nzim : ¬ im=ᶠ[𝓝 (0:ℂ)] 0 := by
    intro h
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
    have := hb (y := (r/2:ℝ)*I) (by simp [norm_mul,abs_of_pos hr]; linarith)
    exact (ne_of_gt (half_pos hr)) (by simpa using this)
  let F := fun z : ℂ => (u z*v z)*z.im
  have aF : AnalyticAt ℝ F 0 := (au.fun_mul av).fun_mul (imCLM.analyticAt _)
  have nF : ¬F=ᶠ[𝓝 0] 0 := nonflat_mul (au.fun_mul av) (imCLM.analyticAt _) (nonflat_mul au av nu nv) nzim
  obtain ⟨w,hw⟩ := Analytic.Gradient.nonflat_line aF nF
  have wi : w.im ≠ 0 := by
    intro e
    apply hw
    exact Filter.Eventually.of_forall (fun t => by simp [F,Complex.real_smul,e])
  let τ := w.re/w.im
  have line (t : ℝ) : tangentShear τ ⟨0,t*w.im⟩ = t • w := by
    apply Complex.ext <;> simp [τ,Complex.real_smul]
    field_simp
    ring
  have lim : Tendsto (fun t : ℝ => t*w.im) (𝓝 0) (𝓝 0) := by
    have ct : Continuous (fun t : ℝ => t*w.im) := continuous_id.mul continuous_const
    simpa using ct.continuousAt.tendsto (x := (0:ℝ))
  refine ⟨τ,?_,?_⟩ <;> intro he <;> apply hw <;>
    filter_upwards [lim.eventually he] with t ht <;> rw [line] at ht <;> change u (t • w)*v (t • w)*_ = 0 <;> rw [ht] <;> ring

end MixedLoewner.Characteristic

namespace MixedLoewner.PuiseuxSheets
open Characteristic

/-- For two nonzero germs the fiber regularity conditions of the common
preparation can always be fulfilled by a tangent-preserving shear. -/
theorem exists_sheared_germPair {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) (cs : List ℝ)
    (hn : ¬u=ᶠ[𝓝 0] 0) (hH : ¬ directions (cs.map transDirection) u =ᶠ[𝓝 0] 0) :
    ∃ τ : ℝ, ∃ A : GermPair, A.cs=cs.map (· + τ) ∧
      realInput A.input =ᶠ[𝓝 0] u ∘ tangentShear τ ∧
      realInput A.output =ᶠ[𝓝 0] directions (cs.map transDirection) u ∘ tangentShear τ := by
  obtain ⟨τ,hr,hrH⟩ := exists_common_transverse hu (directions_analyticAt hu _) hn hH
  have ht := directions_tangentShear τ cs hu
  have an : AnalyticAt ℝ (u ∘ tangentShear τ) 0 := hu.comp_of_eq ((tangentShear τ).analyticAt _) (map_zero _)
  have vert : Tendsto (fun y : ℝ => (⟨0,y⟩:ℂ)) (𝓝 0) (𝓝 0) := by
    have eq : (fun y : ℝ => (⟨0,y⟩ : ℂ)) = (fun y : ℝ => (y:ℂ)*I) := by
      funext y
      apply Complex.ext <;> simp
    rw [eq]
    simpa using (continuous_ofReal.mul continuous_const).continuousAt.tendsto (x := (0:ℝ))
  obtain ⟨A,hcs,hi,ho⟩ := exists_germPair an (cs.map (· + τ)) hr
    (by
      intro flat
      apply hrH
      filter_upwards [vert.eventually ht.symm,flat] with y h1 h2
      exact h1.trans h2)
  exact ⟨τ,A,hcs,hi,ho.trans ht⟩

end MixedLoewner.PuiseuxSheets
