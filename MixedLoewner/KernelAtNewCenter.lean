import MixedLoewner.TraceSuperposition
import MixedLoewner.WaveChart

/-! # Reading an existing normalized kernel on any new ramified center -/
open Filter Set MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem ordinary_profile_analytic {V φ : ℝ → ℝ} (hV : AnalyticAt ℝ V 0)
    (e : ℕ) (he : 0 < e) (k : ℕ) (shape : ∀ x : ℝ, φ x = (x^(e : ℝ)⁻¹)^k * V (x^(e : ℝ)⁻¹)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), AnalyticAt ℝ φ x := by
  let R := fun x : ℝ => x^(e:ℝ)⁻¹
  have hd : 0 < (e:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr he)
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [R,Real.zero_rpow hd.ne'] using ((Real.continuous_rpow_const hd.le).continuousAt (x:=0)).tendsto
  filter_upwards [nhdsWithin_le_nhds (hR.eventually hV.eventually_analyticAt),self_mem_nhdsWithin] with x hx hx'
  have hpos : 0 < x := hx'
  have ha : AnalyticAt ℝ R x :=
    (analyticAt_rexp.comp ((analyticAt_log hpos).mul analyticAt_const)).congr
      ((lt_mem_nhds hpos).mono (fun y hy => (Real.rpow_def_of_pos hy _).symm))
  rw [funext shape]
  exact (ha.pow k).mul (hx.comp ha)

/-- Every pre-existing normalized Puiseux wave gives an analytic amplitude at
the new center, with the same degree parameter and leading coefficient. -/
theorem wave_at_new_center {B V φ : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hV : AnalyticAt ℝ V 0)
    (e : ℕ) (he : 0 < e) (k : ℕ) (c : ℝ)
    (shape : ∀ x : ℝ, φ x = (x^(e:ℝ)⁻¹)^k * V (x^(e:ℝ)⁻¹)) :
    ∃ U : ℝ → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = V 0 ∧
      ∀ s, e*s ≤ k → (iteratedDeriv s φ ∘ characteristicAbscissa e c B) =ᶠ[𝓝[>] 0]
      (fun t => t^(k-e*s)*normalizedIterate e ((k:ℝ)/e) (centerMultiplier e c B) U s t) := by
  let G := waveChartProfile B V c e (e+1) k
  obtain ⟨hG, hG0, hGe⟩ := waveChartProfile_analytic hB hV c 0 he (Nat.lt_succ_self e) k
  let line := fun t : ℝ => (t,(0:ℝ))
  have hl : AnalyticAt ℝ line 0 := analyticAt_id.prod analyticAt_const
  let U := G ∘ line
  have hu : AnalyticAt ℝ U 0 := hG.comp_of_eq hl rfl
  have heq : (fun t => t^k*U t) =ᶠ[𝓝[>] 0] (φ ∘ characteristicAbscissa e c B) := by
    filter_upwards [nhdsWithin_le_nhds (hl.continuousAt.tendsto.eventually hGe),self_mem_nhdsWithin] with t ht hpos
    rw [Function.comp_apply,shape]
    simpa only [line,U,G,Function.comp_apply,mul_zero,add_zero,characteristicAbscissa,mul_assoc]
      using (ht hpos).symm
  have hφ := (characteristicAbscissa_tendsto hB e he c).eventually (ordinary_profile_analytic hV e he k shape)
  refine ⟨U,hu,hG0,fun s hs => ?_⟩
  exact (abscissaDerivative_profile heq (abscissa_regular hB e he c) hφ s).symm.trans
    (along_center_normalization hB hu e he k c s hs)

/-- The selected input and output rows of an already-fitted physical kernel at
a different center are the corresponding rows of the analytic trace system
there. The omitted next output is matched at the same time. -/
theorem kernel_at_new_center_with_pull {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (k : ℕ) (hk : e*(2*d-1) ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0 ∧ U i 0 = V i 0) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*U i t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
       (∀ j, physicalRow v w r j (kernel v φ) (centerPoint e B t) =
         t^(k-e*mixedOrder d r j)*mixedRow v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U j t) ∧
       verticalDerivs r (characteristicY v w (kernel v φ)) (centerPoint e B t) =
         t^(k-e*(d+r))*nextOutput v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U t := by
  choose U hU hc derivs using fun i => wave_at_new_center hB (hV i) e he k (v i) (shape i)
  have hanalytic (i : Fin d) : ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℝ (φ i) (coord (v i) (centerPoint e B t)) := by
    have h := (characteristicAbscissa_tendsto hB e he (v i)).eventually (ordinary_profile_analytic (hV i) e he k (shape i))
    simpa only [coord_apply,centerPoint,characteristicAbscissa,mul_assoc] using h
  have ho (j : Fin d) : mixedOrder d r j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have rows := eventually_all.mpr fun (j : Fin d) => eventually_all.mpr fun (i : Fin d) =>
    derivs i (mixedOrder d r j) ((Nat.mul_le_mul_left e (ho j)).trans hk)
  have next := eventually_all.mpr fun (i : Fin d) =>
    derivs i (d+r) ((Nat.mul_le_mul_left e (by omega : d+r ≤ 2*d-1)).trans hk)
  have pull (i : Fin d) : ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*U i t := by
    simpa only [iteratedDeriv_zero,Function.comp_apply,Nat.mul_zero,Nat.sub_zero,normalizedIterate]
      using derivs i 0 (by simp)
  refine ⟨U,fun i => ⟨hU i,hc i⟩,pull,?_⟩
  filter_upwards [rows,next,eventually_all.mpr hanalytic] with t hr' hn ha
  have hcoord (i : Fin d) : coord (v i) (centerPoint e B t) = characteristicAbscissa e (v i) B t := by
    simp [centerPoint,characteristicAbscissa,mul_assoc]
  constructor
  · intro j
    unfold physicalRow mixedRow
    rw [Finset.mul_sum]
    split <;> rename_i hj
    · rw [vertical_kernel _ _ _ _ ha]
      apply Finset.sum_congr rfl
      intro i _
      have heq := hr' j i
      simp only [Function.comp_apply,mixedOrder,if_pos hj] at heq
      simp only [characteristicMatrix,mixedOrder,if_pos hj,hcoord,heq]
      ring
    · rw [vertical_characteristicY_kernel _ _ hv _ _ _ ha]
      apply Finset.sum_congr rfl
      intro i _
      have heq := hr' j i
      simp only [Function.comp_apply,mixedOrder,if_neg hj] at heq
      simp only [characteristicMatrix,mixedOrder,if_neg hj,hcoord,heq]
      ring
  · rw [vertical_characteristicY_kernel _ _ hv _ _ _ ha, nextOutput, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have heq := hn i
    simp only [Function.comp_apply] at heq
    rw [hcoord,heq]
    ring

theorem kernel_at_new_center {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (k : ℕ) (hk : e*(2*d-1) ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0 ∧ U i 0 = V i 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
       (∀ j, physicalRow v w r j (kernel v φ) (centerPoint e B t) =
         t^(k-e*mixedOrder d r j)*mixedRow v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U j t) ∧
       verticalDerivs r (characteristicY v w (kernel v φ)) (centerPoint e B t) =
         t^(k-e*(d+r))*nextOutput v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U t := by
  obtain ⟨U,hU,_,rows⟩ := kernel_at_new_center_with_pull hr he v w hv k hk hB V φ hV shape
  exact ⟨U,hU,rows⟩

end
end MixedLoewner.RamifiedTrace
