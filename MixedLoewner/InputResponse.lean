import MixedLoewner.MeasuredPhysicalMode
import MixedLoewner.InputModeChart

/-! # The input weight and coefficient of the very same physical pure mode -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Ordinary waves with prescribed center amplitudes have exactly the
normalized input derivatives read off from those amplitudes. -/
theorem physical_input_of_pull {d e k : ℕ} (he : 0<e) (v : Fin d → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (U V φ : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (pull : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t)=t^k*U i t)
    (l : ℕ) (hk : e*l≤k) : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs l (kernel v φ) (centerPoint e B t) =
      t^(k-e*l)*inputTrace v l e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U t := by
  have han (i : Fin d) := (characteristicAbscissa_tendsto hB e he (v i)).eventually
    (ordinary_profile_analytic (hV i) e he k (shape i))
  have derivatives (i : Fin d) :
      (iteratedDeriv l (φ i) ∘ characteristicAbscissa e (v i) B) =ᶠ[𝓝[>] 0]
      fun t => t^(k-e*l)*normalizedIterate e ((k:ℝ)/e) (centerMultiplier e (v i) B) (U i) l t :=
    (abscissaDerivative_profile (q:=characteristicAbscissa e (v i) B)
      (φ:=φ i) (f:=fun t => t^k*U i t) ((pull i).mono fun _ h => h.symm)
      (abscissa_regular hB e he _) (han i) l).symm.trans (along_center_normalization hB (hU i) e he k _ _ hk)
  filter_upwards [eventually_all.mpr han,eventually_all.mpr derivatives] with t ht hd
  have eq' (i : Fin d) : coord (v i) (centerPoint e B t) = characteristicAbscissa e (v i) B t := by
    simp [centerPoint,characteristicAbscissa,mul_assoc]
  rw [vertical_kernel _ _ _ _ (fun i => eq' i ▸ ht i),inputTrace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := hd i
  simp only [Function.comp_apply] at h
  rw [eq',h]
  ring

/-- For a pure mode the physical complementary coefficient is the
universal, strictly positive M2 factor times its input coefficient. The
claim concerns the same normalized wave amplitudes, not independent choices. -/
theorem pure_input_companion_ratio {d L r e : ℕ} (dim : L+r+1=d) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) (E : ℝ) (hE : ((2*d-1:ℕ):ℝ)≤E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0=1)
    (input : ∀ l<L, inputTrace v l e E H U =ᶠ[𝓝 0] fun _ => 0)
    (output : ∀ j<r, nextOutput v w j e E H U =ᶠ[𝓝 0] fun _ => 0) :
    nextOutput v w r e E H U 0 = inputMultiplier dim v w hv hw E hE * inputTrace v L e E H U 0 := by
  let F := fun j => mixedRow v w r e E H U j
  let spec := PureMode.pureIndicialMode dim v w hv hw E 0 hE
  obtain ⟨hm,hd,orth,_⟩ := spec.choose_spec
  apply nextOutput_of_top_data_exact dim v w hv hw spec.choose hm hd orth e E _ hE H U F h₀ (fun _ => .rfl)
  intro j
  by_cases hj : j.val<d-r
  · change mixedRow v w r e E H U j 0 = _
    rw [row_input _ _ _ _ _ j hj]
    by_cases top : j.val=L
    · simp [top]
    · rw [if_neg top,(input _ (by omega)).eq_of_nhds]
  · have hl := j.isLt
    change mixedRow v w r e E H U j 0 = _
    rw [row_output _ _ _ _ _ j (le_of_not_gt hj),if_neg (by omega : j.val≠L),
      (output _ (by omega)).eq_of_nhds]
end
end MixedLoewner.RamifiedTrace
