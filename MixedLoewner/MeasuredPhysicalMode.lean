import MixedLoewner.CutoffOrder

/-! # Realizing the measured row of a cutoff difference as an actual angular monomial -/
open Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Every normalized amplitude along the center determines ordinary
characteristic waves and their true complementary derivatives at all
orders for which the base degree covers the differential loss. -/
theorem physical_modes_of_amplitudes {d e k : ℕ} (he : 0 < e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (U : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ V φ : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (V i) 0) ∧
      (∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*U i t) ∧
      ∀ a, e*(d+a) ≤ k → nextPhysical v w φ a e B =ᶠ[𝓝[>] 0] fun t =>
        t^(k-e*(d+a))*nextOutput v w a e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U t := by
  choose V φ hV _ shape analytic pull using fun i => exists_ordinary_wave hB (hU i) e he.ne' (v i) k
  refine ⟨V,φ,hV,shape,pull,fun a ha => ?_⟩
  have han (i : Fin d) := (characteristicAbscissa_tendsto hB e he (v i)).eventually (analytic i)
  have derivatives (i : Fin d) :
      (iteratedDeriv (d+a) (φ i) ∘ characteristicAbscissa e (v i) B) =ᶠ[𝓝[>] 0]
      fun t => t^(k-e*(d+a))*normalizedIterate e ((k:ℝ)/e) (centerMultiplier e (v i) B) (U i) (d+a) t :=
    (abscissaDerivative_profile (q:=characteristicAbscissa e (v i) B)
      (φ:=φ i) (f:=fun t => t^k*U i t) ((pull i).mono fun _ h => h.symm)
      (abscissa_regular hB e he _) (han i) (d+a)).symm.trans (along_center_normalization hB (hU i) e he k _ _ ha)
  filter_upwards [eventually_all.mpr han,eventually_all.mpr derivatives] with t ht hd
  have eq' (i : Fin d) : coord (v i) (centerPoint e B t) = characteristicAbscissa e (v i) B t := by
    simp [centerPoint,characteristicAbscissa,mul_assoc]
  rw [nextPhysical,vertical_characteristicY_kernel _ _ hv _ _ _ (fun i => eq' i ▸ ht i),nextOutput,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := hd i
  simp only [Function.comp_apply] at h
  rw [eq',h]
  ring

/-- From the mixed rows measured on a cutoff difference, construct its
actual characteristic waves, with the prescribed center amplitudes. Their
companion on each finer chart has the rank-r monomial, its exact coefficient
and its exact radial power (when the measured central coefficient is nonzero). -/
theorem measured_physical_mode {d e k m : ℕ} (r : Fin d) (he : 0 < e)
    (hk : e*(2*d-1) ≤ k) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (D : Fin d → ℝ → ℝ) (hD : ∀ i, AnalyticAt ℝ (D i) 0)
    (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (row : ∀ j : Fin d, mixedRow v w (r.val+1) e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) D j
      =ᶠ[𝓝[>] 0] fun t => if j.val = d-1 then t^m*C t else 0) :
    ∃ φ : Fin d → ℝ → ℝ, (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (φ i) x) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*D i t) ∧
      ∀ δ : ℕ, 0 < δ → ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
        G (0,a) = a^r.val*(C 0 / (r.val.factorial:ℝ)) ∧
        Carries (centerHeight B e) e (e+δ) (k+m-e*d+δ*r.val) a (characteristicY v w (kernel v φ)) G := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((2*d-1:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  obtain ⟨U,hU,fac,_,lower,top⟩ := pure_mode_of_measured_row r he v w hv hw E hE H D
    (fun i => (centerMultiplier_analytic hB _ _).1) (fun i => (centerMultiplier_analytic hB _ _).2) hD C hC row
  obtain ⟨V,φ,hV,shape,pull,output⟩ := physical_modes_of_amplitudes (k:=k+m) he v w hv hB U hU
  have eqE : (((k+m:ℕ):ℝ)/e) = E+(m:ℝ)/e := by simp [E,add_div]
  have hr := r.isLt
  have valid (a : ℕ) (ha : a ≤ r.val) : e*(d+a) ≤ k+m :=
    (Nat.mul_le_mul_left e (by omega : d+a ≤ 2*d-1)).trans (by omega)
  refine ⟨φ,fun i => ordinary_profile_analytic (hV i) e he (k+m) (shape i),fun i => ?_,fun δ hδ => physical_mode_monomial he hδ (valid _ le_rfl) v w hv hB V φ hV shape C hC ?_ ?_⟩
  · filter_upwards [pull i,nhdsWithin_le_nhds (fac i)] with t ht hd
    rw [ht,hd,pow_add,mul_assoc]
  · intro a ha
    have ho := output a (valid _ ha.le)
    rw [eqE] at ho
    filter_upwards [ho,nhdsWithin_le_nhds (lower _ ha)] with t hs hz
    change nextPhysical v w φ a e B t = 0
    simpa only [H,hz,mul_zero] using hs
  · have ho := output r.val (valid _ le_rfl)
    rw [eqE] at ho
    filter_upwards [ho,nhdsWithin_le_nhds top] with t hs hz
    simpa only [H,hz] using hs

end
end MixedLoewner.RamifiedTrace
