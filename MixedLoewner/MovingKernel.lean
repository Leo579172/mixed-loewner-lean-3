import MixedLoewner.OrdinaryWave
import MixedLoewner.MovingCenterTrace
import MixedLoewner.CharacteristicWaves

/-! # The characteristic kernel solving the full mixed Cauchy trace problem -/
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

def mixedOrder (d r j : ℕ) := if j < d-r then j else d+(j-(d-r))

def physicalRow {d : ℕ} (v w : Fin d → ℝ) (r : ℕ) (j : Fin d)
    (K : ℂ → ℝ) : ℂ → ℝ :=
  if j.val < d-r then verticalDerivs j.val K
  else verticalDerivs (j.val-(d-r)) (characteristicY v w K)

def centerPoint (e : ℕ) (B : ℝ → ℝ) (t : ℝ) : ℂ := ⟨t^e, t^(e+1)*B t⟩

private theorem coord_center (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) :
    coord c (centerPoint e B t) = characteristicAbscissa e c B t := by
  simp only [coord_apply, centerPoint, characteristicAbscissa]
  ring

theorem characteristicAbscissa_tendsto {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (e : ℕ) (he : 0 < e) (c : ℝ) :
    Tendsto (characteristicAbscissa e c B) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : ContinuousAt (characteristicAbscissa e c B) 0 := by
    unfold characteristicAbscissa
    fun_prop (disch := exact hB.continuousAt)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [characteristicAbscissa,zero_pow he.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hc' : ContinuousAt (fun t : ℝ => 1+c*t*B t) 0 := by fun_prop (disch := exact hB.continuousAt)
    have hevent := hc'.eventually (lt_mem_nhds (show 0 < 1+c*0*B 0 by simp))
    filter_upwards [nhdsWithin_le_nhds hevent, self_mem_nhdsWithin] with t ht ht'
    change 0 < t^e + c*t^(e+1)*B t
    rw [show t^e + c*t^(e+1)*B t = t^e*(1+c*t*B t) by rw [pow_succ]; ring]
    exact mul_pos (pow_pos ht' _) ht

/-- Every prescribed M1 row, after removal of the power forced by its
differential order, is an arbitrary real analytic germ. The kernel consists
of actual Puiseux characteristic waves normalized at weight `k/e`. -/
theorem physical_mixed_kernel {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k : ℕ) (hk : e*(2*d-1) ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (F : Fin d → ℝ → ℝ)
    (hF : ∀ i, AnalyticAt ℝ (F i) 0) :
    ∃ (φ V : Fin d → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x : ℝ, φ i x = (x^(e : ℝ)⁻¹)^k * V i (x^(e : ℝ)⁻¹)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v φ) z = 0) ∧
        ∀ j, physicalRow v w r j (kernel v φ) (centerPoint e B t) =
          t^(k-e*mixedOrder d r j) * F j t := by
  let order := fun j : Fin d => mixedOrder d r j
  have ho (j : Fin d) : order j ≤ 2*d-1 := by
    have hj := j.isLt
    unfold order mixedOrder
    split <;> omega
  obtain ⟨U,hU,rows⟩ := moving_trace_exact hr.le he v w hv hw order (2*d-1) k ho hk hB F hF
  choose V φ hV _ φdef φA φeq using fun i => exists_ordinary_wave hB (hU i) e he.ne' (v i) k
  have analytic (i : Fin d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), AnalyticAt ℝ (φ i) (characteristicAbscissa e (v i) B t) :=
    (characteristicAbscissa_tendsto hB e he _).eventually (φA i)
  have derivs (j i : Fin d) := abscissaDerivative_profile
    (q := characteristicAbscissa e (v i) B) (φ := φ i) (f := fun z => z^k*U i z) ((φeq i).mono fun _ h => h.symm)
    (abscissa_regular hB e he _) (analytic i) (order j)
  refine ⟨φ,V,fun i => ⟨hV i,φdef i⟩,?_⟩
  filter_upwards [eventually_all.mpr analytic, eventually_all.mpr rows,
    eventually_all.mpr fun j => eventually_all.mpr (derivs j)] with t ht hrows hderivs
  have han (i : Fin d) : AnalyticAt ℝ (φ i) (coord (v i) (centerPoint e B t)) :=
    (coord_center e _ B t).symm ▸ ht i
  constructor
  · have near := eventually_all.mpr fun i => (coord (v i)).continuous.continuousAt.tendsto.eventually
      (han i).eventually_analyticAt
    exact near.mono fun z hz => characteristicH_kernel v φ z hz
  intro j
  apply Eq.trans _ (hrows j)
  unfold physicalRow
  split
  · rename_i hj
    rw [vertical_kernel v φ _ _ han]
    apply Finset.sum_congr rfl
    intro i _
    rw [hderivs j i, characteristicMatrix, if_pos hj, Function.comp_apply, coord_center]
    simp [order,mixedOrder,hj]
  · rename_i hj
    rw [vertical_characteristicY_kernel v w hv φ _ _ han]
    apply Finset.sum_congr rfl
    intro i _
    rw [hderivs j i, characteristicMatrix, if_neg hj, Function.comp_apply, coord_center]
    simp [order,mixedOrder,hj]

end
end MixedLoewner.RamifiedTrace
