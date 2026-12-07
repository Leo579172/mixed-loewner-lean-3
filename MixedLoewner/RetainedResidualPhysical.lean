import MixedLoewner.LowRankFace
import MixedLoewner.LowRankRestriction

/-! # The retained residual from actual mixed Cauchy data

The residual predicate is recovered from physical measurements by cancelling
the precise ordinary derivative losses. Conversely the mixed interpolation
solver constructs the normalized physical residual with those measurements.
-/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

/-- Physical mixed-jet matching determines the normalized retained residual. -/
theorem isRetainedResidual_of_physical_jets {d R e k : ℕ}
    (hR : R<d) (he : 0<e) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hk : e*(d+R)≤k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V ρ W : Fin d → ℝ → ℝ)
    (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shapeφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (shapeρ : ∀ i x, ρ i x=(x^(e:ℝ)⁻¹)^k*W i (x^(e:ℝ)⁻¹))
    (input : ∀ j<d-R, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ρ) (centerPoint e B t)=
      verticalDerivs j (kernel v φ) (centerPoint e B t))
    (output : ∀ j<R, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v ρ)) (centerPoint e B t)=0) :
    IsRetainedResidual v w φ R e k B ρ := by
  obtain ⟨A,hA,pA,rowsA⟩ := kernel_at_new_center_with_pull_at_rank hR he v w hv k hk hB V φ hV shapeφ
  obtain ⟨C,hC,pC,rowsC⟩ := kernel_at_new_center_with_pull_at_rank hR he v w hv k hk hB W ρ hW shapeρ
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB e (v i)).1
  refine ⟨A,C,fun i=>(hA i).1,fun i=>(hC i).1,pA,pC,?_,?_⟩
  · intro j hj
    let i : Fin d := ⟨j,by omega⟩
    have hi : i.val<d-R := hj
    have eqrow : mixedRow v w R e E H C i =ᶠ[𝓝 0] mixedRow v w R e E H A i := by
      apply analytic_germ_of_right
        (mixedRow_analytic v w R e E H C hH (fun i=>(hC i).1) i)
        (mixedRow_analytic v w R e E H A hH (fun i=>(hA i).1) i)
      filter_upwards [rowsA,rowsC,input j hj,self_mem_nhdsWithin] with t ha hc ht hp
      apply mul_left_cancel₀ (pow_ne_zero (k-e*mixedOrder d R i) (ne_of_gt hp))
      change t^(k-e*mixedOrder d R i)*mixedRow v w R e E H C i t =
        t^(k-e*mixedOrder d R i)*mixedRow v w R e E H A i t
      rw [←hc.1 i,←ha.1 i]
      simpa only [physicalRow,if_pos hi] using ht
    simpa only [row_input v w E H C i hi,row_input v w E H A i hi] using eqrow
  · intro j hj
    let i : Fin d := ⟨d-R+j,by omega⟩
    have hi : d-R ≤ i.val := by dsimp [i]; omega
    have val : i.val-(d-R)=j := by dsimp [i]; omega
    have eqrow : mixedRow v w R e E H C i =ᶠ[𝓝 0] fun _=>0 := by
      apply analytic_germ_of_right
        (mixedRow_analytic v w R e E H C hH (fun i=>(hC i).1) i) analyticAt_const
      filter_upwards [rowsC,output j hj,self_mem_nhdsWithin] with t hc ht hp
      have row := hc.1 i
      simp only [physicalRow,if_neg (not_lt.mpr hi),val] at row
      rw [ht] at row
      exact (mul_eq_zero.mp row.symm).resolve_left (pow_ne_zero _ (ne_of_gt hp))
    simpa only [row_output v w E H C i hi,val] using eqrow

/-- The normalized physical endpoint of the finite cutoff family. It is
constructed directly from the actual input rows of the supplied waves.
All input matches, vanishing output rows, and the intrinsic residual
predicate follow from the convergent mixed interpolation solver. -/
theorem exists_physical_retained_residual {d R e : ℕ}
    (hR : R<d) (he : 0<e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (k : ℕ) (hk : e*(d+R)≤k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) :
    ∃ ρ W : Fin d → ℝ → ℝ,
      (∀ i, AnalyticAt ℝ (W i) 0 ∧ ∀ x, ρ i x=(x^(e:ℝ)⁻¹)^k*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d-R, ∀ᶠ t in 𝓝[>] (0:ℝ),
        verticalDerivs j (kernel v ρ) (centerPoint e B t)=
        verticalDerivs j (kernel v φ) (centerPoint e B t)) ∧
      (∀ j<R, ∀ᶠ t in 𝓝[>] (0:ℝ),
        verticalDerivs j (characteristicY v w (kernel v ρ)) (centerPoint e B t)=0) ∧
      IsRetainedResidual v w φ R e k B ρ := by
  obtain ⟨A,hA,_,rowsA⟩ := kernel_at_new_center_with_pull_at_rank hR he v w hv k hk hB V φ hV shape
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  let data := fun (j : Fin d) (t : ℝ) => if j.val<d-R then mixedRow v w R e E H A j t else 0
  have hdata (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact mixedRow_analytic v w R e E H A (fun i=>(centerMultiplier_analytic hB e (v i)).1)
        (fun i=>(hA i).1) j
    · exact analyticAt_const
  obtain ⟨ρ,W,hW,rows⟩ := physical_mixed_kernel_at_rank hR he v w hv hw k hk hB data hdata
  have input (j : ℕ) (hj : j<d-R) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ρ) (centerPoint e B t)=
      verticalDerivs j (kernel v φ) (centerPoint e B t) := by
    let i : Fin d := ⟨j,by omega⟩
    have hi : i.val<d-R := hj
    filter_upwards [rows,rowsA] with t hr ha
    have raw := hr.2 i
    simp only [data,if_pos hi] at raw
    have eq := raw.trans (ha.1 i).symm
    simpa only [physicalRow,if_pos hi] using eq
  have output (j : ℕ) (hj : j<R) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v ρ)) (centerPoint e B t)=0 := by
    let i : Fin d := ⟨d-R+j,by omega⟩
    have hi : ¬i.val<d-R := by dsimp [i]; omega
    have val : i.val-(d-R)=j := by dsimp [i]; omega
    filter_upwards [rows] with t hr
    simpa only [physicalRow,if_neg hi,val,data,mul_zero] using hr.2 i
  exact ⟨ρ,W,hW,input,output,isRetainedResidual_of_physical_jets hR he v w hv hk hB φ V ρ W hV
    (fun i=>(hW i).1) shape (fun i=>(hW i).2) input output⟩

end MixedLoewner.RamifiedTrace
