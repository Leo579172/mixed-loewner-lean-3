import MixedLoewner.LowRankRestriction
import MixedLoewner.WaveGerms
import MixedLoewner.CompanionSum

/-! # Normalization gain for the inherited characteristic correction

The rank-r restriction problem is unique at its actual normalization d+r.
A correction with zero input rows can therefore be reconstructed at the
higher normalization supplied by its measured output rows. This is the
normalization step in the K-part of the paper's residual transport lemma.
-/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

/-- Physical mixed rows determine the ordinary waves at the retained rank's
normalization. The higher universal threshold 2d-1 is unnecessary. -/
theorem cutoff_waves_unique_at_rank {d r e k : ℕ} (hr : r < d) (he : 0 < e)
    (hk : e*(d+r) ≤ k) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V ψ W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (rows : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      physicalRow v w r j (kernel v ψ) (centerPoint e B t)) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i := by
  obtain ⟨A,ha,pullA,rowA⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB V φ hV shφ
  obtain ⟨C,hc,pullC,rowC⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB W ψ hW shψ
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((d+r:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH i := (centerMultiplier_analytic hB e (v i)).1
  have h₀ i := (centerMultiplier_analytic hB e (v i)).2
  have geom (j : Fin d) : mixedRow v w r e E H A j =ᶠ[𝓝 0] mixedRow v w r e E H C j := by
    apply analytic_germ_of_right (mixedRow_analytic _ _ _ _ _ _ _ hH (fun i => (ha i).1) j)
      (mixedRow_analytic _ _ _ _ _ _ _ hH (fun i => (hc i).1) j)
    filter_upwards [rowA,rowC,rows j,self_mem_nhdsWithin] with t a c row pos
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt pos)) (((a.1 j).symm.trans row).trans (c.1 j))
  have lim (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have same := analytic_trace_unique hr.le he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (lim j)).trans hE) H A C hH h₀
    (fun i => (ha i).1) (fun i => (hc i).1) geom
  intro i
  apply characteristicAbscissa_cancel he hB (v i)
  filter_upwards [pullA i,pullC i,nhdsWithin_le_nhds (same i)] with t a c eq'
  simp only [Function.comp_apply,a,c,eq']

/-- Zero input rows and output rows with the displayed angular losses allow
the actual correction to be raised to any compatible normalization κ.
The conclusion identifies ordinary positive germs, not merely leading jets. -/
theorem zero_input_normalization_gain {d r e k κ δ ω : ℕ}
    (hr : r < d) (he : 0 < e) (hk : e*(d+r) ≤ k) (hkκ : k ≤ κ)
    (balance : κ+(r-1)*δ = ω+e*d)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (C : ℕ → ℝ → ℝ) (hC : ∀ j < r, AnalyticAt ℝ (C j) 0)
    (input : ∀ j < d-r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v φ) (centerPoint e B t) = 0)
    (output : ∀ j < r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^((e+δ)*j) * verticalDerivs j (characteristicY v w (kernel v φ))
        (centerPoint e B t) = t^ω * C j t) :
    ∃ ψ W : Fin d → ℝ → ℝ,
      (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^κ * W i (x^(e:ℝ)⁻¹)) ∧
      (∀ i, φ i =ᶠ[𝓝[>] 0] ψ i) := by
  let F := fun (j : Fin d) (t : ℝ) =>
    if j.val < d-r then 0 else t^((r-1-(j.val-(d-r)))*δ)*C (j.val-(d-r)) t
  have hF (j : Fin d) : AnalyticAt ℝ (F j) 0 := by
    dsimp [F]
    split_ifs with lo
    · exact analyticAt_const
    · exact (analyticAt_id.pow _).mul (hC _ (by have := j.isLt; omega))
  obtain ⟨ψ,W,hW,rows⟩ := physical_mixed_kernel_at_rank hr he v w hv hw κ
    (hk.trans hkκ) hB F hF
  let Wlow := fun i (t : ℝ) => t^(κ-k)*W i t
  have hlow (i) : AnalyticAt ℝ (Wlow i) 0 := (analyticAt_id.pow _).mul (hW i).1
  have shlow (i) (x : ℝ) : ψ i x = (x^(e:ℝ)⁻¹)^k * Wlow i (x^(e:ℝ)⁻¹) := by
    rw [(hW i).2]
    simp only [Wlow,← mul_assoc,← pow_add,Nat.add_sub_of_le hkκ]
  refine ⟨ψ,W,fun i => (hW i).1,fun i => (hW i).2,?_⟩
  apply cutoff_waves_unique_at_rank hr he hk v w hv hw hB φ V ψ Wlow hV hlow shape shlow
  intro j
  by_cases lo : j.val < d-r
  · filter_upwards [rows,input j.val lo] with t ht hz
    simpa only [physicalRow,if_pos lo,F,zero_mul,mul_zero,hz] using (ht.2 j).symm
  · have ja : j.val-(d-r) < r := by have := j.isLt; omega
    have ha : j.val-(d-r) ≤ r-1 := by omega
    have ho : mixedOrder d r j = d+(j.val-(d-r)) := by simp [mixedOrder,lo]
    have leord : e*(d+(j.val-(d-r))) ≤ κ :=
      (Nat.mul_le_mul_left e (Nat.add_le_add_left ja.le d)).trans (hk.trans hkκ)
    have expEq : (e+δ)*(j.val-(d-r)) + (κ-e*(d+(j.val-(d-r)))) +
        (r-1-(j.val-(d-r)))*δ = ω := by
      have hs := Nat.sub_add_cancel leord
      have ht := Nat.sub_add_cancel ha
      have hm := congrArg (fun n : ℕ => n*δ) ht
      simp only [Nat.add_mul] at hm
      simp only [Nat.mul_add] at hs
      simp only [Nat.add_mul,Nat.mul_add]
      nlinarith
    filter_upwards [rows,output _ ja,self_mem_nhdsWithin] with t ht hc hp
    apply mul_left_cancel₀ (pow_ne_zero ((e+δ)*(j.val-(d-r))) (ne_of_gt hp))
    rw [ht.2 j,ho]
    simp only [physicalRow,if_neg lo] at hc ⊢
    rw [hc]
    simp only [F,if_neg lo]
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,expEq]

/-- The inherited correction acquires the maximal normalization provided by
its old angular weight, or retains its already stronger normalization.
The resulting balanced output weight is sufficient for rank-r Taylor
cancellation on every narrower chart. -/
theorem zero_input_improved_normalization {d r e k δ ω : ℕ}
    (hr : r < d) (he : 0 < e) (hk : e*(d+r) ≤ k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (C : ℕ → ℝ → ℝ) (hC : ∀ j < r, AnalyticAt ℝ (C j) 0)
    (input : ∀ j < d-r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v φ) (centerPoint e B t) = 0)
    (output : ∀ j < r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^((e+δ)*j) * verticalDerivs j (characteristicY v w (kernel v φ))
        (centerPoint e B t) = t^ω * C j t) :
    let κ := max k (ω+e*d-(r-1)*δ)
    ∃ ψ W : Fin d → ℝ → ℝ,
      e*(d+r) ≤ κ ∧ ω ≤ κ-e*d+δ*r ∧
      (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^κ * W i (x^(e:ℝ)⁻¹)) ∧
      (∀ i, φ i =ᶠ[𝓝[>] 0] ψ i) := by
  dsimp only
  let κ := max k (ω+e*d-(r-1)*δ)
  have hkκ : k ≤ κ := le_max_left _ _
  have hnorm : e*(d+r) ≤ κ := hk.trans hkκ
  have hed : e*d ≤ κ := (Nat.mul_le_mul_left e (Nat.le_add_right d r)).trans hnorm
  have hsum : ω+e*d ≤ κ+(r-1)*δ := by
    have h : ω+e*d-(r-1)*δ ≤ κ := le_max_right _ _
    omega
  have hsmall : (r-1)*δ ≤ δ*r := by
    rw [Nat.mul_comm δ r]
    exact Nat.mul_le_mul_right δ (Nat.sub_le _ _)
  have weight : ω ≤ κ-e*d+δ*r := by omega
  by_cases lower : ω+e*d-(r-1)*δ ≤ k
  · have eqκ : κ=k := max_eq_left lower
    exact ⟨φ,V,hnorm,weight,hV,by simpa only [max_eq_left lower] using shape,fun _ => Filter.EventuallyEq.rfl⟩
  · have eqκ : κ=ω+e*d-(r-1)*δ := max_eq_right (by omega)
    have balance : κ+(r-1)*δ=ω+e*d := by rw [eqκ]; omega
    obtain ⟨ψ,W,hW,shW,same⟩ := zero_input_normalization_gain hr he hk hkκ balance
      v w hv hw hB φ V hV shape C hC input output
    exact ⟨ψ,W,hnorm,weight,hW,shW,same⟩

end MixedLoewner.RamifiedTrace
