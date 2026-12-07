import MixedLoewner.LowRankFittedComparison
import MixedLoewner.LowRankRestriction
import MixedLoewner.LowRankSpectrum

/-! # Physical two-column comparison for retained ranks

The M5 coefficient is identified with the actual difference of two
consecutive cutoffs in the finite retained family. The last cutoff is
not set to zero and remains available for residual transport.
-/
open Filter MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem center_comparison_readings_lowRank {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (k m n : ℕ) (hk : e*(d+r) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ ψ V W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (φV : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (ψW : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (input out : ℕ → ℝ → ℝ)
    (inp : ∀ j : Fin d, j.val ≤ L → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v ψ) (centerPoint e B t) -
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j) * (t^m * (t^((L-j.val)*(P-e))*input j.val t)))
    (lower : ∀ j : Fin d, L < j.val → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j)*(t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (direct : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t = t^(k-e*(d+r))*(t^n*out r t)) :
    let E := (k:ℝ)/e
    let H := fun i => centerMultiplier e (v i) B
    ∃ U Y : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0) ∧ (∀ i, AnalyticAt ℝ (Y i) 0) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ i (characteristicAbscissa e (v i) B t) = t^k*Y i t) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), (∀ j, physicalRow v w r j (kernel v ψ) (centerPoint e B t) =
        t^(k-e*mixedOrder d r j)*mixedRow v w r e E H Y j t) ∧
        nextPhysical v w ψ r e B t = t^(k-e*(d+r))*nextOutput v w r e E H Y t) ∧
      (∀ j : Fin d, j.val ≤ L →
        (fun t => mixedRow v w r e E H Y j t - mixedRow v w r e E H U j t) =ᶠ[𝓝[>] 0]
          fun t => t^m*(t^((L-j.val)*(P-e))*input j.val t)) ∧
      (∀ j : Fin d, L < j.val → mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
          fun t => t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)) ∧
      (nextOutput v w r e E H U =ᶠ[𝓝[>] 0] fun t => t^n*out r t) := by
  have hr : r < d := by omega
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  obtain ⟨U,hu,_,readOld⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB V φ hV φV
  obtain ⟨Y,hy,pull,readNew⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB W ψ hW ψW
  have im (j : Fin d) (hj : j.val ≤ L) :
      (fun t => mixedRow v w r e E H Y j t - mixedRow v w r e E H U j t) =ᶠ[𝓝[>] 0]
      fun t => t^m*(t^((L-j.val)*(P-e))*input j.val t) := by
    filter_upwards [inp j hj,readOld,readNew,self_mem_nhdsWithin] with t h ho hn ht
    apply mul_left_cancel₀ (pow_ne_zero (k-e*mixedOrder d r j) (ne_of_gt ht))
    rwa [mul_sub,← hn.1 j,← ho.1 j]
  have om (j : Fin d) (hj : L < j.val) :
      mixedRow v w r e E H U j =ᶠ[𝓝[>] 0] fun t => t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t) := by
    filter_upwards [lower j hj,readOld,self_mem_nhdsWithin] with t h ho ht
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt ht)) ((ho.1 j).symm.trans h)
  have dm : nextOutput v w r e E H U =ᶠ[𝓝[>] 0] fun t => t^n*out r t := by
    filter_upwards [direct,readOld,self_mem_nhdsWithin] with t h ho ht
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt ht)) (ho.2.symm.trans h)
  exact ⟨U,Y,fun i => (hu i).1,fun i => (hy i).1,pull,readNew,im,om,dm⟩


theorem physical_cutoff_m5_mode_lowRank {d L r e P R : ℕ} (shape : L+r+1=d)
    (hR : R<d) (hrR : r<R)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k m n : ℕ) (hk : e*(d+R) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ ψ V W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (φV : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (ψW : ∀ i x, ψ i x = (x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (input out : ℕ → ℝ → ℝ) (hin : ∀ l ≤ L, AnalyticAt ℝ (input l) 0) (hout : ∀ a ≤ r, AnalyticAt ℝ (out a) 0)
    (inp : ∀ j : Fin d, j.val ≤ L → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v ψ) (centerPoint e B t) -
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j) * (t^m * (t^((L-j.val)*(P-e))*input j.val t)))
    (lower : ∀ j : Fin d, L < j.val → ∀ᶠ t in 𝓝[>] (0:ℝ),
      physicalRow v w r j (kernel v φ) (centerPoint e B t) =
      t^(k-e*mixedOrder d r j)*(t^n*(t^((r-(j.val-(L+1)))*(P-e))*out (j.val-(L+1)) t)))
    (direct : ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ r e B t = t^(k-e*(d+r))*(t^n*out r t)) :
    ∃ C : ℝ, (0<C ∧ ∀ heig : ((d+r:ℕ):ℝ) ≤ (k:ℝ)/e+(m:ℝ)/e,
        C = inputMultiplier_lowRank shape v w hv hw ((k:ℝ)/e+(m:ℝ)/e) heig) ∧
      CarriesRetainedRank v w ψ ⟨r,hrR⟩ e k (min m n) B
        ((if m ≤ n then C*input L 0 else 0)+(if n ≤ m then out r 0 else 0)) := by
  have hkr : e*(d+r) ≤ k := (Nat.mul_le_mul_left e (by omega : d+r ≤ d+R)).trans hk
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((d+r:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]
    exact_mod_cast hkr
  have hER : ((d+R:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0 = 1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨U,Y,hu,hy,pull,_,im,om,dm⟩ := center_comparison_readings_lowRank shape he v w hv k m n hkr hB
    φ ψ V W hV hW φV ψW input out inp lower direct
  obtain ⟨K,hK,inputs,outputs,_⟩ := truncated_cutoff_family hR he v w hv hw E hER H Y hH h₀ hy
  let iRank : Fin R := ⟨r,hrR⟩
  let dRank : Fin d := ⟨r,by omega⟩
  let D := fun i t => K iRank.castSucc i t-K iRank.succ i t
  obtain ⟨T,hT,measure,c0⟩ := cutoff_m5_response_lowRank shape he hP v w hv hw m n E hE H U Y (K iRank.castSucc)
    hH h₀ hu hy (hK _) (inputs iRank.castSucc) (outputs iRank.castSucc) input out hin hout im om dm
  have heig := hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  let C := inputMultiplier_lowRank shape v w hv hw (E+(m:ℝ)/e) heig
  have row (j : Fin d) : mixedRow v w (iRank.val+1) e E H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val=d-1 then t^(min m n)*T t else 0 := by
    have hd := cutoff_difference_rows (r:=dRank) v w E H Y (K iRank.castSucc) (K iRank.succ) hH
      (hK _) (hK _) (inputs iRank.castSucc) (inputs iRank.succ) (outputs iRank.castSucc) (outputs iRank.succ) j
    filter_upwards [nhdsWithin_le_nhds hd,nhdsWithin_le_nhds measure] with t h₁ h₂
    exact h₁.trans (by simp only [iRank,dRank,h₂])
  obtain ⟨χ,_,pw,charts⟩ := measured_physical_mode_lowRank dRank he hkr v w hv hw hB D
    (fun i => (hK _ i).sub (hK _ i)) T hT row
  refine ⟨C,⟨inputMultiplier_lowRank_pos ..,fun _ => rfl⟩,Y,K,χ,hy,hK,pull,inputs,outputs,pw,?_⟩
  simpa only [c0] using charts
end
end MixedLoewner.RamifiedTrace
