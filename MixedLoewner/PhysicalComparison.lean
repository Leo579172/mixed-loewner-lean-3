import MixedLoewner.DescendantComparison

/-! # M5 at a physical descendant center, including tied leading columns -/
open Filter MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

def nextPhysical {d : ℕ} (v w : Fin d → ℝ) (φ : Fin d → ℝ → ℝ) (r e : ℕ)
    (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  verticalDerivs r (characteristicY v w (kernel v φ)) (centerPoint e B t)

private theorem realize_amplitude {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k : ℕ) (hk : e*(2*d-1) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (U : Fin d → ℝ → ℝ) (hu : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ φ : Fin d → ℝ → ℝ,
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v φ) z = 0) ∧
        (∀ j, physicalRow v w r j (kernel v φ) (centerPoint e B t) =
         t^(k-e*mixedOrder d r j)*mixedRow v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U j t) ∧
        nextPhysical v w φ r e B t =
         t^(k-e*(d+r))*nextOutput v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U t := by
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hH (i : Fin d) := (centerMultiplier_analytic hB e (v i)).1
  have h₀ (i : Fin d) := (centerMultiplier_analytic hB e (v i)).2
  let F := mixedRow v w r e E H U
  obtain ⟨φ,V,hV, phys⟩ := physical_mixed_kernel hr he v w hv hw k hk hB F
    (mixedRow_analytic v w r e E H U hH hu)
  obtain ⟨W,hW, rows⟩ := kernel_at_new_center hr he v w hv k hk hB V φ
    (fun i => (hV i).1) (fun i => (hV i).2)
  have heq (j : Fin d) : mixedRow v w r e E H W j =ᶠ[𝓝 0] F j := by
    apply analytic_germ_of_right (mixedRow_analytic _ _ _ _ _ _ _ hH (fun i => (hW i).1) j)
      (mixedRow_analytic _ _ _ _ _ _ _ hH hu j)
    filter_upwards [phys,rows,self_mem_nhdsWithin] with t ht hs hpos
    exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt hpos)) ((hs.1 j).symm.trans (ht.2 j))
  have ho (j : Fin d) : (mixedOrder d r j : ℝ) ≤ E := by
    have hj := j.isLt
    have hs : mixedOrder d r j ≤ 2*d-1 := by unfold mixedOrder; split <;> omega
    dsimp [E]
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left e hs).trans hk
  have unique := analytic_trace_unique hr.le he v w hv hw _ E ho H W U hH h₀ (fun i => (hW i).1) hu heq
  have comp : nextOutput v w r e E H W =ᶠ[𝓝 0] nextOutput v w r e E H U := by
    filter_upwards [eventually_all.mpr fun i => normalizedIterate_congr (H := H i) (unique i) e E (d+r)] with t ht
    simp only [nextOutput,ht]
  refine ⟨φ,?_⟩
  filter_upwards [phys,rows,nhdsWithin_le_nhds comp] with t hphys hrows hn
  exact ⟨hphys.1,hphys.2,hrows.2.trans (congrArg (fun z => t^(k-e*(d+r))*z) hn)⟩

/-- This form of the admissible-base M5 comparison speaks only about real
directional traces of kernels at the descendant point. The correction kernel
solves the homogeneous characteristic PDE locally and has the prescribed lower
output traces. Its top complementary trace is subtracted from the new kernel.
If the two column weights tie, the displayed coefficient is their sum. -/
theorem center_comparison_readings {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (v w : Fin d → ℝ) (hv : Function.Injective v)
    (k m n : ℕ) (hk : e*(2*d-1) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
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
  obtain ⟨U,hu,readOld⟩ := kernel_at_new_center hr he v w hv k hk hB V φ hV φV
  obtain ⟨Y,hy,pull,readNew⟩ := kernel_at_new_center_with_pull hr he v w hv k hk hB W ψ hW ψW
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

theorem physical_descendant_comparison_pinned {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k m n : ℕ) (hk : e*(2*d-1) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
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
    ∃ (corr : Fin d → ℝ → ℝ) (T : ℝ → ℝ) (C : ℝ), AnalyticAt ℝ T 0 ∧ (0 < C ∧ ∀ heig : ((2*d-1:ℕ):ℝ) ≤ (k:ℝ)/e+(m:ℝ)/e,
        C = inputMultiplier shape v w hv hw ((k:ℝ)/e+(m:ℝ)/e) heig) ∧
      T 0 = (if m ≤ n then C*input L 0 else 0) + (if n ≤ m then out r 0 else 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v corr) z = 0) ∧
        (∀ j : Fin d, physicalRow v w r j (kernel v corr) (centerPoint e B t) =
           if j.val ≤ L then 0 else physicalRow v w r j (kernel v ψ) (centerPoint e B t)) ∧
        nextPhysical v w ψ r e B t - nextPhysical v w corr r e B t =
          t^(k-e*(d+r))*(t^(min m n)*T t) := by
  have hr : r < d := by omega
  let H := fun i => centerMultiplier e (v i) B
  let E := (k:ℝ)/e
  have hE : ((2*d-1:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  obtain ⟨U,Y,hu,hy,_,readNew,im,om,dm⟩ := center_comparison_readings shape he v w hv k m n hk hB
    φ ψ V W hV hW φV ψW input out inp lower direct
  obtain ⟨Z,T,C,hZ,zrow,hT,hC,znext,z0⟩ := descendant_comparison_pinned shape he hP v w hv hw m n E hE H U Y
    (fun i => (centerMultiplier_analytic hB e _).1) (fun i => (centerMultiplier_analytic hB e _).2)
    hu hy input out hin hout im om dm
  obtain ⟨corr,act⟩ := realize_amplitude hr he v w hv hw k hk hB Z hZ
  refine ⟨corr,T,C,hT,hC,z0,?_⟩
  filter_upwards [act,readNew,znext,nhdsWithin_le_nhds (eventually_all.mpr zrow)] with t hc hn heq hz
  refine ⟨hc.1,fun j => ?_,?_⟩
  · rw [hc.2.1 j,hz j]
    by_cases hj : j.val ≤ L
    · simp [hj]
    · simpa only [if_neg hj] using (hn.1 j).symm
  · rw [hc.2.2]
    have hnext := hn.2
    change nextPhysical v w ψ r e B t = _ at hnext
    rw [hnext,← mul_sub,heq]

theorem physical_descendant_comparison {d L r e P : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hP : e < P) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k m n : ℕ) (hk : e*(2*d-1) ≤ k) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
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
    ∃ (corr : Fin d → ℝ → ℝ) (T : ℝ → ℝ) (C : ℝ), AnalyticAt ℝ T 0 ∧ 0 < C ∧
      T 0 = (if m ≤ n then C*input L 0 else 0) + (if n ≤ m then out r 0 else 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v corr) z = 0) ∧
        (∀ j : Fin d, physicalRow v w r j (kernel v corr) (centerPoint e B t) =
           if j.val ≤ L then 0 else physicalRow v w r j (kernel v ψ) (centerPoint e B t)) ∧
        nextPhysical v w ψ r e B t - nextPhysical v w corr r e B t =
          t^(k-e*(d+r))*(t^(min m n)*T t) := by
  obtain ⟨corr,T,C,hT,hC,coeff,physical⟩ := physical_descendant_comparison_pinned shape he hP v w hv hw
    k m n hk hB φ ψ V W hV hW φV ψW input out hin hout inp lower direct
  exact ⟨corr,T,C,hT,hC.1,coeff,physical⟩

end
end MixedLoewner.RamifiedTrace
