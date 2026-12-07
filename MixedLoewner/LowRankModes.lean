import MixedLoewner.LowRankCutoff
import MixedLoewner.MeasuredPhysicalMode

/-! # Finite retained-rank decomposition

The projected ranks are constructed only up to `R`, and the last cutoff
is retained as a residual. Every pure difference has its actual monomial
chart at normalization `k ≥ e*(d+R)`. No zero residual is assumed.
-/
open Filter Set MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem lowRank_shift_row {d : ℕ} (c : Fin d → ℝ) (e s m : ℕ) (E : ℝ) (H V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0) :
    (fun t => ∑ i, c i*normalizedIterate e E (H i) (fun x => x^m*V i x) s t) =ᶠ[𝓝 0]
    (fun t => t^m * ∑ i, c i*normalizedIterate e (E+(m:ℝ)/e) (H i) (V i) s t) := by
  filter_upwards [eventually_all.mpr fun i => normalizedIterate_shift (hV i) (hH i) e E m s] with t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht i]
  ring

theorem identify_shifted_fit_bounded {d r e M : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (m : ℕ) (E : ℝ) (hE : (M:ℝ) ≤ E) (hs : ∀ j : Fin d, mixedOrder d r j ≤ M) (H U V : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (actualRows : ∀ j : Fin d, mixedRow v w r e E H U j =ᶠ[𝓝[>] 0]
        (fun t => t^m * mixedRow v w r e (E+(m:ℝ)/e) H V j t)) :
    (∀ i, U i =ᶠ[𝓝 0] fun t => t^m * V i t) ∧
      nextOutput v w r e E H U =ᶠ[𝓝 0] fun t => t^m * nextOutput v w r e (E+(m:ℝ)/e) H V t := by
  let W := fun i t => t^m * V i t
  have hW (i : Fin d) : AnalyticAt ℝ (W i) 0 := (analyticAt_id.pow m).mul (hV i)
  have ha (j : Fin d) : mixedRow v w r e E H U j =ᶠ[𝓝 0] mixedRow v w r e E H W j := by
    have col := (lowRank_shift_row (characteristicMatrix v w r j) e (mixedOrder d r j) m E H V hH hV).symm
    exact analytic_germ_of_right (mixedRow_analytic v w r e E H U hH hU j)
      (mixedRow_analytic v w r e E H W hH hW j) ((actualRows j).trans (col.filter_mono nhdsWithin_le_nhds))
  have amplitude := analytic_trace_unique hr he v w hv hw _ E
    (fun j => (Nat.cast_le.mpr (hs j)).trans hE) H U W hH h₀ hU hW ha
  refine ⟨amplitude,?_⟩
  have hnext := lowRank_shift_row (fun i => w i*v i^r) e (d+r) m E H V hH hV
  filter_upwards [hnext,eventually_all.mpr fun i => normalizedIterate_congr (H := H i) (amplitude i) e E (d+r)] with t ht hcols
  simp only [nextOutput,hcols]
  simp_rw [show ∀ (i : Fin d) (x : ℝ), w i*x*v i^r = (w i*v i^r)*x by intros; ring]
  exact ht

theorem pure_mode_of_measured_row_lowRank {d e m : ℕ} (r : Fin d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (E : ℝ) (hE : ((d+r.val:ℕ):ℝ) ≤ E) (H D : Fin d → ℝ → ℝ)
    (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hD : ∀ i, AnalyticAt ℝ (D i) 0) (C : ℝ → ℝ) (hC : AnalyticAt ℝ C 0)
    (row : ∀ j : Fin d, mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝[>] 0] fun t =>
      if j.val = d-1 then t^m*C t else 0) :
    ∃ V : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (V i) 0) ∧
      (∀ i, D i =ᶠ[𝓝 0] fun t => t^m * V i t) ∧
      (∀ l<d-(r.val+1), inputTrace v l e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ a<r.val, nextOutput v w a e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] fun _ => 0) ∧
      (nextOutput v w r.val e (E+(m:ℝ)/e) H V =ᶠ[𝓝 0] C) := by
  let E' := E+(m:ℝ)/e
  let data := fun (j : Fin d) (t : ℝ) => if j.val = d-1 then C t else 0
  have hf (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact hC
    · exact analyticAt_const
  have hr := r.isLt
  have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ d+r.val := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have hE' : ((d+r.val:ℕ):ℝ) ≤ E' :=
    hE.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  obtain ⟨V,hV,sol⟩ := analytic_mixed_trace (r := r.val+1) (by omega) he v w hv hw _ (d+r.val) horder E'
    (fun j => (Nat.cast_le.mpr (horder j)).trans hE') H data hH h₀ hf
  have eqr (j : Fin d) : mixedRow v w (r.val+1) e E' H V j =ᶠ[𝓝 0] data j := sol j
  have fact := identify_shifted_fit_bounded (r:=r.val+1) (by omega) he v w hv hw m E hE horder H D V hH h₀ hD hV
    (by
      intro j
      filter_upwards [row j,nhdsWithin_le_nhds (eqr j)] with t h hs
      change mixedRow v w (r.val+1) e E H D j t = t^m * mixedRow v w (r.val+1) e E' H V j t
      rw [h,hs]
      by_cases hj : j.val = d-1 <;> simp [data,hj])
  have output (a : ℕ) (ha : a ≤ r.val) : nextOutput v w a e E' H V =ᶠ[𝓝 0]
      fun t => if a = r.val then C t else 0 := by
    let j : Fin d := ⟨d-(r.val+1)+a,by omega⟩
    have hj : d-(r.val+1) ≤ j.val := by dsimp [j]; omega
    have hj' : j.val-(d-(r.val+1)) = a := by dsimp [j]; omega
    have hlast : j.val = d-1 ↔ a = r.val := by dsimp [j]; omega
    simpa only [row_output _ _ _ _ _ j hj,hj',data,hlast] using eqr j
  have input (l : ℕ) (hl : l<d-(r.val+1)) :
      inputTrace v l e E' H V =ᶠ[𝓝 0] fun _ => 0 := by
    let j : Fin d := ⟨l,by omega⟩
    have hj : j.val<d-(r.val+1) := hl
    have hn : j.val ≠ d-1 := by dsimp [j]; omega
    simpa only [row_input _ _ _ _ _ j hj,data,if_neg hn] using eqr j
  exact ⟨V,hV,fact.1,input,fun a h => by simpa [h.ne] using output a h.le,by simpa using output _ le_rfl⟩


theorem measured_physical_mode_lowRank {d e k m : ℕ} (r : Fin d) (he : 0 < e)
    (hk : e*(d+r.val) ≤ k) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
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
  have hE : ((d+r.val:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  obtain ⟨U,hU,fac,_,lower,top⟩ := pure_mode_of_measured_row_lowRank r he v w hv hw E hE H D
    (fun i => (centerMultiplier_analytic hB _ _).1) (fun i => (centerMultiplier_analytic hB _ _).2) hD C hC row
  obtain ⟨V,φ,hV,shape,pull,output⟩ := physical_modes_of_amplitudes (k:=k+m) he v w hv hB U hU
  have eqE : (((k+m:ℕ):ℝ)/e) = E+(m:ℝ)/e := by simp [E,add_div]
  have hr := r.isLt
  have valid (a : ℕ) (ha : a ≤ r.val) : e*(d+a) ≤ k+m :=
    (Nat.mul_le_mul_left e (by omega : d+a ≤ d+r.val)).trans (by omega)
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


theorem truncated_rank_modes {d e k R : ℕ} (hR : R < d) (he : 0 < e) (hk : e*(d+R) ≤ k)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (U : Fin d → ℝ → ℝ) (hU : ∀ i, AnalyticAt ℝ (U i) 0) :
    ∃ K : Fin (R+1) → Fin d → ℝ → ℝ, (∀ R i, AnalyticAt ℝ (K R i) 0) ∧
      (∀ R j, j<d-R.val → inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] inputTrace v j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U) ∧
      (∀ R j, j<R.val → nextOutput v w j e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) (K R)
        =ᶠ[𝓝 0] fun _ => 0) ∧
      (∀ i, K 0 i =ᶠ[𝓝 0] U i) ∧
      ∀ r : Fin R, let D := fun i t => K r.castSucc i t - K r.succ i t
        (∀ i, D i =ᶠ[𝓝 0] fun _ => 0) ∨
        ∃ (m : ℕ) (c : ℝ) (φ : Fin d → ℝ → ℝ), c ≠ 0 ∧ (∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ (φ i) x) ∧
          (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), φ i (characteristicAbscissa e (v i) B t) = t^k*D i t) ∧
          ∀ δ : ℕ, 0 < δ → ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a) = a^r.val*c ∧
            Carries (centerHeight B e) e (e+δ) (k+m-e*d+δ*r.val) a (characteristicY v w (kernel v φ)) G := by
  let E := (k:ℝ)/e
  let H := fun i => centerMultiplier e (v i) B
  have hE : ((d+R:ℕ):ℝ) ≤ E := by
    apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  have hH (i) : AnalyticAt ℝ (H i) 0 := (centerMultiplier_analytic hB _ _).1
  have h₀ (i) : H i 0 = 1 := (centerMultiplier_analytic hB _ _).2
  obtain ⟨K,hK,inputs,outputs,first⟩ := truncated_cutoff_family hR he v w hv hw E hE H U hH h₀ hU
  refine ⟨K,hK,inputs,outputs,first,fun r => ?_⟩
  let D := fun i t => K r.castSucc i t - K r.succ i t
  let T := nextOutput v w r.val e E H (K r.castSucc)
  have hT : AnalyticAt ℝ T 0 := by
    unfold T nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (hH i) (hK _ i) _ _ _)).mul analyticAt_const
  have hD (i) : AnalyticAt ℝ (D i) 0 := (hK _ i).sub (hK _ i)
  have row (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝 0] fun t => if j.val = d-1 then T t else 0 :=
    cutoff_difference_rows (r:=⟨r.val,by omega⟩) v w E H U (K r.castSucc) (K r.succ) hH (hK _) (hK _)
      (inputs r.castSucc) (inputs r.succ) (outputs r.castSucc) (outputs r.succ) j
  by_cases hz : ∀ᶠ t in 𝓝 0, T t = 0
  · left
    have horder (j : Fin d) : mixedOrder d (r.val+1) j ≤ d+R := by
      have hj := j.isLt
      unfold mixedOrder
      split <;> omega
    have hr := r.isLt
    apply analytic_trace_unique (r:=r.val+1) (by omega) he v w hv hw _ E
      (fun j => (Nat.cast_le.mpr (horder j)).trans hE) H D (fun _ _ => 0) hH h₀ hD (fun _ => analyticAt_const)
    intro j
    have zer (i : Fin d) (n : ℕ) : normalizedIterate e E (H i) (fun _ => 0) n = fun _ => 0 := by
      induction n with
      | zero => rfl
      | succ n ih => funext t; simp [normalizedIterate,ih]
    filter_upwards [row j,hz] with t ht hzero
    change mixedRow v w (r.val+1) e E H D j t = _
    rw [ht,hzero]
    simp [zer]
  · right
    obtain ⟨m,C,hC,cne,fac⟩ := hT.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have read (j : Fin d) : mixedRow v w (r.val+1) e E H D j =ᶠ[𝓝[>] 0]
        fun t => if j.val = d-1 then t^m*C t else 0 := by
      filter_upwards [nhdsWithin_le_nhds (row j),nhdsWithin_le_nhds fac] with t h ht
      simp only [h,ht,sub_zero,smul_eq_mul]
    obtain ⟨φ,regular,pull,charts⟩ := measured_physical_mode_lowRank ⟨r.val,by omega⟩ he ((Nat.mul_le_mul_left e (by omega : d+r.val ≤ d+R)).trans hk) v w hv hw hB D hD C hC read
    exact ⟨m,C 0/(r.val.factorial:ℝ),φ,div_ne_zero cne (by exact_mod_cast Nat.factorial_ne_zero r.val),regular,pull,charts⟩


end
end MixedLoewner.RamifiedTrace
