import MixedLoewner.KernelAtNewCenter
import MixedLoewner.DescendantRaw
import MixedLoewner.PhysicalModeMonomial

/-! # Characteristic interpolation at the retained ranks

The rank-dependent normalization bound suffices. The last theorem constructs
the input contribution to residual transport from an actual carried chart.
It does not prove the coarse-companion contribution, the full two-scale
minimum estimate, or its integration into the crossing induction.
-/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

private theorem rank_coord_center (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) :
    coord c (centerPoint e B t) = characteristicAbscissa e c B t := by
  simp only [coord_apply, centerPoint, characteristicAbscissa]
  ring

theorem physical_mixed_kernel_at_rank {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    (k : ℕ) (hk : e*(d+r) ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (F : Fin d → ℝ → ℝ)
    (hF : ∀ i, AnalyticAt ℝ (F i) 0) :
    ∃ (φ V : Fin d → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x : ℝ, φ i x = (x^(e : ℝ)⁻¹)^k * V i (x^(e : ℝ)⁻¹)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v φ) z = 0) ∧
        ∀ j, physicalRow v w r j (kernel v φ) (centerPoint e B t) =
          t^(k-e*mixedOrder d r j) * F j t := by
  let order := fun j : Fin d => mixedOrder d r j
  have ho (j : Fin d) : order j ≤ d+r := by
    have hj := j.isLt
    unfold order mixedOrder
    split <;> omega
  obtain ⟨U,hU,rows⟩ := moving_trace_exact hr.le he v w hv hw order (d+r) k ho hk hB F hF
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
    (rank_coord_center e _ B t).symm ▸ ht i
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
    rw [hderivs j i, characteristicMatrix, if_pos hj, Function.comp_apply, rank_coord_center]
    simp [order,mixedOrder,hj]
  · rename_i hj
    rw [vertical_characteristicY_kernel v w hv φ _ _ han]
    apply Finset.sum_congr rfl
    intro i _
    rw [hderivs j i, characteristicMatrix, if_neg hj, Function.comp_apply, rank_coord_center]
    simp [order,mixedOrder,hj]


theorem kernel_at_new_center_with_pull_at_rank {d r e : ℕ} (hr : r < d) (he : 0 < e)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (k : ℕ) (hk : e*(d+r) ≤ k)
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
  have ho (j : Fin d) : mixedOrder d r j ≤ d+r := by
    have hj := j.isLt
    unfold mixedOrder
    split <;> omega
  have rows := eventually_all.mpr fun (j : Fin d) => eventually_all.mpr fun (i : Fin d) =>
    derivs i (mixedOrder d r j) ((Nat.mul_le_mul_left e (ho j)).trans hk)
  have next := eventually_all.mpr fun (i : Fin d) =>
    derivs i (d+r) ((Nat.mul_le_mul_left e (by omega : d+r ≤ d+r)).trans hk)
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


/-- Every rank retained by the updated paper is within the actual physical
interpolation domain at normalization n, including the residual endpoint. -/
theorem retained_rank_normalization {d n r e : ℕ} (hd : d ≤ n)
    (hr : r ≤ min (n-d) (d-1)) : e*(d+r) ≤ e*n := by
  apply Nat.mul_le_mul_left
  have h := hr.trans (min_le_left _ _)
  omega


theorem matching_kernel_at_degree {d e s n : ℕ} (hs : s<d) (he : 0<e) (degree : d+s≤n) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hU : HasFPowerSeriesAt U p 0) (zero : ∀ j<n, p j=0) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) :
    let k := e*n
    ∃ ψ W : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v ψ) z=0) ∧
      (∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t)=verticalDerivs j U (centerPoint e B t)) ∧
      (∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t=0) := by
  classical
  let k := e*n
  choose A hA read using fun j : Fin d => admissible_input_rows hU zero hB e he j.val
  let data := fun (j : Fin d) (t : ℝ) => if j.val<d-s then A j t else 0
  have ha (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact hA j
    · exact analyticAt_const
  obtain ⟨ψ,W,hW,raw⟩ := physical_mixed_kernel_at_rank hs he v w hv hw k (Nat.mul_le_mul_left e degree) hB data ha
  refine ⟨ψ,W,fun i => (hW i).1,fun i => (hW i).2,raw.mono (fun _ h => h.1),?_,?_⟩
  · intro j hj
    let i : Fin d := ⟨j,by omega⟩
    filter_upwards [raw,nhdsWithin_le_nhds (read i)] with t hk ht
    have row := hk.2 i
    have hl : i.val<d-s := hj
    exact (show verticalDerivs i.val (kernel v ψ) (centerPoint e B t) = _ from by
      simpa only [physicalRow,mixedOrder,if_pos hl,data,k] using row).trans ht.symm
  · intro j hj
    let i : Fin d := ⟨d-s+j,by omega⟩
    have hl : ¬ i.val<d-s := by dsimp [i]; omega
    have val : i.val-(d-s)=j := by dsimp [i]; omega
    filter_upwards [raw] with t hk
    simpa only [nextPhysical,physicalRow,mixedOrder,if_neg hl,data,val,mul_zero] using hk.2 i


/-- The residual endpoint needs only its first r companion jets to vanish.
Its whole actual companion then has an analytic fine-chart profile at the
Taylor-remainder weight k-e*d+δ*r.  The boundary coefficient is allowed to
vanish: this is a lower order bound, not an assertion of a surviving mode. -/
theorem residual_companion_profile_at_rank {d e k r δ : ℕ}
    (hr : r<d) (he : 0<e) (hδ : 0<δ) (hk : e*(d+r)≤k)
    (v w : Fin d → ℝ) (hv : Function.Injective v)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (zero : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t)=0) :
    ∃ (c : ℝ) (G : ℝ×ℝ→ℝ), ∀ a : ℝ,
      AnalyticAt ℝ G (0,a) ∧ G (0,a)=a^r*c ∧
      Carries (centerHeight B e) e (e+δ) (k-e*d+δ*r) a
        (characteristicY v w (kernel v φ)) G := by
  obtain ⟨U,hU,_pull,rows⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB V φ hV shape
  let C := nextOutput v w r e ((k:ℝ)/e) (fun i=>centerMultiplier e (v i) B) U
  have hC : AnalyticAt ℝ C 0 := by
    unfold C nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul
      (normalizedIterate_analytic (centerMultiplier_analytic hB e (v i)).1
        (hU i).1 _ _ _)).mul analyticAt_const
  have top : ∀ᶠ t in 𝓝[>] (0:ℝ),
      nextPhysical v w φ r e B t=t^(k-e*(d+r))*C t := by
    exact rows.mono fun _ h=>h.2
  obtain ⟨G,hG⟩ := physical_mode_monomial he hδ hk v w hv hB V φ hV shape C hC zero top
  exact ⟨C 0/(r.factorial:ℝ),G,hG⟩

/-- The input half of low-degree residual transport, at its improved
normalization. A coarse input of weight H+d*(e+δ) constructs an actual
rank-r fit of weight H+e*d+(r+1)*δ. On every finer scale e+η its
companion has the residual lower weight H+(r+1)*δ+η*r.
The field is constructed from the coarse chart; no fitted-kernel existence
or output-order conclusion is assumed. -/
theorem residual_input_transfer_at_rank {d e r δ H : ℕ}
    (hr : r<d) (he : 0<e) (hδ : 0<δ) (floor : e*r≤H)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0)
    (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {F : ℂ→ℝ} {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (H+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,a), 0<z.1 →
      AnalyticAt ℝ F (polyChart (centerHeight b e) e (e+δ) z)) :
    let B := shiftedHeight b path δ
    let k := H+e*d+(r+1)*δ
    ∃ (φ V : Fin d→ℝ→ℝ),
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d-r, ∀ᶠ t in 𝓝[>] (0:ℝ),
        verticalDerivs j (kernel v φ) (centerPoint e B t)=
        verticalDerivs j F (centerPoint e B t)) ∧
      (∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
        verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t)=0) ∧
      ∀ η, 0<η → ∃ (c : ℝ) (Q : ℝ×ℝ→ℝ), ∀ u : ℝ,
        AnalyticAt ℝ Q (0,u) ∧ Q (0,u)=u^r*c ∧
        Carries (centerHeight B e) e (e+η) (H+(r+1)*δ+η*r) u
          (characteristicY v w (kernel v φ)) Q := by
  intro B k
  have hB := shiftedHeight_analytic hb hp δ
  have hk : e*(d+r)≤k := by
    dsimp [k]
    rw [Nat.mul_add]
    omega
  choose C hC _ readings using fun j : Fin d =>
    terminal_input_readings hp pa hG input regular j.val j.isLt.le
  let data := fun (j : Fin d) (t : ℝ) =>
    if j.val<d-r then t^((d-1-r-j.val)*δ)*C j t else 0
  have hdata (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact (analyticAt_id.pow _).mul (hC j)
    · exact analyticAt_const
  obtain ⟨φ,V,shape,raw⟩ := physical_mixed_kernel_at_rank hr he v w hv hw k hk hB data hdata
  have center (t : ℝ) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  have jets (j : ℕ) (hj : j<d-r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v φ) (centerPoint e B t)=
      verticalDerivs j F (centerPoint e B t) := by
    let i : Fin d := ⟨j,by omega⟩
    have small : i.val<d-r := hj
    have split : (r+1)*δ+(d-1-r-j)*δ=(d-j)*δ := by
      rw [←Nat.add_mul]
      congr 1
      omega
    have loss := Nat.mul_le_mul_left e (show j≤d by omega)
    have base : k-e*j=H+e*(d-j)+(r+1)*δ := by
      dsimp [k]
      rw [Nat.mul_sub]
      omega
    have exponent : k-e*j+(d-1-r-j)*δ=H+(d-j)*(e+δ) := by
      rw [base,Nat.mul_add,Nat.mul_comm (d-j) e]
      omega
    filter_upwards [raw,readings i] with t hrw ht
    have read := hrw.2 i
    simp only [physicalRow,mixedOrder,if_pos small,data] at read
    change verticalDerivs j (kernel v φ) (centerPoint e B t)=_
    rw [read,←mul_assoc,←pow_add,exponent,center,ht]
  have zero (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t)=0 := by
    let i : Fin d := ⟨d-r+j,by omega⟩
    have hl : ¬i.val<d-r := by dsimp [i]; omega
    have val : i.val-(d-r)=j := by dsimp [i]; omega
    filter_upwards [raw] with t ht
    simpa only [physicalRow,mixedOrder,if_neg hl,data,val,mul_zero] using ht.2 i
  refine ⟨φ,V,shape,jets,zero,?_⟩
  intro η hη
  obtain ⟨c,Q,hQ⟩ := residual_companion_profile_at_rank hr he hη hk v w hv hB V φ
    (fun i=>(shape i).1) (fun i=>(shape i).2) zero
  have weight : k-e*d+η*r=H+(r+1)*δ+η*r := by dsimp [k]; omega
  exact ⟨c,Q,fun u=>by simpa only [weight] using hQ u⟩

end MixedLoewner.RamifiedTrace
