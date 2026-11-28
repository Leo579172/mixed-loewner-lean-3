import MixedLoewner.SheetPartition
import MixedLoewner.RamifiedCoordinate
import MixedLoewner.MovingCenterTrace

/-! # Positive physical abscissae on an axis sheet

On a sheet tangent to the positive horizontal axis, the ordinate in ramified
coordinates has the form `t^(e+1) B(t)`. A horizontal shear gives each
sufficiently small positive physical abscissa a unique small positive
ramified parameter. The proof applies the analytic inverse function theorem
after taking the positive e-th root of the abscissa.
-/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open RamifiedTrace

theorem PreparedGerm.axis_sheet_factor {F} (P : PreparedGerm F)
    (i : Fin P.system.sheets.length) (hi : i ∈ P.system.contactPacket 0 (P.e+1)) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧
      ∀ t : ℝ, (P.system.sheets.get i (t : ℂ)).re = t^(P.e+1) * B t := by
  let S := P.system
  let h := S.sheets.get i
  let T := tailAt h (P.e+1)
  have hT : AnalyticAt ℂ T 0 := (tailAt_series (S.convergent i) _).analyticAt
  let B (t : ℝ) := (T (t:ℂ)).re
  have hB : AnalyticAt ℝ B 0 := (reCLM.analyticAt _).comp
    ((hT.restrictScalars (𝕜:=ℝ)).comp_of_eq (ofRealCLM.analyticAt _) (by simp))
  refine ⟨B,hB,fun t => ?_⟩
  have coeff := (S.mem_packet _ _ _).mp hi
  have p := prefix_tailAt (S.convergent i) (P.e+1) (t:ℂ)
  have c : centerSum (S.expansion i).coeff (P.e+1) (t:ℂ) = 0 := by
    unfold centerSum
    apply Finset.sum_eq_zero
    intro j hj
    have eq : (S.expansion i).coeff j = 0 := coeff j (Finset.mem_range.mp hj)
    simp [eq]
  rw [c,zero_add] at p
  simpa [B,T,h,← ofReal_pow] using congrArg re p

/-- The angular slope of an axis sheet tends to zero on the positive ray. -/
theorem PreparedGerm.sheet_ordinate_ratio {F} (P : PreparedGerm F)
    (i : Fin P.system.sheets.length) (hi : i ∈ P.system.contactPacket 0 (P.e+1)) :
    Tendsto (fun t : ℝ => (P.system.sheets.get i (t:ℂ)).re / t^P.e) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hy⟩ := P.axis_sheet_factor i hi
  have hc : ContinuousAt (fun t : ℝ => t*B t) 0 := continuousAt_id.mul hB.continuousAt
  have lim : Tendsto (fun t : ℝ => t*B t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hy,pow_succ,eq_div_iff (pow_ne_zero _ (show 0<t from ht).ne')]
  ring

/-- The transverse slope tends to zero in physical coordinates. -/
theorem PreparedGerm.sheet_slope_tendsto_zero {F} (P : PreparedGerm F)
    (i : Fin P.system.sheets.length) (hi : i ∈ P.system.contactPacket 0 (P.e+1)) :
    Tendsto (fun t : ℝ =>
      deriv (fun r : ℝ => (P.system.sheets.get i (r:ℂ)).re) t /
        ((P.e:ℝ)*t^(P.e-1))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hy⟩ := P.axis_sheet_factor i hi
  let v := centerSpeed P.e 1 B
  have hv : Tendsto (fun t => v t - 1) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t => v t - 1) 0 :=
      (centerSpeed_analytic hB _ 1).continuousAt.sub continuousAt_const
    simpa [v,centerSpeed] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin,hB.eventually_analyticAt.filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with t ht hb
  let e := P.e
  have den : (e:ℝ)*t^(e-1) ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr P.positive.ne') (pow_ne_zero _ (show 0<t from ht).ne')
  rw [show (fun r : ℝ => (P.system.sheets.get i (r:ℂ)).re) =
      (fun r : ℝ => characteristicAbscissa e 1 B r - r^e) by
    funext r; rw [hy]; simp [characteristicAbscissa,e]]
  rw [((characteristicAbscissa_derivative hb.differentiableAt e P.positive 1).sub
    (hasDerivAt_pow e t)).deriv]
  change v t - 1 = ((e:ℝ)*t^(e-1)*v t - (e:ℝ)*t^(e-1))/((e:ℝ)*t^(e-1))
  rw [eq_div_iff den]; ring

private theorem tangent_id_preserves_positive {f : ℝ → ℝ} (hf : HasDerivAt f 1 0)
    (h0 : f 0 = 0) : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h0] using hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),?_⟩
  have h := hf.tendsto_slope_zero_right.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  filter_upwards [h,self_mem_nhdsWithin] with t ht hpos
  simp [h0,smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg_of_nonneg (le_of_lt (show 0<t from hpos)))

/-- Each small positive sheared abscissa picks exactly one local parameter of
this sheet, with the identities holding in both directions as positive germs. -/
theorem PreparedGerm.exists_shear_parameter {F} (P : PreparedGerm F)
    (i : Fin P.system.sheets.length) (hi : i ∈ P.system.contactPacket 0 (P.e+1)) (τ : ℝ) :
    ∃ pick : ℝ → ℝ, Tendsto pick (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ x : ℝ in 𝓝[>] 0, (pick x)^P.e + τ*(P.system.sheets.get i (pick x:ℂ)).re = x) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, pick (t^P.e+τ*(P.system.sheets.get i (t:ℂ)).re) = t := by
  obtain ⟨B,hB,hy⟩ := P.axis_sheet_factor i hi
  let c := characteristicCoordinate P.e τ B
  obtain ⟨g,g0,_,dg,left,right,power⟩ := exists_characteristicCoordinate_inverse hB P.e P.positive.ne' τ
  have gt := tangent_id_preserves_positive dg g0
  have ct : Tendsto c (𝓝[>] 0) (𝓝[>] 0) := tangent_id_preserves_positive
    (characteristicCoordinate_analytic hB P.e τ).2 (by simp [c,characteristicCoordinate])
  let root (x : ℝ) := x^((P.e:ℝ)⁻¹)
  have ep : 0 < (P.e:ℝ) := by exact_mod_cast P.positive
  have rt : Tendsto root (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc := Real.continuousAt_rpow_const 0 ((P.e:ℝ)⁻¹) (Or.inr (inv_nonneg.mpr ep.le))
      simpa [root,Real.zero_rpow (inv_ne_zero ep.ne')] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos (show 0<x from hx) _
  have rt0 : Tendsto root (𝓝[>] 0) (𝓝 0) := rt.mono_right nhdsWithin_le_nhds
  let pick (x : ℝ) := g (root x)
  have pt : Tendsto pick (𝓝[>] 0) (𝓝[>] 0) := gt.comp rt
  have pow_abs : ∀ᶠ t : ℝ in 𝓝 0,
      (c t)^P.e = t^P.e+τ*(P.system.sheets.get i (t:ℂ)).re := by
    filter_upwards [power] with t ht
    rw [hy,← mul_assoc]; exact ht
  refine ⟨pick,pt,?_,?_⟩
  · filter_upwards [(pt.mono_right nhdsWithin_le_nhds).eventually pow_abs,
      rt0.eventually right,self_mem_nhdsWithin] with x hp hr hx
    rw [← hp]
    change (c (g (root x)))^P.e = x
    rw [show c (g (root x)) = root x from hr]
    exact Real.rpow_inv_natCast_pow (le_of_lt (show 0<x from hx)) P.positive.ne'
  · filter_upwards [pow_abs.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),
      left.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),ct.eventually self_mem_nhdsWithin] with t hp hl hc
    rw [← hp]
    change g ((c t ^ P.e) ^ (P.e:ℝ)⁻¹) = t
    rw [Real.pow_rpow_inv_natCast (le_of_lt (show 0<c t from hc)) P.positive.ne']
    exact hl

end MixedLoewner.PuiseuxSheets
