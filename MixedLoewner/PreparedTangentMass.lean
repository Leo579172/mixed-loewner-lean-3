import MixedLoewner.PreparedTangentShear
import MixedLoewner.InitialTaylorFace
import MixedLoewner.BoundaryLeadingSigns

/-! The multiplicity of the first tangent face survives the transverse shear.
The prepared packet therefore has precisely the mass read from the original
Taylor diagonal before choosing a regular projection fiber. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic SlopeOperator Crossings

/-- Termwise pullback of a real analytic germ by a continuous linear map. -/
theorem taylor_linear_pullback {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (h : HasFPowerSeriesAt u p 0) (L : ℂ →L[ℝ] ℂ) :
    HasFPowerSeriesAt (u ∘ L) (p.compContinuousLinearMap L) 0 := by
  let q := p.compContinuousLinearMap L
  obtain ⟨C,r,hC,hr,hb⟩ := p.le_mul_pow_of_radius_pos h.radius_pos
  let a := ‖L‖+1
  have ha : 0<a := by dsimp [a]; positivity
  let R : NNReal := ⟨(a*r)⁻¹,by positivity⟩
  have hR : (0:ENNReal)<R := ENNReal.coe_pos.mpr (show 0 < (a*r)⁻¹ by positivity)
  have pos : 0<q.radius := by
    apply hR.trans_le (q.le_radius_of_bound C _)
    intro n
    have hn : ‖q n‖ ≤ ‖p n‖ * ‖L‖^n := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (p n).norm_compContinuousLinearMap_le (fun _ => L)
    calc
      _ ≤ (C*r^n * a^n) * ((a*r)⁻¹)^n := by
        change ‖q n‖ * ((a*r)⁻¹)^n ≤ _
        gcongr
        exact hn.trans (mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [a]; linarith) n)
          (by positivity) (by positivity))
      _ = C := by rw [inv_pow,mul_pow]; field_simp; ring
  refine (q.hasFPowerSeriesOnBall pos).hasFPowerSeriesAt.congr ?_
  have tend : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.continuousAt.tendsto (x := (0:ℂ))
  filter_upwards [tend.eventually h.eventually_hasSum_sub] with z hz
  simpa only [FormalMultilinearSeries.sum,sub_zero,Function.comp_apply,
    FormalMultilinearSeries.compContinuousLinearMap_apply,q] using hz.tsum_eq

private theorem poly_regular (p : ℝ[X]) (x : ℝ) : AnalyticAt ℝ p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=x)).fun_mul (analyticAt_id.pow n)

private theorem poly_zero_jet (p : ℝ[X]) (hp : p≠0) :
    ∃ J : ScalarJet p.eval 0, J.order=p.rootMultiplicity 0 := by
  obtain ⟨B,eq,hb⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨⟨p.rootMultiplicity 0,B.eval,poly_regular _ _,fun ez=>hb (Polynomial.dvd_iff_isRoot.mpr ez),?_⟩,rfl⟩
  apply Filter.Eventually.of_forall
  intro t
  simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using congrArg (fun q : ℝ[X] => q.eval t) eq

theorem shear_slope_multiplicity {m : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) ℝ)
    (τ : ℝ) (hP : inputSlope P 1 ≠ 0) :
    (inputSlope (P.compContinuousLinearMap (fun _ => tangentShear τ)) 1).rootMultiplicity 0 =
      (inputSlope P 1).rootMultiplicity 0 := by
  let Q := inputSlope P 1
  let T := inputSlope (P.compContinuousLinearMap (fun _ => tangentShear τ)) 1
  let x (v : ℝ) := 1+τ*v
  let s (v : ℝ) := v/x v
  have ax : AnalyticAt ℝ x 0 := analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  have x0 : x 0=1 := by simp [x]
  have xr : x 0≠0 := by simp [x]
  have ar : AnalyticAt ℝ s 0 := analyticAt_id.div ax xr
  obtain ⟨B,eq,hb⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  let k := Q.rootMultiplicity 0
  let V (v : ℝ) := x v ^ m * (x v)⁻¹ ^ k * B.eval (s v)
  have aV : AnalyticAt ℝ V 0 := ((ax.pow m).mul ((ax.inv xr).pow k)).mul ((poly_regular B _).comp ar)
  have b0 : B.eval 0 ≠ 0 := fun ez=>hb (Polynomial.dvd_iff_isRoot.mpr ez)
  have v0 : V 0≠0 := by simpa [V,x,s] using b0
  have ex : ∀ᶠ v in 𝓝 0, T.eval v = (v-0)^k*V v := by
    filter_upwards [ax.continuousAt.eventually_ne xr] with v hv
    have pt : tangentShear τ (⟨1,v⟩:ℂ) = x v • (⟨1,s v⟩:ℂ) := by
      apply Complex.ext <;> simp [x,s,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
        field_simp [show 1+τ*v≠0 from hv]
    have hom := P.map_smul_univ (fun _ : Fin m => x v) (fun _ => (⟨1,s v⟩:ℂ))
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hom
    have form : T.eval v=x v ^ m * Q.eval (s v) := by
      rw [inputSlope_line,inputSlope_line]
      simpa only [one_mul,ContinuousMultilinearMap.compContinuousLinearMap_apply,pt] using hom
    have qt : Q.eval (s v)=(s v)^k*B.eval (s v) := by conv_lhs => rw [eq]; simp [k]
    rw [form,qt]
    dsimp only [V,s]
    rw [sub_zero,div_eq_mul_inv,mul_pow]
    ring
  let J : ScalarJet T.eval 0 := ⟨k,V,aV,v0,ex⟩
  have hT : T≠0 := by
    intro hz
    have ev := ex.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have nz := (aV.continuousAt.eventually_ne v0).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨v,hh,hn,hp⟩ := (ev.and (nz.and self_mem_nhdsWithin)).exists
    have vv : v≠0 := ne_of_gt hp
    simp [hz,vv,hn] at hh
  obtain ⟨K,hK⟩ := poly_zero_jet T hT
  exact hK.symm.trans (K.same J).1

/-- The packet exposed by preparation has the original unsheared tangent
multiplicity, so a high tangent gives an actual initial node. -/
theorem exists_sheared_germPair_with_mass {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (cs : List ℝ) (M : ℕ)
    (lower : ∀ j<M, ∀ z : ℂ, p j (fun _ => z)=0) (hP : inputSlope (p M) 1≠0)
    (hn : ¬u=ᶠ[𝓝 0] 0) (hH : ¬directions (cs.map transDirection) u=ᶠ[𝓝 0] 0) :
    ∃ τ : ℝ, ∃ A : GermPair, A.cs=cs.map (·+τ) ∧
      realInput A.input=ᶠ[𝓝 0] u ∘ tangentShear τ ∧
      realInput A.output=ᶠ[𝓝 0] directions (cs.map transDirection) u ∘ tangentShear τ ∧
      A.axisMass=(inputSlope (p M) 1).rootMultiplicity 0 ∧
      A.P.system.chartWeight 0 A.P.e = A.P.e*M := by
  obtain ⟨τ,A,hcs,hi,ho⟩ := exists_sheared_germPair hp.analyticAt cs hn hH
  have ser := taylor_linear_pullback hp (tangentShear τ)
  have first : ∃ z : ℂ, (p.compContinuousLinearMap (tangentShear τ) M) (fun _ => z) ≠ 0 := by
    by_contra! all
    apply hP
    apply Polynomial.funext
    intro v
    rw [inputSlope_line]
    have inv : tangentShear τ (tangentShear (-τ) (⟨1,v⟩ : ℂ)) = (⟨1,v⟩ : ℂ) := by
      simp [add_assoc]
    simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,Function.comp_def,
      inv,one_mul,eval_zero] using all (tangentShear (-τ) (⟨1,v⟩:ℂ))
  obtain ⟨hm,hw⟩ := A.axis_mass_from_taylor hi ser M (fun j hj z=>lower j hj (tangentShear τ z)) first
  exact ⟨τ,A,hcs,hi,ho,hm.symm.trans (shear_slope_multiplicity (p M) τ hP),hw⟩

end MixedLoewner.PuiseuxSheets
