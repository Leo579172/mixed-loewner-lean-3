import MixedLoewner.AxisAttachment
import MixedLoewner.HomogeneousAngularAction

/-! # The first prepared face equals the ordinary Taylor polynomial on slopes -/
noncomputable section
open Filter Polynomial Finset Complex Asymptotics
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

def slopePoint (e : ℕ) (t v : ℝ) := (⟨t^e,t^e*v⟩ : ℂ)

private theorem slopePoint_eq (e : ℕ) (t v : ℝ) :
    slopePoint e t v = (t^e) • (⟨1,v⟩ : ℂ) := by
  apply Complex.ext <;> simp [slopePoint,Complex.smul_re,Complex.smul_im,← Complex.ofReal_pow]

private theorem tpow_tends {e : ℕ} (he : 0<e) :
    Tendsto (fun t : ℝ => t^e) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuousAt_id.pow e : ContinuousAt (fun t : ℝ => t^e) 0)).tendsto
  simpa [zero_pow he.ne'] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

private theorem slopePoint_tends {e : ℕ} (he : 0<e) (v : ℝ) :
    Tendsto (fun t => slopePoint e t v) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [slopePoint_eq]
  simpa using (tpow_tends he).smul_const (⟨1,v⟩ : ℂ)

theorem taylor_slope_limit {u : ℂ → ℝ} {L : FormalMultilinearSeries ℝ ℂ ℝ}
    (hL : HasFPowerSeriesAt u L 0) (m : ℕ)
    (hlower : ∀ j<m, ∀ z : ℂ, L j (fun _ => z)=0)
    {e : ℕ} (he : 0<e) (v : ℝ) :
    Tendsto (fun t : ℝ => u (slopePoint e t v) / t^(e*m)) (𝓝[>] 0)
      (𝓝 (L m (fun _ => (⟨1,v⟩ : ℂ)))) := by
  let U (z : ℂ) := L m (fun _ => z)
  let a : ℂ := ⟨1,v⟩
  have partials (z : ℂ) : L.partialSum (m+1) z = U z := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj => hlower j (Finset.mem_range.mp hj) z),zero_add]
  have big := hL.isBigO_sub_partialSum_pow (m+1)
  simp only [zero_add,partials] at big
  have rem : (fun z => u z-U z) =o[𝓝 0] (fun z : ℂ => ‖z‖^m) := by
    exact big.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self m))
  have rem0 := rem.tendsto_div_nhds_zero.comp (slopePoint_tends he v)
  have hs (t : ℝ) : U (slopePoint e t v) = t^(e*m) * U a := by
    rw [slopePoint_eq]
    have h := (L m).map_smul_univ (fun _ => t^e) (fun _ => a)
    simpa [U,a,smul_eq_mul,← pow_mul] using h
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (fun h => by
    have hh : (1:ℝ)=0 := congrArg Complex.re h
    norm_num at hh)
  have lim := (rem0.mul_const (‖a‖^m)).add_const (U a)
  simp only [zero_mul,zero_add] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos := pow_pos (show 0<t from ht) e
  have hnorm : ‖slopePoint e t v‖^m = t^(e*m)*‖a‖^m := by
    rw [slopePoint_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,mul_pow,← pow_mul]
  change ((u (slopePoint e t v)-U (slopePoint e t v))/‖slopePoint e t v‖^m)*‖a‖^m+U a=_
  rw [hs,hnorm]
  field_simp [ne_of_gt (show 0<t from ht),ha.ne']
  ring

theorem PreparedGerm.outer_slope_limit {F : ℂ × ℂ → ℂ} (P : PreparedGerm F) (q : ℝ[X])
    (hq : q.map ofRealHom = C (P.unit (0,0))*P.system.contactFace 0 P.e) (v : ℝ) :
    Tendsto (fun t : ℝ => realInput F (slopePoint P.e t v)/t^(P.system.chartWeight 0 P.e))
      (𝓝[>] 0) (𝓝 (q.eval v)) := by
  let G := P.system.unitChart P.unit 0 P.e
  have hf := ramified_unit_chart P.roots P.analytic P.factorization P.analyticUnit P.nonzeroUnit
    (0 : ℕ → ℂ) P.positive rfl (v:ℂ)
  have ht : Tendsto (fun t : ℝ => ((t:ℂ),(v:ℂ))) (𝓝[>] 0) (𝓝 (0,(v:ℂ))) := by
    apply Tendsto.prodMk_nhds _ tendsto_const_nhds
    simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have bdy : G (0,(v:ℂ)) = ((q.eval v:ℝ):ℂ) := by
    have bdy := hf.2.2.1
    change G _ = eval (ofRealHom v) (C (P.unit (0,0))*P.system.contactFace 0 P.e) at bdy
    simpa only [← hq,eval_map,eval₂_at_apply] using bdy
  have lim := continuous_re.continuousAt.tendsto.comp (hf.2.1.continuousAt.tendsto.comp ht)
  change Tendsto (fun t : ℝ => (G ((t:ℂ),(v:ℂ))).re) _ (𝓝 (G (0,(v:ℂ))).re) at lim
  rw [bdy] at lim
  apply lim.congr'
  filter_upwards [ht.eventually hf.2.2.2,self_mem_nhdsWithin] with t he htpos
  have hpos : 0 < t := htpos
  have hmap : chartMap P.e P.e 0 ((t:ℂ),(v:ℂ)) = (((slopePoint P.e t v).re:ℂ),((slopePoint P.e t v).im:ℂ)) := by
    simp [chartMap,centerSum,slopePoint]
  rw [hmap] at he
  have hEq := congrArg Complex.re he
  change realInput F (slopePoint P.e t v) = ((t:ℂ)^_*(G ((t:ℂ),(v:ℂ)))).re at hEq
  rw [← ofReal_pow,re_ofReal_mul] at hEq
  exact (eq_div_iff (pow_ne_zero _ hpos.ne')).mpr ((mul_comm _ _).trans hEq.symm)

private theorem ray_power_order {e k l : ℕ} {u : ℂ → ℝ} {q h : ℝ[X]}
    (hq : q ≠ 0)
    (hk : ∀ v : ℝ, Tendsto (fun t : ℝ => u (slopePoint e t v)/t^k) (𝓝[>] 0) (𝓝 (q.eval v)))
    (hl : ∀ v : ℝ, Tendsto (fun t : ℝ => u (slopePoint e t v)/t^l) (𝓝[>] 0) (𝓝 (h.eval v))) : l ≤ k := by
  by_contra! hlt
  apply hq
  apply Polynomial.funext
  intro v
  have hh := (tpow_tends (Nat.sub_pos_of_lt hlt)).mul (hl v)
  have he : (fun t : ℝ => u (slopePoint e t v)/t^k) =ᶠ[𝓝[>] 0] fun t => t^(l-k) * (u (slopePoint e t v)/t^l) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := ne_of_gt (show 0<t from ht)
    have hm : t^(l-k)*t^k=t^l := by rw [← pow_add,Nat.sub_add_cancel hlt.le]
    field_simp [hn]
    linear_combination u (slopePoint e t v)*hm.symm
  simpa using tendsto_nhds_unique_of_eventuallyEq (hk v) hh he

/-- The ramified outer weight is exactly E times the original Cartesian
degree. Its complete polynomial, including the unit, is the slope
specialization of the lowest nonzero Taylor diagonal. -/
theorem PreparedGerm.initial_taylor_face {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0)
    {u : ℂ → ℝ} (hU : realInput F =ᶠ[𝓝 0] u) {L : FormalMultilinearSeries ℝ ℂ ℝ}
    (hL : HasFPowerSeriesAt u L 0) (m : ℕ) (hlower : ∀ j<m, ∀ z : ℂ, L j (fun _ => z)=0)
    (q : ℝ[X]) (hq : q ≠ 0) (hqev : ∀ v : ℝ, q.eval v = L m (fun _ => (⟨1,v⟩:ℂ))) :
    q.map ofRealHom = C (P.unit (0,0))*P.system.contactFace 0 P.e ∧
      P.system.chartWeight 0 P.e = P.e*m := by
  obtain ⟨g,hg,_⟩ := P.real_face hreal (fun _ => 0) P.positive rfl
  have hbc : (fun _ : ℕ => ((0:ℝ):ℂ)) = 0 := by ext; simp
  rw [hbc] at hg
  have hgn : g ≠ 0 := by
    intro hz
    exact (mul_ne_zero (C_ne_zero.mpr P.nonzeroUnit) (P.system.contactFace_ne 0 P.e)) (hg.symm.trans (by simp [hz]))
  have ha (v : ℝ) := P.outer_slope_limit g hg v
  have h1 (v : ℝ) : Tendsto (fun t : ℝ => u (slopePoint P.e t v)/t^(P.system.chartWeight 0 P.e))
      (𝓝[>] 0) (𝓝 (g.eval v)) :=
    (ha v).congr' (((slopePoint_tends P.positive v).eventually hU).mono fun t ht => congrArg (·/t^_) ht)
  have h2 (v : ℝ) := (hqev v).symm ▸ taylor_slope_limit hL m hlower P.positive v
  have hk := le_antisymm (ray_power_order hq h2 h1) (ray_power_order hgn h1 h2)
  have eq : q=g := Polynomial.funext fun v => tendsto_nhds_unique ((hk ▸ h2 v)) (h1 v)
  exact ⟨eq ▸ hg,hk⟩

private theorem inputSlope_ne {m : ℕ} (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) ℝ)
    (hD : ∃ z : ℂ, D (fun _ => z) ≠ 0) : SlopeOperator.inputSlope D 1 ≠ 0 := by
  obtain ⟨z,hz⟩ := hD
  have hpoint : ∃ w : ℂ, w.re ≠ 0 ∧ D (fun _ => w) ≠ 0 := by
    by_cases h : z.re=0
    · have hlim : Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
        have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simpa using ht.const_add z
      have hdiag : ContinuousAt (fun w : ℂ => D (fun _ => w)) z :=
        D.analyticAt.continuousAt.comp (continuousAt_pi.mpr (fun _ => continuousAt_id))
      obtain ⟨t,hpos,hn⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and
        (hlim.eventually (hdiag.eventually_ne hz))).exists
      exact ⟨_,by simp [h,hpos.ne'],hn⟩
    · exact ⟨z,h,hz⟩
  obtain ⟨w,hw,hn⟩ := hpoint
  intro h
  have hh := SlopeOperator.inputSlope_chart D 1 hw
  apply hn
  exact_mod_cast (by simpa [h,SlopeOperator.inputDiagonal,SlopeOperator.homogeneous] using hh :
    (D (fun _ => w):ℂ)=0)

/-- The integer selecting a high positive-axis input packet is the
ordinary root multiplicity of the first homogeneous slope polynomial.
No prepared coefficient or depth needs to be supplied to check it. -/
theorem GermPair.axis_mass_from_taylor (A : GermPair) {u : ℂ → ℝ} (hU : realInput A.input =ᶠ[𝓝 0] u)
    {L : FormalMultilinearSeries ℝ ℂ ℝ} (hL : HasFPowerSeriesAt u L 0) (m : ℕ)
    (hlower : ∀ j<m, ∀ z : ℂ, L j (fun _ => z)=0) (hfirst : ∃ z : ℂ, L m (fun _ => z) ≠ 0) :
    (SlopeOperator.inputSlope (L m) 1).rootMultiplicity 0 = A.axisMass ∧
      A.P.system.chartWeight 0 A.P.e = A.P.e*m := by
  let q := SlopeOperator.inputSlope (L m) 1
  have he := A.P.initial_taylor_face A.realInputGerm hU hL m hlower q (inputSlope_ne _ hfirst)
    (fun v => by simpa [q] using SlopeOperator.inputSlope_line (L m) 1 v)
  obtain ⟨g,hg,hm⟩ := A.axis_multiplicity
  have hq : q=g := (Polynomial.map_injective ofRealHom ofRealHom.injective) (he.1.trans hg.symm)
  exact ⟨(congrArg (fun p : ℝ[X] => p.rootMultiplicity 0) hq).trans hm,he.2⟩

end MixedLoewner.PuiseuxSheets
