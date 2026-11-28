import MixedLoewner.TransverseTangentRecovery

/-! # A radial lower bound one degree above the leading order

At a real next-ray coefficient, a weighted real arc cancels the first two
Taylor contributions on one of the two rays. A uniform lower bound of order
e+1 prevents this cancellation and forces every high tangent to be transverse.
-/

noncomputable section
open Set Filter Real Complex Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

set_option maxHeartbeats 650000 in
/-- On the arc with radius s^n and slope v*s the normalized field has
a genuine limit equal to the evaluation of the first two weighted terms. -/
theorem next_jet_weighted_arc_limit {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u) (v : ℝ) :
    let n := (initialAngular p e).roots.count u
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    Tendsto (fun s : ℝ => f ((s^n:ℝ)*slopeDirection u ((v*s:ℝ):ℂ)) / ((s^n:ℝ):ℂ)^(e+1))
      (𝓝[>] 0) (𝓝 (c*((v:ℂ)^n+nextRayCoefficient p e u))) := by
  let Q := initialAngular p e
  let n := Q.roots.count u
  let h := slopeDirection u
  let c := angularLeading Q e h
  let ρ (s : ℝ) := s^n
  let w (s : ℝ) := h ((v*s:ℝ):ℂ)
  have hun : u≠0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  obtain ⟨a,ha,ha0,fac⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) (by simpa [h,slopeDirection_zero] using hun)
  have ca : c=a 0 := angularLeading_eq_of_factor ha.continuousAt fac
  have cn : c≠0 := ca ▸ ha0
  have hn : n≠0 := ne_of_gt hm
  have ρ0 : ρ 0=0 := by simp [ρ,hn]
  have rc : Continuous ρ := continuous_id.pow n
  have rlim : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [ρ0] using (rc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0<s)
    exact pow_pos hs n
  have rt : Tendsto ρ (𝓝[>] 0) (𝓝 0) := rlim.mono_right nhdsWithin_le_nhds
  have xt : Tendsto (fun s : ℝ => v*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds (f:=fun s:ℝ=>v*s)
  have wt : Tendsto w (𝓝[>] 0) (𝓝 u) := by
    have hh := (slope_chart_continuous u).continuousAt (x:=0)
    simpa only [w,h,Function.comp_def,Complex.ofReal_zero,slopeDirection_zero] using hh.tendsto.comp xt
  have wn (s : ℝ) : ‖w s‖=1 := slopeDirection_on_real hu _
  have an : Tendsto (fun s : ℝ => a ((v*s:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (a 0)) := by
    have xtc := continuous_ofReal.continuousAt.tendsto.comp xt
    simpa only [ofReal_zero, Function.comp_def] using ha.continuousAt.tendsto.comp xtc
  have jlim := angular_slope_joint p hp.radius_pos (e+1) hu
  have jt : Tendsto (fun s : ℝ => (ρ s,v*s)) (𝓝[>] 0) (𝓝 (0,0)) := rt.prodMk_nhds xt
  have tail : Tendsto (fun s : ℝ => analyticAngular p (e+1) (ρ s) (w s)/(w s)^(e+1))
      (𝓝[>] 0) (𝓝 ((initialAngular p (e+1)).eval u /u^(e+1))) :=
    (jlim.comp jt).div (wt.pow _) (pow_ne_zero _ hun)
  have lim := ((an.const_mul ((v:ℂ)^n)).add tail)
  have consteq : (v:ℂ)^n*a 0 + (initialAngular p (e+1)).eval u/u^(e+1) =
      c*((v:ℂ)^n+nextRayCoefficient p e u) := by
    change _ = c*((v:ℂ)^n+((initialAngular p (e+1)).eval u/u^(e+1))/c)
    rw [←ca]
    field_simp [cn,hun]; ring
  rw [consteq] at lim
  apply lim.congr'
  filter_upwards [rlim.eventually (analyticAngular_on_unit hp lo),
    rt.eventually (analyticAngular_succ_split p hp.radius_pos e),
    (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s)] with s phys split hs
  have rr : (ρ s:ℂ)≠0 := ofReal_ne_zero.mpr (pow_pos hs n).ne'
  have ww : w s≠0 := norm_pos_iff.mp ((wn s).symm ▸ zero_lt_one)
  have physEq := phys (w s) (wn s)
  have splitEq := split (w s) (wn s)
  have xeq : ((v*s:ℝ):ℂ)^n=(v:ℂ)^n*(ρ s:ℂ) := by simp [ρ,ofReal_mul,mul_pow]
  have facEq : Q.eval (w s)/(w s)^e = (v:ℂ)^n*(ρ s:ℂ)*a ((v*s:ℝ):ℂ) := by
    have qs := fac ((v*s:ℝ):ℂ)
    change Q.eval (w s)/(w s)^e = ((v*s:ℝ):ℂ)^(Q.roots.count (h 0))*a ((v*s:ℝ):ℂ) at qs
    rw [show h 0=u from slopeDirection_zero u] at qs
    exact qs.trans (congrArg (fun x : ℂ => x*a ((v*s:ℝ):ℂ)) xeq)
  have frel : f (ρ s*w s) = (ρ s:ℂ)^e*(Q.eval (w s)/(w s)^e)+
      (ρ s:ℂ)^(e+1)*(analyticAngular p (e+1) (ρ s) (w s)/(w s)^(e+1)) := by
    have eq := physEq.symm.trans splitEq
    change (w s^e/(ρ s:ℂ)^e)*f (ρ s*w s) =
      Q.eval (w s)+(ρ s:ℂ)/w s*analyticAngular p (e+1) (ρ s) (w s) at eq
    field_simp [ww,rr] at eq ⊢
    linear_combination (w s)^e * eq
  rw [facEq] at frel
  change (v:ℂ)^n*a ((v*s:ℝ):ℂ) + analyticAngular p (e+1) (ρ s) (w s)/(w s)^(e+1) =
    f (ρ s*w s)/(ρ s:ℂ)^(e+1)
  rw [frel]
  field_simp [rr,ww]
  ring

/-- A nonpositive real normalized next coefficient admits a real
weighted arc with output smaller than radius to the (e+1)-st power. -/
theorem no_next_order_lower_on_cancelling_ray {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u)
    (real : (nextRayCoefficient p e u).im=0) (sgn : (nextRayCoefficient p e u).re≤0)
    {C : ℝ} (hC : 0<C) (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^(e+1)≤‖f z‖) : False := by
  let n := (initialAngular p e).roots.count u
  let A := nextRayCoefficient p e u
  let v : ℝ := (-A.re)^((n:ℝ)⁻¹)
  have root : v^n= -A.re := Real.rpow_inv_natCast_pow (by linarith) (ne_of_gt hm)
  have cancel : (v:ℂ)^n+A=0 := by
    rw [←ofReal_pow,root]
    apply Complex.ext <;> simp [A,real]
  let r (s : ℝ) := s^n
  let w (s : ℝ) := slopeDirection u ((v*s:ℝ):ℂ)
  let z (s : ℝ) := (r s:ℂ)*w s
  have wn (s : ℝ) : ‖w s‖=1 := slopeDirection_on_real hu _
  have normZ (s : ℝ) (hs : 0<s) : ‖z s‖=r s := by
    simp [z,wn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<r s from pow_pos hs n)]
  have zlim : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have rr : Tendsto r (𝓝 0) (𝓝 0) := by
      have continuousR : Continuous r := continuous_id.pow n
      have zn : (0:ℝ)^n=0 := zero_pow (show n≠0 from ne_of_gt hm)
      simpa only [r,zn] using (continuousR.continuousAt (x:=0)).tendsto
    apply (rr.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0<s)
    exact (normZ s hs).symm
  have arc := next_jet_weighted_arc_limit hp lo hQ hu hm v
  change Tendsto (fun s : ℝ => f (z s) / (r s:ℂ)^(e+1)) (𝓝[>] 0) (𝓝 (_*((v:ℂ)^n+A))) at arc
  rw [cancel,mul_zero] at arc
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖f (z s) / (r s:ℂ)^(e+1)‖ < C := by
    exact arc.norm.eventually_lt tendsto_const_nhds (by simpa using hC)
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  obtain ⟨s,hs,big,tiny⟩ := (pos.and ((zlim.eventually lower).and small)).exists
  have rr : 0<r s := pow_pos hs n
  rw [normZ s hs] at big
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rr,div_lt_iff₀ (pow_pos rr _)] at tiny
  exact (not_lt_of_ge big) tiny

/-- A leading boundary root and its antipode cannot both have a real
transverse next coefficient at an isolated zero with radial lower exponent e+1. -/
theorem transverse_of_next_order_lower {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u)
    (same : (initialAngular p e).roots.count (-u)=(initialAngular p e).roots.count u)
    {C : ℝ} (hC : 0<C) (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^(e+1)≤‖f z‖) :
    (nextRayCoefficient p e u).im≠0 := by
  intro real
  by_cases sgn : (nextRayCoefficient p e u).re≤0
  · exact no_next_order_lower_on_cancelling_ray hp lo hQ hu hm real sgn hC lower
  · have opposite := nextRayCoefficient_antipode p e hu hQ same
    have neg : (nextRayCoefficient p e (-u)).re≤0 := by rw [opposite,Complex.neg_re]; linarith
    exact no_next_order_lower_on_cancelling_ray hp lo hQ (by simpa using hu) (same ▸ hm)
      (by rw [opposite,Complex.neg_im,real,neg_zero]) neg hC lower

private theorem growth_transverse_on_tangent {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) {C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^(e+1)≤‖mixed l (asComplex u) z‖)
    (t : ℝ) (hhi : l.length<(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0) :
    (nextRayCoefficient (outputTaylor p l) e (angle t)).im≠0 := by
  obtain ⟨_,lo,first⟩ := effectiveDegree_output_order he
  have eq : e+l.length-l.length=e := by omega
  change (∃ z : ℂ, outputTaylor p l (e+l.length-l.length) (fun _=>z)≠0) at first
  rw [eq] at first
  let q := outputTaylor p l
  have hq : HasFPowerSeriesAt (mixed l (asComplex u)) q 0 :=
    mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) l
  have zero (j : ℕ) (hj : j<e) (z : ℂ) : q j (fun _=>z)=0 := lo j (eq.symm ▸ hj) z
  have nq : initialAngular q e≠0 := initialAngular_ne_zero (p:=q) (e:=e) first
  have data := antipodal_output_contact l hb e he t hhi.le
  have plus := (data (angle t) (Or.inl rfl)).1
  have minus := (data (-angle t) (Or.inr rfl)).1
  have npos : 0<(initialAngular q e).roots.count (angle t) := by rw [plus]; exact Nat.sub_pos_of_lt hhi
  exact transverse_of_next_order_lower (p:=q) (u:=angle t) (e:=e) hq zero nq (angle_norm t)
    npos (minus.trans plus.symm) hC lower


/-- Universal mixed bound when the growth exponent is at most one above
the order of the first nonzero homogeneous output. -/
theorem mixed_bound_of_one_order_growth {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^(e+1)≤‖mixed (b::bs) (asComplex u) z‖) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_transverse_high_tangents hp b bs hb e he hi
  intro t _ high
  exact growth_transverse_on_tangent hp (b::bs) hb e he hC lower t
    ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt high)

end MixedLoewner.Analytic
