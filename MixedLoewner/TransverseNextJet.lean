import MixedLoewner.MatchedSlope
import MixedLoewner.PhysicalCrossings

/-! # Inward roots at a transverse next Taylor coefficient

The imaginary part of the first higher coefficient, in the phase of the
leading contact, determines the companion sign at every nearby real crossing.
No assumption on separation, simplicity or reality of the projected roots is
needed. -/
noncomputable section
open Complex Set Metric Filter Polynomial MixedLoewner.Crossings
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

/-- Divide the angular series by one additional radial power after removing
its first term. The identity holds simultaneously along the unit circle. -/
theorem analyticAngular_succ_split (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0<p.radius) (e : ℕ) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ w : ℂ, ‖w‖=1 →
      analyticAngular p e ρ w = (initialAngular p e).eval w + (ρ:ℂ)/w * analyticAngular p (e+1) ρ w := by
  filter_upwards [angular_normal_majorant p hp e (S:=1) (by norm_num : (0:ℝ)<1)] with ρ h
  intro w hw
  obtain ⟨g,hg,hb⟩ := h
  have hs := Summable.of_norm_bounded g hg (fun k=>hb k w hw.ge hw.le)
  rw [analyticAngular, hs.tsum_eq_zero_add]
  congr 1
  · simp [angularTerm,initialAngular,angularInitial]
  · rw [analyticAngular,←tsum_mul_left]
    apply tsum_congr
    intro k
    let coef (i : ℕ) := (coordinatePolynomial i (diagonalCoefficients (p i))).eval (w^2)
    change ((ρ:ℂ)/w)^(k+1)*coef (e+(k+1))=_*(_^k*coef (e+1+k))
    rw [show e+(k+1)=e+1+k by omega,pow_succ]
    ring

theorem slope_chart_continuous (u : ℂ) : Continuous (fun t : ℝ => slopeDirection u t) := by
  simp only [slopeDirection_cartesian]
  fun_prop (disch := first | positivity | intro t; exact (Real.sqrt_pos.2 (by positivity)).ne')

theorem angular_slope_joint (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0<p.radius)
    (e : ℕ) {u : ℂ} (hu : ‖u‖=1) :
    Tendsto (fun v : ℝ×ℝ => analyticAngular p e v.1 (slopeDirection u v.2)) (𝓝 (0,0))
      (𝓝 ((initialAngular p e).eval u)) := by
  let H (v : ℝ×ℝ) := slopeDirection u v.2
  have Hc : Continuous H := (slope_chart_continuous u).comp continuous_snd
  have H0 : H (0,0)=u := by simp [H,slopeDirection_zero]
  have hc : Tendsto (fun v => (initialAngular p e).eval (H v)) (𝓝 (0,0))
      (𝓝 ((initialAngular p e).eval u)) := H0 ▸ ((initialAngular p e).continuous.comp Hc).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hr := (continuous_fst.continuousAt (x:=((0,0):ℝ×ℝ))).tendsto.eventually
    (analyticAngular_uniform p hp e (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1) (half_pos he))
  filter_upwards [hr,Metric.tendsto_nhds.mp hc (ε/2) (half_pos he)] with v hv hq
  have hn : ‖H v‖=1 := slopeDirection_on_real hu _
  exact (dist_triangle _ ((initialAngular p e).eval (H v)) _).trans_lt
    (by change dist (analyticAngular p e v.1 (H v)) _ + dist _ _ < ε; have := hv (H v) hn.ge hn.le; simp only [dist_eq_norm] at *; linarith)

/-- The next radial Taylor coefficient in the phase of the leading angular
contact. Transversality means the imaginary part is nonzero. -/
def nextRayCoefficient (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (u : ℂ) : ℂ :=
  (initialAngular p (e+1)).eval u / u^(e+1) /
    angularLeading (initialAngular p e) e (slopeDirection u)

private theorem transverse_crossing_sign {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : 0<p.radius) (e : ℕ) (hQ : initialAngular p e ≠ 0) {u : ℂ} (hu : ‖u‖=1)
    (ht : (nextRayCoefficient p e u).im≠0) :
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    ∃ δ : ℝ, 0<δ ∧ ∀ ρ x : ℝ, 0<ρ → ρ<δ → |x|<δ →
      (chartOutput p e (slopeDirection u) c ρ x).re=0 →
      (0<(chartOutput p e (slopeDirection u) c ρ x).im ↔ 0<(nextRayCoefficient p e u).im) := by
  let h := slopeDirection u
  let Q := initialAngular p e
  let c := angularLeading Q e h
  have hun := norm_pos_iff.mp (hu.symm ▸ zero_lt_one : 0<‖u‖)
  have h0 : h 0=u := slopeDirection_zero _
  obtain ⟨a,ha,ha0,afac⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) (by simpa [h,slopeDirection_zero] using hun)
  have ca : c=a 0 := angularLeading_eq_of_factor ha.continuousAt afac
  have cn : c≠0 := ca ▸ ha0
  let w (v : ℝ×ℝ) := h v.2
  let A (v : ℝ×ℝ) := a (v.2:ℂ) / c
  let B (v : ℝ×ℝ) := analyticAngular p (e+1) v.1 (w v) / (w v)^(e+1) / c
  let Ω := nextRayCoefficient p e u
  have wc : Continuous w := (slope_chart_continuous u).comp continuous_snd
  have w0 : w (0,0)=u := by simp [w,h,slopeDirection_zero]
  have hb : Tendsto B (𝓝 (0,0)) (𝓝 Ω) := by
    have hw : Tendsto w (𝓝 (0,0)) (𝓝 u) := w0 ▸ wc.continuousAt
    exact ((angular_slope_joint p hp (e+1) hu).div (hw.pow _) (pow_ne_zero _ hun)).div_const c
  have ac : Tendsto A (𝓝 (0,0)) (𝓝 1) := by
    have xc : Tendsto (fun v : ℝ×ℝ => (v.2:ℂ)) (𝓝 (0,0)) (𝓝 0) := by
      simpa using (continuous_ofReal.comp continuous_snd).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
    simpa only [←ca,div_self cn] using (ha.continuousAt.tendsto.comp xc).div_const c
  let det (v : ℝ×ℝ) := (A v).re*(B v).im-(A v).im*(B v).re
  have ar := continuous_re.continuousAt.tendsto.comp ac
  have ai := continuous_im.continuousAt.tendsto.comp ac
  have br := continuous_re.continuousAt.tendsto.comp hb
  have bi := continuous_im.continuousAt.tendsto.comp hb
  have dt : Tendsto det (𝓝 (0,0)) (𝓝 Ω.im) := by simpa [det,Function.comp_def] using (ar.mul bi).sub (ai.mul br)
  have positive : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), 0<(A v).re := tendsto_const_nhds.eventually_lt ar (by simp)
  have sign : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), (0<det v ↔ 0<Ω.im) := by
    rcases lt_or_gt_of_ne ht with hn|hn
    · exact (dt.eventually_lt tendsto_const_nhds hn).mono fun _ h => iff_of_false (not_lt.mpr h.le) (not_lt.mpr hn.le)
    · exact (tendsto_const_nhds.eventually_lt dt hn).mono fun _ h => iff_of_true h hn
  have split := (continuous_fst.continuousAt (x:=((0,0):ℝ×ℝ))).tendsto.eventually (analyticAngular_succ_split p hp e)
  obtain ⟨δ,hδ,hbnd⟩ := Metric.eventually_nhds_iff.mp (positive.and (sign.and split))
  refine ⟨δ,hδ,?_⟩
  intro ρ x hρ hρs hxs hr
  let v : ℝ×ℝ := (ρ,x)
  obtain ⟨pa,sg,ss⟩ := hbnd (y:=v) (by simpa [v,Prod.dist_eq,Real.dist_eq,abs_of_pos hρ] using max_lt hρs hxs)
  have ww : w v≠0 := norm_pos_iff.mp (by rw [show ‖w v‖=1 from slopeDirection_on_real hu x]; norm_num)
  let m := Q.roots.count (h 0)
  have eq : chartOutput p e h c ρ x=(x:ℂ)^m*A v+(ρ:ℂ)*B v := by
    have ha' := afac (x:ℂ)
    change Q.eval (w v)/(w v)^e = (x:ℂ)^m*a x at ha'
    change analyticAngular p e ρ (w v)/(w v)^e/c=_
    rw [ss (w v) (slopeDirection_on_real hu x),add_div,add_div,ha']
    simp only [A,B,v,pow_succ]
    ring
  change (chartOutput p e h c ρ x).re=0 at hr
  rw [eq] at hr ⊢
  simp only [←Complex.ofReal_pow,add_re,add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hr ⊢
  change (0 < x^m * (A v).im + ρ*(B v).im ↔ 0<Ω.im)
  rw [←sg]
  have identity : (x^m * (A v).im + ρ*(B v).im)*(A v).re=ρ*det v := by
    dsimp only [det]; linear_combination (A v).im * hr
  exact (mul_pos_iff_of_pos_right pa).symm.trans
    (identity ▸ mul_pos_iff_of_pos_left hρ)

/-- Near the zero of the limiting angular polynomial, each fixed nonzero
real chart coordinate eventually has the sign of its leading monomial. -/
private theorem endpoint_signs {p : FormalMultilinearSeries ℝ ℂ ℂ} (hp : 0<p.radius) (e : ℕ)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1) :
    let m := (initialAngular p e).roots.count u
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    ∃ η : ℝ, 0<η ∧ ∀ x : ℝ, x≠0 → |x|<η → ∀ᶠ ρ : ℝ in 𝓝 0,
      (0<(chartOutput p e (slopeDirection u) c ρ x).re ↔ 0<x^m) := by
  let h := slopeDirection u
  let Q := initialAngular p e
  let c := angularLeading Q e h
  let m := Q.roots.count u
  have hun : u≠0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  obtain ⟨a,ha,ha0,fac⟩ := angular_chart_factor Q hQ e (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) (by simpa [h,slopeDirection_zero] using hun)
  have ca : c=a 0 := angularLeading_eq_of_factor ha.continuousAt fac
  have cn : c≠0 := ca ▸ ha0
  have ac : Tendsto (fun x : ℝ=>(a x/c).re) (𝓝 0) (𝓝 1) := by
    have xc : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by simpa using continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
    have tr : Tendsto (fun x : ℝ=>a x/c) (𝓝 0) (𝓝 (a 0/c)) := (ha.continuousAt.tendsto.comp xc).div_const c
    rw [←ca,div_self cn] at tr
    exact continuous_re.continuousAt.tendsto.comp tr
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp (tendsto_const_nhds.eventually_lt ac zero_lt_one)
  refine ⟨η,hη,?_⟩
  intro x xn small
  let w := h (x:ℂ)
  have wn : ‖w‖=1 := slopeDirection_on_real hu x
  have lim : Tendsto (fun ρ => analyticAngular p e ρ w) (𝓝 0) (𝓝 (Q.eval w)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [analyticAngular_uniform p hp e (S:=1) (s:=1) zero_lt_one zero_le_one hε] with ρ hρ
    exact hρ w wn.ge wn.le
  have reLim : Tendsto (fun ρ => (chartOutput p e h c ρ x).re) (𝓝 0) (𝓝 (x^m*(a x/c).re)) := by
    have fact := fac (x:ℂ)
    have he : (Q.eval w/w^e/c).re=x^m*(a x/c).re := by
      change Q.eval w/w^e=(x:ℂ)^(Q.roots.count (h 0))*a x at fact
      rw [fact,show h 0=u from slopeDirection_zero u,mul_div_assoc]
      change ((x:ℂ)^m*(a x/c)).re=_
      simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [←he]
    exact continuous_re.continuousAt.tendsto.comp ((lim.div_const _).div_const _)
  have ap : 0<(a x/c).re := hh (y:=x) (by simpa [Real.dist_eq] using small)
  rcases lt_or_gt_of_ne (pow_ne_zero m xn) with hn|hn
  · exact (reLim.eventually_lt tendsto_const_nhds (mul_neg_of_neg_of_pos hn ap)).mono fun _ hh =>
      iff_of_false (not_lt.mpr hh.le) (not_lt.mpr hn.le)
  · exact (tendsto_const_nhds.eventually_lt reLim (mul_pos hn ap)).mono fun _ hh => iff_of_true hh hn

private theorem left_endpoint_positive {r : ℝ} (hr : 0<r) (m : ℕ) :
    0<(-r)^m ↔ 0<(-1:ℝ)^m := by
  conv_lhs => rw [show -r=(-1:ℝ)*r by ring,mul_pow]
  exact mul_pos_iff_of_pos_right (pow_pos hr m)

private theorem signedJump_congr_endpoints (s : Bool) {a b c d : ℝ}
    (ha : (0<a ↔ 0<c)) (hb : (0<b ↔ 0<d)) : signedJump s a b=signedJump s c d := by
  simp only [signedJump,ha,hb]

set_option maxHeartbeats 800000 in
/-- The exact charge at a packet of arbitrary order whose companion has a
fixed sign at the real zeros of the physical projection. -/
theorem inward_charge_of_crossing_sign {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e)) (s : Bool)
    (hs : let c := angularLeading (initialAngular p e) e (slopeDirection u)
          ∃ δ : ℝ, 0<δ ∧ ∀ ρ x : ℝ, 0<ρ → ρ<δ → |x|<δ →
            (chartOutput p e (slopeDirection u) c ρ x).re=0 →
            (0<(chartOutput p e (slopeDirection u) c ρ x).im ↔ s=true)) :
    let m := (initialAngular p e).roots.count u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (m:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ)
      = signedJump s ((-1:ℝ)^m) 1 := by
  let H (x : ℝ) := slopeDirection u x
  let c := angularLeading (initialAngular p e) e (slopeDirection u)
  let G (ρ x : ℝ) := f ((ρ:ℂ)*H x)/(ρ:ℂ)^e/c
  have hun := (W.root_mem hu).2
  obtain ⟨δ,hδ,hsg⟩ := hs
  obtain ⟨η,hη,hsides⟩ := endpoint_signs hp.radius_pos e (initialAngular_ne_zero first) hun
  let m := (initialAngular p e).roots.count u
  obtain ⟨_,r,rfl,_,hr,hrr,packet⟩ := matched_slope_charge_with_coefficient hp lower first hi W hu (lt_min hδ hη)
  obtain ⟨hrδ,hrη⟩ := lt_min_iff.mp hrr
  have lside := hsides (-r) (neg_ne_zero.mpr hr.ne') (by simpa [abs_of_pos hr] using hrη)
  have rside := hsides r hr.ne' (by simpa [abs_of_pos hr] using hrη)
  obtain ⟨R,hR,hf⟩ := Metric.eventually_nhds_iff.mp hp.analyticAt.eventually_analyticAt
  filter_upwards [packet,chartOutput_real hp lower (slopeDirection_on_real hun) c,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
    lside.filter_mono nhdsWithin_le_nhds,rside.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0<ρ)] with ρ hpkt heq hρδ hρR hleft hright hρ
  obtain ⟨ends,_,S,sites,charges⟩ := hpkt
  have phys (x : ℝ) : f ((ρ:ℂ)*u*((1/Real.sqrt (1+x^2):ℝ):ℂ)*(1+(x:ℂ)*I))/(ρ:ℂ)^e/c = G ρ x := by
    simp only [G,H,slopeDirection_cartesian,mul_assoc]
  let g (x : ℝ) := f ((ρ:ℂ)*u*((1/Real.sqrt (1+x^2):ℝ):ℂ)*(1+(x:ℂ)*I))/(ρ:ℂ)^e/c
  change ∀ x : ℝ, |x|=r → (g x).re≠0 at ends
  change ∀ x : ℝ, x∈S ↔ x∈Ioo (-r) r ∧ (g x).re=0 at sites
  change ∑ x∈S, crossingCharge g x = _ at charges
  have geq : g=G ρ := funext phys
  rw [geq] at ends sites charges
  change 0<ρ at hρ
  have cont : Continuous (G ρ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have zn : ‖(ρ:ℂ)*H x‖=ρ := by rw [norm_mul,show ‖H x‖=1 from slopeDirection_on_real hun x,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    have fc := (hf (y:=(ρ:ℂ)*H x) (by rw [dist_zero_right,zn]; exact hρR)).continuousAt
    have mapc : ContinuousAt (fun t : ℝ=>(ρ:ℂ)*H t) x := (continuous_const.mul (slope_chart_continuous u)).continuousAt
    have compc : ContinuousAt (fun t : ℝ=>f ((ρ:ℂ)*H t)) x := fc.comp (f:=fun t : ℝ => (ρ:ℂ)*H t) mapc
    exact (compc.div_const _).div_const _
  have sig (x : ℝ) (hx : x∈S) : (0<(G ρ x).im ↔ s=true) := by
    obtain ⟨int,hx0⟩ := (sites x).mp hx
    have xr : |x|<δ := (abs_lt.mpr int).trans hrδ
    have eq : chartOutput p e (slopeDirection u) c ρ x=G ρ x := heq x
    have hz : (chartOutput p e (slopeDirection u) c ρ x).re=0 := by rw [eq]; exact hx0
    have gg := hsg ρ x hρ hρδ xr hz
    change (0<(chartOutput p e (slopeDirection u) c ρ x).im ↔ _) at gg
    rw [eq] at gg
    exact gg
  have jump := constant_companion_charge (G ρ) S (by linarith : -r≤r) cont.continuousOn
    (ends _ (by simp [abs_of_pos hr])) (ends _ (abs_of_pos hr)) sites s sig
  rw [charges] at jump
  have mapG (x : ℝ) : chartOutput p e (slopeDirection u) c ρ x = G ρ x := heq x
  have tr (x : ℝ) : (0<(G ρ x).re ↔ 0<(chartOutput p e (slopeDirection u) c ρ x).re) := by rw [mapG x]
  have lf := ((tr (-r)).trans hleft).trans (left_endpoint_positive hr m)
  have rt := (tr r).trans hright
  exact jump.trans (signedJump_congr_endpoints s lf (rt.trans (iff_of_true (pow_pos hr m) (by norm_num))))
  
/-- Fixed companion sign forces half of the roots, rounded down, on either side. -/
theorem inward_bound_of_crossing_sign {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e)) (s : Bool)
    (hs : let c := angularLeading (initialAngular p e) e (slopeDirection u)
          ∃ δ : ℝ, 0<δ ∧ ∀ ρ x : ℝ, 0<ρ → ρ<δ → |x|<δ →
            (chartOutput p e (slopeDirection u) c ρ x).re=0 →
            (0<(chartOutput p e (slopeDirection u) c ρ x).im ↔ s=true)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ((initialAngular p e).roots.count u : ℤ)-1 ≤
      2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) ∧
      2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) ≤ ((initialAngular p e).roots.count u:ℤ)+1 := by
  filter_upwards [inward_charge_of_crossing_sign hp lower first hi W hu s hs] with ρ jump
  unfold signedJump at jump
  split at jump <;> split at jump <;> split at jump <;> omega

/-- A transverse next Taylor coefficient gives the signed correction
explicitly, including its sign when the contact multiplicity is odd. -/
theorem transverse_next_charge_exact {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    (ht : (nextRayCoefficient p e u).im≠0) :
    let m := (initialAngular p e).roots.count u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (m:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ)
        = signedJump (decide (0<(nextRayCoefficient p e u).im)) ((-1:ℝ)^m) 1 := by
  apply inward_charge_of_crossing_sign hp lower first hi W hu
  simpa only [decide_eq_true_eq] using
    (transverse_crossing_sign hp.radius_pos e (initialAngular_ne_zero first) (W.root_mem hu).2 ht)

/-- At a boundary root of arbitrary multiplicity, transversality of the next
output jet forces at least half of the descendants rounded down into the disk.
The signed correction is at most one in absolute value. -/
theorem transverse_next_inward_bound {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    (ht : (nextRayCoefficient p e u).im≠0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ((initialAngular p e).roots.count u : ℤ)-1 ≤
      2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) ∧
      2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) ≤ ((initialAngular p e).roots.count u:ℤ)+1 := by
  have h := transverse_next_charge_exact hp lower first hi W hu ht
  filter_upwards [h] with ρ jump
  unfold signedJump at jump
  split at jump <;> split at jump <;> split at jump <;> omega

end MixedLoewner.Analytic
