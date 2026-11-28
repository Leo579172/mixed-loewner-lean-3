import MixedLoewner.TransverseNextJet

/-! An angular perturbation may first be transverse several Taylor orders
above the effective output. Intermediate terms can be nonzero and may vary
around the entire circle. At the selected ray they need only have the same
angular factor, with at least the leading multiplicity. -/
noncomputable section
open Complex Set Metric Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

/-- The degree e+j angular coefficient in the phase of the degree e contact. -/
def higherRayCoefficient (p : FormalMultilinearSeries ℝ ℂ ℂ) (e j : ℕ) (u : ℂ) : ℂ :=
  (initialAngular p (e+j)).eval u / u^(e+j) /
    angularLeading (initialAngular p e) e (slopeDirection u)

/-- A zero angular polynomial is allowed as an intermediate coefficient. -/
def retainsRayContact (p : FormalMultilinearSeries ℝ ℂ ℂ) (e j : ℕ) (u : ℂ) : Prop :=
  initialAngular p (e+j)=0 ∨
    (initialAngular p e).roots.count u ≤ (initialAngular p (e+j)).roots.count u

/-- Divide an angular polynomial by a specified power of the slope coordinate. -/
theorem slope_polynomial_contact_factor (Q : ℂ[X]) (k n : ℕ) {u : ℂ} (hu : ‖u‖=1)
    (ret : Q=0 ∨ n≤Q.roots.count u) (c : ℂ) :
    ∃ A : ℂ→ℂ, ContinuousAt A 0 ∧ ∀ x : ℂ,
      Q.eval (slopeDirection u x)/(slopeDirection u x)^k/c = x^n*A x := by
  by_cases hz : Q=0
  · exact ⟨0,continuousAt_const,by simp [hz]⟩
  have le := ret.resolve_left hz
  have hun : u≠0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one : 0<‖u‖)
  obtain ⟨V,va,_,factor⟩ := angular_chart_factor Q hz k (slopeDirection_analytic u)
    (slopeDirection_deriv_ne hu) (by simpa [slopeDirection_zero] using hun)
  refine ⟨fun x=>x^(Q.roots.count u-n)*V x/c,
    ((continuousAt_id.pow _).mul va.continuousAt).div_const _,?_⟩
  intro x
  rw [factor,slopeDirection_zero]
  rw [←mul_div_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le le]

/-- Split a full angular chart into the current homogeneous term and the next radial tail. -/
theorem chartOutput_radial_step (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0<p.radius)
    (e : ℕ) {u : ℂ} (hu : ‖u‖=1) (c : ℂ) :
    ∀ᶠ v : ℝ×ℝ in 𝓝 (0,0),
      let w := slopeDirection u (v.2:ℂ)
      chartOutput p e (slopeDirection u) c v.1 v.2 =
        (initialAngular p e).eval w/w^e/c+(v.1:ℂ)*chartOutput p (e+1) (slopeDirection u) c v.1 v.2 := by
  filter_upwards [((continuous_fst.continuousAt (x:=((0,0):ℝ×ℝ))).tendsto).eventually
    (analyticAngular_succ_split p hp e)] with v hv
  dsimp only
  unfold chartOutput
  rw [hv _ (slopeDirection_on_real hu v.2),add_div,add_div,pow_succ]
  ring

private theorem higher_ray_expansion (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0<p.radius)
    (e k : ℕ) {u : ℂ} (hu : ‖u‖=1) (hQ : initialAngular p e ≠ 0)
    (keep : ∀ j : ℕ, 0<j → j≤k → retainsRayContact p e j u) :
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    let n := (initialAngular p e).roots.count u
    ∃ A : ℝ×ℝ → ℂ, Tendsto A (𝓝 (0,0)) (𝓝 1) ∧
      ∀ᶠ v : ℝ×ℝ in 𝓝 (0,0), chartOutput p e (slopeDirection u) c v.1 v.2 =
        (v.2:ℂ)^n*A v + (v.1:ℂ)^(k+1)*chartOutput p (e+(k+1)) (slopeDirection u) c v.1 v.2 := by
  let h := slopeDirection u
  let c := angularLeading (initialAngular p e) e h
  let n := (initialAngular p e).roots.count u
  have xc : Tendsto (fun v : ℝ×ℝ => (v.2:ℂ)) (𝓝 (0,0)) (𝓝 0) := by
    simpa using (continuous_ofReal.comp continuous_snd).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
  induction k with
  | zero =>
    have hun : u≠0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one : 0<‖u‖)
    obtain ⟨a,ha,ha0,afac⟩ := angular_chart_factor _ hQ e (slopeDirection_analytic u)
      (slopeDirection_deriv_ne hu) (by simpa [h,slopeDirection_zero] using hun)
    have ca : c=a 0 := angularLeading_eq_of_factor ha.continuousAt afac
    have cn : c≠0 := ca ▸ ha0
    refine ⟨fun v=>(a (v.2:ℂ))/c,?_,?_⟩
    · simpa only [←ca,div_self cn] using (ha.continuousAt.tendsto.comp xc).div_const c
    · filter_upwards [chartOutput_radial_step p hp e hu c] with v hv
      simp only [afac,slopeDirection_zero,pow_one] at hv
      simpa only [mul_div_assoc,Nat.zero_add,pow_one] using hv
  | succ k ih =>
    obtain ⟨A,lim,split⟩ := ih (fun j hj hle => keep j hj (by omega))
    obtain ⟨P,cont,fac⟩ := slope_polynomial_contact_factor _ (e+(k+1)) n hu (keep (k+1) (by omega) le_rfl) c
    let T (v : ℝ×ℝ) := (v.1:ℂ)^(k+1)*P (v.2:ℂ)
    have rc : Tendsto (fun v : ℝ×ℝ => (v.1:ℂ)) (𝓝 (0,0)) (𝓝 0) := by
      simpa using (continuous_ofReal.comp continuous_fst).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
    have lT : Tendsto T (𝓝 (0,0)) (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero k),zero_mul,T] using (rc.pow (k+1)).mul (cont.tendsto.comp xc)
    refine ⟨fun v=>A v+T v,by simpa using lim.add lT,?_⟩
    filter_upwards [split,chartOutput_radial_step p hp (e+(k+1)) hu c] with v old step
    dsimp only at step
    rw [fac] at step
    rw [old,step]
    change _ = (v.2:ℂ)^n*(A v+T v)+_
    simp only [T,pow_succ (v.1:ℂ) (k+1),Nat.add_assoc]
    ring

/-- At projected zeros, a nonzero transverse residual in degree e+k+1
fixes the companion sign even after k contact-preserving coefficients. -/
theorem higher_transverse_crossing_sign {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : 0<p.radius) (e k : ℕ) (hQ : initialAngular p e ≠ 0) {u : ℂ} (hu : ‖u‖=1)
    (keep : ∀ j : ℕ, 0<j → j≤k → retainsRayContact p e j u)
    (ht : (higherRayCoefficient p e (k+1) u).im≠0) :
    let c := angularLeading (initialAngular p e) e (slopeDirection u)
    ∃ δ : ℝ, 0<δ ∧ ∀ ρ x : ℝ, 0<ρ → ρ<δ → |x|<δ →
      (chartOutput p e (slopeDirection u) c ρ x).re=0 →
      (0<(chartOutput p e (slopeDirection u) c ρ x).im ↔ 0<(higherRayCoefficient p e (k+1) u).im) := by
  let h := slopeDirection u
  let c := angularLeading (initialAngular p e) e h
  let n := (initialAngular p e).roots.count u
  let j := k+1
  let Ω := higherRayCoefficient p e j u
  let B (v : ℝ×ℝ) := chartOutput p (e+j) h c v.1 v.2
  obtain ⟨A,lim,exp⟩ := higher_ray_expansion p hp e k hu hQ keep
  have hun : u≠0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one : 0<‖u‖)
  have wlim : Tendsto (fun v : ℝ×ℝ => h (v.2:ℂ)) (𝓝 (0,0)) (𝓝 u) := by
    have lim' := ((slope_chart_continuous u).comp continuous_snd).continuousAt (x:=((0,0):ℝ×ℝ)) |>.tendsto
    simpa [h,slopeDirection_zero] using lim'
  have blim : Tendsto B (𝓝 (0,0)) (𝓝 Ω) :=
    ((angular_slope_joint p hp (e+j) hu).div (wlim.pow _) (pow_ne_zero _ hun)).div_const c
  let D (v : ℝ×ℝ) := (A v).re*(B v).im-(A v).im*(B v).re
  have ar := continuous_re.continuousAt.tendsto.comp lim
  have ai := continuous_im.continuousAt.tendsto.comp lim
  have br := continuous_re.continuousAt.tendsto.comp blim
  have bi := continuous_im.continuousAt.tendsto.comp blim
  have dl : Tendsto D (𝓝 (0,0)) (𝓝 Ω.im) := by simpa [D,Function.comp_def] using (ar.mul bi).sub (ai.mul br)
  have pos : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), 0<(A v).re := tendsto_const_nhds.eventually_lt ar (by simp)
  have sg : ∀ᶠ v in 𝓝 ((0,0):ℝ×ℝ), (0<D v ↔ 0<Ω.im) := by
    rcases lt_or_gt_of_ne ht with hn|hn
    · exact (dl.eventually_lt tendsto_const_nhds hn).mono fun _ hv => iff_of_false (not_lt.mpr hv.le) (not_lt.mpr hn.le)
    · exact (tendsto_const_nhds.eventually_lt dl hn).mono fun _ hv => iff_of_true hv hn
  obtain ⟨δ,hδ,bnd⟩ := Metric.eventually_nhds_iff.mp (pos.and (sg.and exp))
  refine ⟨δ,hδ,?_⟩
  intro ρ x hρ hρδ hx hz
  let v : ℝ×ℝ := (ρ,x)
  obtain ⟨pa,sd,eq⟩ := bnd (y:=v) (by simpa [v,Prod.dist_eq,Real.dist_eq,abs_of_pos hρ] using max_lt hρδ hx)
  change chartOutput p e h c ρ x = (x:ℂ)^n*A v + (ρ:ℂ)^j*B v at eq
  rw [eq] at hz ⊢
  simp only [←Complex.ofReal_pow,add_re,add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hz ⊢
  change 0 < x^n*(A v).im+ρ^j*(B v).im ↔ 0<Ω.im
  rw [←sd]
  have rel : (x^n*(A v).im+ρ^j*(B v).im)*(A v).re=ρ^j*D v := by
    dsimp only [D]; linear_combination (A v).im*hz
  exact (mul_pos_iff_of_pos_right pa).symm.trans (rel ▸ mul_pos_iff_of_pos_left (pow_pos hρ j))

/-- A finite list of angular Taylor polynomials determines the exact inward
root count at this ray, with arbitrary analytic higher-order terms. -/
theorem higher_transverse_charge_exact {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    (W : AngularPacketWindow (initialAngular p e)) {u : ℂ} (hu : u ∈ boundaryRoots (initialAngular p e))
    (k : ℕ) (keep : ∀ j : ℕ, 0<j → j≤k → retainsRayContact p e j u)
    (ht : (higherRayCoefficient p e (k+1) u).im≠0) :
    let n := (initialAngular p e).roots.count u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (n:ℤ)-2*(inwardAnalyticCount (analyticAngular p e ρ) u W.rad:ℤ) =
      Crossings.signedJump (decide (0<(higherRayCoefficient p e (k+1) u).im)) ((-1:ℝ)^n) 1 := by
  apply inward_charge_of_crossing_sign hp lower first hi W hu
  simpa only [decide_eq_true_eq] using
    (higher_transverse_crossing_sign hp.radius_pos e k (initialAngular_ne_zero first) (W.root_mem hu).2 keep ht)

end MixedLoewner.Analytic
