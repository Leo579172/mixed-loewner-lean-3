import MixedLoewner.OneOrderGrowth

/-! # Fractional radial growth and the order of a cancelling arc

Along a real analytic arc the vanishing order is integral. Cancellation of
the limiting weighted jet therefore gains one full power of the arc parameter,
or one over the angular contact multiplicity in the radial variable. -/
noncomputable section
open Set Filter Real Complex Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

/-- A one-sided vanishing limit forces an analytic factorization with one
additional power of the parameter, on a full real neighborhood. -/
theorem analytic_arc_factor_of_normalized_limit {F : ℝ → ℂ} (hF : AnalyticAt ℝ F 0)
    (N : ℕ) (lim : Tendsto (fun s : ℝ => F s/(s:ℂ)^N) (𝓝[>] 0) (𝓝 0)) :
    ∃ g : ℝ → ℂ, AnalyticAt ℝ g 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ), F s=(s:ℂ)^(N+1)*g s := by
  have ord : ((N+1:ℕ) : ENat) ≤ hF.order := by
    by_cases top : hF.order=⊤
    · simp [top]
    let m := hF.order.toNat
    have ordm : hF.order=(m:ENat) := (ENat.coe_toNat top).symm
    rw [ordm, ENat.coe_le_coe]
    by_contra! small
    have le : m≤N := by omega
    obtain ⟨g,hg,gn,fac⟩ := hF.order_eq_nat_iff.mp ordm
    have st : Tendsto (fun s : ℝ => (s:ℂ)^(N-m)) (𝓝[>] 0) (𝓝 ((0:ℂ)^(N-m))) := by
      simpa only [Complex.ofReal_zero] using
        (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.pow (N-m) |>.mono_left nhdsWithin_le_nhds
    have out : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have product := lim.mul st
      rw [zero_mul] at product
      apply product.congr'
      filter_upwards [fac.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs (sp : 0<s)
      have sn : (s:ℂ)≠0 := ofReal_ne_zero.mpr sp.ne'
      simp only [sub_zero,Complex.real_smul,Complex.ofReal_pow] at hs
      rw [hs]
      have exp : (s:ℂ)^N=(s:ℂ)^m*(s:ℂ)^(N-m) := by rw [←pow_add]; congr 1; omega
      rw [exp]
      field_simp
      ring
    exact gn (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) out)
  obtain ⟨g,hg,fac⟩ := hF.natCast_le_order_iff.mp ord
  exact ⟨g,hg,by simpa only [sub_zero,Complex.real_smul,Complex.ofReal_pow] using fac⟩

/-- The factorization gives little-o of every strictly smaller real power. -/
theorem norm_div_rpow_of_arc_factor {F g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0)
    (N : ℕ) (fac : ∀ᶠ s in 𝓝 (0:ℝ), F s=(s:ℂ)^N*g s)
    {L : ℝ} (hl : L<(N:ℝ)) :
    Tendsto (fun s : ℝ => ‖F s‖/s^L) (𝓝[>] 0) (𝓝 0) := by
  have p : 0<(N:ℝ)-L := sub_pos.mpr hl
  have st : Tendsto (fun s : ℝ => s^((N:ℝ)-L)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow p.ne'] using
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).rpow_const (Or.inr p.le)
        |>.mono_left nhdsWithin_le_nhds
  have path := st.mul (hg.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at path
  apply path.congr'
  filter_upwards [fac.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs (sp : 0<s)
  rw [hs,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,
    Real.rpow_sub sp,Real.rpow_natCast]
  ring

/-- A cancelling next jet gives a concrete analytic arc with contact order
at least n(e+1)+1 and exact radial norm s^n for positive parameters. -/
theorem exists_fractional_cancelling_arc {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u)
    (real : (nextRayCoefficient p e u).im=0) (sgn : (nextRayCoefficient p e u).re≤0) :
    let n := (initialAngular p e).roots.count u
    ∃ z : ℝ → ℂ, AnalyticAt ℝ z 0 ∧ z 0=0 ∧ (∀ s : ℝ, 0<s → ‖z s‖=s^n) ∧
      ∃ g : ℝ → ℂ, AnalyticAt ℝ g 0 ∧
        ∀ᶠ s in 𝓝 (0:ℝ), f (z s)=(s:ℂ)^(n*(e+1)+1)*g s := by
  let n := (initialAngular p e).roots.count u
  let A := nextRayCoefficient p e u
  let v : ℝ := (-A.re)^((n:ℝ)⁻¹)
  have root : v^n= -A.re := Real.rpow_inv_natCast_pow (by linarith) (ne_of_gt hm)
  have cancel : (v:ℂ)^n+A=0 := by
    rw [←ofReal_pow,root]
    apply Complex.ext <;> simp [A,real]
  let w (s : ℝ) := slopeDirection u ((v*s:ℝ):ℂ)
  let z (s : ℝ) := (s:ℂ)^n*w s
  have input : AnalyticAt ℝ (fun s : ℝ => ((v*s:ℝ):ℂ)) 0 :=
    (ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  have wa : AnalyticAt ℝ w 0 :=
    ((slopeDirection_analytic u).restrictScalars (𝕜:=ℝ)).comp_of_eq input (by simp)
  have za : AnalyticAt ℝ z 0 := ((ofRealCLM.analyticAt _).pow n).mul wa
  have z0 : z 0=0 := by simp [z,show n≠0 from hm.ne']
  have arc := next_jet_weighted_arc_limit hp lo hQ hu hm v
  change Tendsto (fun s : ℝ => f (((s^n:ℝ):ℂ)*w s) / ((s^n:ℝ):ℂ)^(e+1))
    (𝓝[>] 0) (𝓝 (_*((v:ℂ)^n+A))) at arc
  rw [cancel,mul_zero] at arc
  have lim : Tendsto (fun s : ℝ => f (z s)/(s:ℂ)^(n*(e+1))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [z,ofReal_pow,pow_mul] using arc
  refine ⟨z,za,z0,?_,analytic_arc_factor_of_normalized_limit (hp.analyticAt.comp_of_eq za z0) _ lim⟩
  intro s sp
  change ‖(s:ℂ)^n*w s‖=s^n
  rw [norm_mul,show ‖w s‖=1 from slopeDirection_on_real hu _,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]

/-- A positive radial lower bound with exponent below e+1+1/n excludes
a real next coefficient on a cancelling oriented ray. -/
theorem no_fractional_lower_on_cancelling_ray {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u)
    (real : (nextRayCoefficient p e u).im=0) (sgn : (nextRayCoefficient p e u).re≤0)
    {L C : ℝ} (hC : 0<C) (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖f z‖) :
    (e:ℝ)+1+1/((initialAngular p e).roots.count u:ℝ) ≤ L := by
  let n := (initialAngular p e).roots.count u
  obtain ⟨z,za,z0,normz,g,ga,fac⟩ := exists_fractional_cancelling_arc hp lo hQ hu hm real sgn
  by_contra! short
  have nh : 0<(n:ℝ) := by exact_mod_cast hm
  have exp : 0<((n*(e+1)+1:ℕ):ℝ)-(n:ℝ)*L := by
    change L < (e:ℝ)+1+1/(n:ℝ) at short
    have h := mul_lt_mul_of_pos_left short nh
    field_simp at h
    push_cast
    nlinarith
  have small := norm_div_rpow_of_arc_factor ga (n*(e+1)+1) fac (sub_pos.mp exp)
  have zlim : Tendsto z (𝓝[>] 0) (𝓝 0) := z0 ▸ za.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have positive : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  obtain ⟨s,sp,hs,tiny⟩ := (positive.and ((zlim.eventually lower).and
    (small.eventually_lt tendsto_const_nhds hC))).exists
  rw [normz s sp] at hs
  change C*(s^n)^L≤‖f (z s)‖ at hs
  rw [← Real.rpow_natCast s n,←Real.rpow_mul sp.le] at hs
  exact (not_lt_of_ge hs) ((div_lt_iff₀ (Real.rpow_pos_of_pos sp ((n:ℝ)*L))).mp tiny)

/-- A real next coefficient on either ray forces every radial lower
exponent to be at least e+1+1/n. -/
theorem fractional_threshold_of_real_next {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lo : ∀ j<e, ∀ z : ℂ, p j (fun _=>z)=0)
    (hQ : initialAngular p e≠0) {u : ℂ} (hu : ‖u‖=1)
    (hm : 0<(initialAngular p e).roots.count u)
    (same : (initialAngular p e).roots.count (-u)=(initialAngular p e).roots.count u)
    (real : (nextRayCoefficient p e u).im=0) {L C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖f z‖) :
    (e:ℝ)+1+1/((initialAngular p e).roots.count u:ℝ)≤L := by
  by_cases sgn : (nextRayCoefficient p e u).re≤0
  · exact no_fractional_lower_on_cancelling_ray hp lo hQ hu hm real sgn hC lower
  · have opposite := nextRayCoefficient_antipode p e hu hQ same
    have neg : (nextRayCoefficient p e (-u)).re≤0 := by rw [opposite,Complex.neg_re]; linarith
    have bound := no_fractional_lower_on_cancelling_ray hp lo hQ (by simpa using hu) (same ▸ hm)
      (by rw [opposite,Complex.neg_im,real,neg_zero]) neg hC lower
    rwa [same] at bound

/-- The real slope polynomial has degree at most the degree of its
homogeneous input. In particular an output contact n=m-d is at most e. -/
theorem natDegree_inputSlope_le {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (u : ℂ) : (inputSlope P u).natDegree ≤ M := by
  classical
  have aux (xs : List (ℝ × ℕ × ℕ)) (bounded : ∀ a∈xs, a.2.2≤M) :
      ((xs.map (fun a => C a.1 * X^a.2.2)).sum : ℝ[X]).natDegree≤M := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      apply (natDegree_add_le _ _).trans
      exact max_le ((natDegree_C_mul_X_pow_le _ _).trans (bounded a (List.mem_cons_self)))
        (ih (fun x hx => bounded x (List.mem_cons_of_mem a hx)))
  apply aux
  intro a ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  exact (Finset.card_le_univ (Finset.univ \ s)).trans (by simp)

private theorem fractional_tangent_threshold {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (l : List ℂ) (hb : ∀ v∈l, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p l (e+l.length)) {L C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖mixed l (asComplex u) z‖)
    (t : ℝ) (hhi : l.length<(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0)
    (real : (nextRayCoefficient (outputTaylor p l) e (angle t)).im=0) :
    (e:ℝ)+1+1/(((inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0-l.length:ℕ):ℝ)≤L := by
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
  have bound := fractional_threshold_of_real_next hq zero nq (angle_norm t) npos
    (minus.trans plus.symm) real hC lower
  change (e:ℝ)+1+1/((initialAngular q e).roots.count (angle t):ℝ)≤L at bound
  rwa [plus] at bound

/-- The mixed index bound holds provided the radial lower exponent is
strictly below the cancellation threshold of every high tangent. -/
theorem mixed_bound_of_contact_fractional_growth {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {L C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖mixed (b::bs) (asComplex u) z‖)
    (size : ∀ t : ℝ, let m := (inputSlope (p (e+(b::bs).length)) (angle t)).rootMultiplicity 0
      angularInput (p (e+(b::bs).length)) t=0 → 2*(b::bs).length<m →
      L<(e:ℝ)+1+1/((m-(b::bs).length:ℕ):ℝ)) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_transverse_high_tangents hp b bs hb e he hi
  intro t zero high real
  exact (not_le_of_gt (size t zero high)) (fractional_tangent_threshold hp (b::bs) hb e he hC lower t
    ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt high) real)

/-- A germ with lower exponent strictly below e+1+1/e satisfies the
mixed index bound at every operator order. -/
theorem mixed_bound_of_fractional_growth {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {L C : ℝ} (hC : 0<C)
    (lower : ∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖mixed (b::bs) (asComplex u) z‖)
    (size : L<(e:ℝ)+1+1/(e:ℝ)) :
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex u)) k ∧ -((b::bs).length:ℤ)≤k := by
  apply mixed_bound_of_contact_fractional_growth hp b bs hb e he hi hC lower
  intro t
  let S := inputSlope (p (e+(b::bs).length)) (angle t)
  let m := S.rootMultiplicity 0
  dsimp only
  intro _ high
  change 2*(b::bs).length<m at high
  have mmax : m≤e+(b::bs).length := by
    change S.rootMultiplicity 0≤_
    rw [←count_roots]
    exact ((Multiset.count_le_card 0 S.roots).trans S.card_roots').trans (natDegree_inputSlope_le _ _)
  have pos : 0<m-(b::bs).length := by omega
  have le : m-(b::bs).length≤e := by omega
  exact size.trans_le (add_le_add_left (one_div_le_one_div_of_le (by exact_mod_cast pos)
    (by exact_mod_cast le)) _)

/-- A violation fixes one deficient tangent before choosing any lower
exponent. Its output contact n=m-d forces L≥e+1+1/n for every germ lower
bound C‖z‖^L with a positive constant. -/
theorem bad_index_forces_fractional_growth {u : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hp : HasFPowerSeriesAt u p 0) (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (hi : IsolatedZero (mixed (b::bs) (asComplex u))) {k : ℤ}
    (hk : HasLocalIndex (mixed (b::bs) (asComplex u)) k) (bad : k < -((b::bs).length:ℤ)) :
    let l := b::bs
    let q := outputTaylor p l
    ∃ t : ℝ, let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
      angularInput (p (e+l.length)) t=0 ∧ (nextRayCoefficient q e (angle t)).im=0 ∧
      (∃ a : ℕ, 2*l.length+a<m ∧ ∀ W : AngularPacketWindow (initialAngular q e),
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, pairedInwardMass q e ρ W.rad t=a) ∧
      ∀ L C : ℝ, 0<C → (∀ᶠ z : ℂ in 𝓝 0, C*‖z‖^L≤‖mixed l (asComplex u) z‖) →
        (e:ℝ)+1+1/((m-l.length:ℕ):ℝ)≤L := by
  let l := b::bs
  have ord := (index_bounds_by_effective_degree hp he hi hk).1
  have hm : bs.length≤e := by
    simp only [List.length_cons,Nat.add_sub_cancel] at ord bad
    omega
  obtain ⟨t,zero,a,low,stable⟩ := exists_unrecovered_tangent_of_bad_index hp b bs hb e hm he hi hk bad
  let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
  change 2*l.length+a<m at low
  have hhi : l.length<m := by omega
  have real : (nextRayCoefficient (outputTaylor p l) e (angle t)).im=0 := by
    by_contra transverse
    obtain ⟨W,_⟩ := exists_packetWindow (initialAngular (outputTaylor p l) e) (by norm_num : (0:ℝ)<1)
    obtain ⟨ρ,count,st⟩ := ((paired_mass_eq_of_transverse_next hp l hb e he hi t hhi transverse W).and
      (stable W)).exists
    change pairedInwardMass (outputTaylor p l) e ρ W.rad t=m-l.length at count
    rw [st] at count
    omega
  exact ⟨t,zero,real,⟨a,low,stable⟩,fun _ _ positive lower =>
    fractional_tangent_threshold hp l hb e he positive lower t hhi real⟩

end MixedLoewner.Analytic
