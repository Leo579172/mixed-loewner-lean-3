import MixedLoewner.ArcCharges
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Order of a real sheet on a transverse slice

A local real order is unique even when its unit is specified only up to a
continuous germ. The factorization used below compares an arbitrary transverse
slice to a vertical slice through the same point.
-/

noncomputable section

open Filter Complex Set
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

private theorem le_of_unit_expansions {a : ℝ} {m n : ℕ} {V W : ℝ → ℝ}
    (hV : ContinuousAt V a) (hW : ContinuousAt W a) (hn : V a ≠ 0)
    (eqn : (fun y => (y-a)^m * V y) =ᶠ[𝓝 a] fun y => (y-a)^n * W y) :
    n ≤ m := by
  by_contra! hmn
  have pos : 0 < n - m := Nat.sub_pos_of_lt hmn
  have eq' : V =ᶠ[𝓝[>] a] fun y => (y-a)^(n-m)*W y := by
    filter_upwards [eqn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy hya
    apply mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr (ne_of_gt (show a<y from hya))))
    calc
      (y-a)^m * V y = (y-a)^n * W y := hy
      _ = (y-a)^m * ((y-a)^(n-m)*W y) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le]
  have z : Tendsto (fun y : ℝ => (y-a)^(n-m)*W y) (𝓝[>] a) (𝓝 0) := by
    simpa [zero_pow pos.ne'] using
      ((((continuousAt_id.sub continuousAt_const).pow (n-m)).mul hW :
        ContinuousAt (fun y : ℝ => (y-a)^(n-m)*W y) a).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi a)))
  exact hn (tendsto_nhds_unique_of_eventuallyEq
    (hV.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi a))) z eq')

/-- A continuous nonvanishing unit determines the vanishing order uniquely. -/
theorem RealOrderAt.unique {f : ℝ → ℝ} {m n : ℕ} {a : ℝ}
    (h : RealOrderAt f m a) (h' : RealOrderAt f n a) : m = n := by
  obtain ⟨V,hV,hV₀,eV⟩ := h
  obtain ⟨W,hW,hW₀,eW⟩ := h'
  exact le_antisymm (le_of_unit_expansions hW hV hW₀ (eW.symm.trans eV))
    (le_of_unit_expansions hV hW hV₀ (eV.symm.trans eW))

private theorem unit_nonzero {f V : ℝ → ℝ} {a : ℝ} {m : ℕ}
    (hf : RealOrderAt f m a) (hc : ContinuousAt V a)
    (he : f =ᶠ[𝓝 a] fun y => (y-a)^m * V y) : V a ≠ 0 := by
  obtain ⟨W,hW,hW₀,hw⟩ := hf
  have heq : V =ᶠ[𝓝[>] a] W := by
    filter_upwards [(he.symm.trans hw).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy hya
    exact mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr (ne_of_gt (show a<y from hya)))) hy
  exact (tendsto_nhds_unique_of_eventuallyEq
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi a)))
    (hW.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi a))) heq) ▸ hW₀

private theorem simple_factor {g : ℝ → ℝ} {c v : ℝ}
    (hg : g c = 0) (hd : HasDerivAt g v c) (hv : v ≠ 0) :
    ∃ L : ℝ → ℝ, ContinuousAt L c ∧ L c ≠ 0 ∧ ∀ x, g x = (x-c)*L x := by
  let L := Function.update (fun x => (g x-g c)/(x-c)) c v
  refine ⟨L,hd.continuousAt_div,by simpa [L] using hv,?_⟩
  intro x
  by_cases h : x=c
  · simp [h,hg]
  · simp [L,Function.update_of_ne h,hg]
    field_simp [sub_ne_zero.mpr h]

/-- The positive inverse of the ramification is a differentiable local
coordinate at every positive point. -/
private theorem unramify {x : ℝ → ℝ} {e : ℕ} {t a τ : ℝ} (he : 0<e) (ht : 0<t)
    (hx : x a=t^e) (dh : HasDerivAt x τ a) :
    ∃ q : ℝ→ℝ, q a=t ∧ HasDerivAt q (τ/((e:ℝ)*t^(e-1))) a ∧
      ∀ᶠ v in 𝓝 a, q v ^ e = x v := by
  let q := fun v => (x v)^((e:ℝ)⁻¹)
  have px : 0<x a := hx ▸ pow_pos ht _
  have eq : q a=t := by simpa [q,hx] using Real.pow_rpow_inv_natCast ht.le he.ne'
  have hq : DifferentiableAt ℝ q a := (dh.rpow_const (Or.inl px.ne')).differentiableAt
  have hpow : (fun v => q v^e) =ᶠ[𝓝 a] x := by
    filter_upwards [dh.continuousAt.eventually_ne (ne_of_gt px),
      dh.continuousAt.eventually_const_lt px] with v _ h
    exact Real.rpow_inv_natCast_pow (le_of_lt h) he.ne'
  have eqd := (hq.hasDerivAt.pow e).unique (dh.congr_of_eventuallyEq hpow)
  rw [eq] at eqd
  have denom : (e:ℝ)*t^(e-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (pow_ne_zero _ ht.ne')
  have D : deriv q a = τ/((e:ℝ)*t^(e-1)) :=
    (eq_div_iff denom).mpr (by simpa [mul_comm] using eqd)
  exact ⟨q,eq,D ▸ hq.hasDerivAt,hpow⟩

private theorem eventually_near_positive {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, p t) :
    ∀ᶠ t in 𝓝[>] 0, ∀ᶠ s in 𝓝 t, p s := by
  obtain ⟨r,hr,hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  exact ⟨r,hr,fun _ ht => mem_of_superset (isOpen_Ioo.mem_nhds ht) hp⟩

/-- At every sufficiently small regular slice the multiplicity of a real sheet
also equals its order on each oblique line transverse to that sheet. -/
theorem PreparedGerm.transverse_sheet_orders {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0)
    (i : Fin P.system.sheets.length) (hi : P.system.realSheet i) (τ : ℝ) :
    let g := fun u : ℝ => (P.system.sheets.get i (u:ℂ)).re
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      1 - τ * (deriv g t / ((P.e:ℝ)*t^(P.e-1))) ≠ 0 →
        RealOrderAt (fun v : ℝ => realInput F ⟨t^P.e+τ*(v-g t),v⟩)
          (P.system.identicalSheets i).card (g t) := by
  let a := P.system.sheets.get i
  let g := fun u : ℝ => (a (u:ℂ)).re
  let m := (P.system.identicalSheets i).card
  have ha : AnalyticAt ℂ a 0 := (P.system.convergent i).analyticAt
  have at0 : a 0 = 0 := P.through_origin _ (List.get_mem P.roots i)
  have htC : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ht2 := htC.prodMk_nhds (at0 ▸ ha.continuousAt.tendsto.comp htC)
  obtain ⟨V,anV,fac⟩ := P.extract_sheet i
  filter_upwards [ht2.eventually (eventually_eventually_nhds.mpr fac),
    ht2.eventually anV.eventually_analyticAt, htC.eventually ha.eventually_analyticAt,
    eventually_near_positive hi,P.slice_orders hreal,self_mem_nhdsWithin]
    with t fact an atreal realnear order pos
  intro transverse
  have ht : 0<t := pos
  have real0 : a (t:ℂ) = (g t:ℂ) := Complex.ext rfl (by simpa using realnear.self_of_nhds)
  let y := g t
  have Fvert : (fun v : ℝ => realInput F ⟨t^P.e,v⟩) =ᶠ[𝓝 y]
      fun v => (v-y)^m * (V ((t:ℂ),(v:ℂ))).re := by
    have lim : Tendsto (fun v : ℝ => ((t:ℂ),(v:ℂ))) (𝓝 y) (𝓝 ((t:ℂ),a (t:ℂ))) :=
      tendsto_const_nhds.prodMk_nhds (real0.symm ▸ (continuous_ofReal.continuousAt (x:=y)).tendsto)
    filter_upwards [lim.eventually fact] with v h
    change (F (((t^P.e:ℝ):ℂ),(v:ℂ))).re = _
    rw [ofReal_pow]
    change F ((t:ℂ)^P.e,(v:ℂ)) = ((v:ℂ)-a (t:ℂ))^m * V ((t:ℂ),(v:ℂ)) at h
    rw [h,real0,← ofReal_sub,← ofReal_pow,re_ofReal_mul]
  have Vc : ContinuousAt V ((t:ℂ),(y:ℂ)) := (real0 ▸ an.continuousAt)
  have vcarg : ContinuousAt (fun v : ℝ => ((t:ℂ),(v:ℂ))) y :=
    continuousAt_const.prodMk continuous_ofReal.continuousAt
  have Vreal : ContinuousAt (fun v : ℝ => (V ((t:ℂ),(v:ℂ))).re) y :=
    continuous_re.continuousAt.comp (Vc.comp (f := fun v : ℝ => ((t:ℂ),(v:ℂ))) vcarg)
  have nz : (V ((t:ℂ),(y:ℂ))).re ≠ 0 := unit_nonzero (order i hi) Vreal Fvert
  let x := fun v : ℝ => t^P.e+τ*(v-y)
  have xy : x y=t^P.e := by simp [x]
  have xd : HasDerivAt x τ y := by
    simpa [x] using (((hasDerivAt_id y).sub_const y).const_mul τ).const_add (t^P.e)
  obtain ⟨q,qy,dq,qpow⟩ := unramify P.positive ht xy xd
  have gd : DifferentiableAt ℝ g t := by
    exact ((reCLM.analyticAt _).comp ((atreal.restrictScalars (𝕜:=ℝ)).comp
      (ofRealCLM.analyticAt _))).differentiableAt
  let ψ := fun v : ℝ => v - g (q v)
  have dcomp := gd.hasDerivAt.comp_of_eq y dq qy.symm
  have dψ : HasDerivAt ψ (1-deriv g t * (τ/((P.e:ℝ)*t^(P.e-1)))) y :=
    (hasDerivAt_id y).sub dcomp
  have ψ0 : ψ y=0 := by simp [ψ,qy,y]
  obtain ⟨L,hL,Ln,Lfac⟩ := simple_factor ψ0 dψ (by
    convert transverse using 1; ring)
  let C := fun v : ℝ => ((q v:ℂ),(v:ℂ))
  have Ct : ContinuousAt C y :=
    (continuous_ofReal.continuousAt.comp dq.continuousAt).prodMk continuous_ofReal.continuousAt
  have Cy : C y=((t:ℂ),(y:ℂ)) := by simp [C,qy]
  have Cg : C y=((t:ℂ),a (t:ℂ)) := by rw [Cy,real0]
  refine ⟨fun v => L v^m*(V (C v)).re, (hL.pow m).mul
    (continuous_re.continuousAt.comp ((Cy.symm ▸ Vc).comp Ct)), ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ Ln) (Cy.symm ▸ nz)
  · filter_upwards [(Cg ▸ Ct.tendsto).eventually fact, qpow,
      (qy ▸ dq.continuousAt.tendsto).eventually realnear] with v hf hv hr
    have hvreal : a (q v:ℂ) = (g (q v):ℂ) := Complex.ext rfl (by simpa using hr)
    change F ((q v:ℂ)^P.e,(v:ℂ)) =
      ((v:ℂ)-a (q v:ℂ))^m * V (C v) at hf
    change (F ((x v:ℂ),(v:ℂ))).re = (v-y)^m * (L v^m*(V (C v)).re)
    rw [← hv, ofReal_pow,hf,hvreal,← ofReal_sub,← ofReal_pow,re_ofReal_mul]
    change ψ v^m * _ = _
    rw [Lfac v,mul_pow,mul_assoc]

end MixedLoewner.PuiseuxSheets
