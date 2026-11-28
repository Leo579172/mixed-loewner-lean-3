import MixedLoewner.PhysicalPeriodicProfiles
import MixedLoewner.PeriodicChainAssembly
import MixedLoewner.PeriodPairGerms

/-! Returning from the displaced winding of the angular differential chain
to the ordinary winding of the original homogeneous mixed field when it
is nonzero on the unit circle. -/
noncomputable section
open Complex Filter Set Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open Analytic

/-- Without zeros on the real trace, removing boundary roots contributes
zero to the change of argument from an upper parallel. -/
theorem PeriodPair.real_winding {F G : ℝ→ℝ} (B : PeriodPair F G) {k : ℤ}
    (hw : B.Winds k) (hn : ∀ t∈Icc 0 (2*π), (F t:ℂ) + I*(G t:ℂ) ≠ 0) :
    angularWinding (fun t => (F t:ℂ) + I*(G t:ℂ)) k := by
  have tr (t : ℝ) : (F t:ℂ)+I*(G t:ℂ)=B.field (t:ℂ) := by
    rw [←B.realPart,←B.imagPart,mul_comm I,Complex.re_add_im]
  obtain ⟨v,lv,e⟩ := argument_after_removing_boundary_roots (f:=B.field) (g:=B.field)
    ∅ (fun _=>0) (by simp) B.regular (fun t ht => tr t ▸ hn t ht) (by simp) hw
  refine ⟨v,lv.cont,fun t ht => by simpa only [tr t] using lv.phase t ht,?_⟩
  simp at e
  linarith

theorem winding_mul {f g : ℝ→ℂ} {j k : ℤ} (h : angularWinding f j) (h' : angularWinding g k) :
    angularWinding (fun t=>f t*g t) (j+k) := by
  obtain ⟨u,cu,pu,eu⟩ := h
  obtain ⟨v,cv,pv,ev⟩ := h'
  have hp := (⟨cu,pu⟩ : Lift f u 0 _).mul (⟨cv,pv⟩ : Lift g v 0 _)
  refine ⟨_,hp.cont,hp.phase,?_⟩
  simp only [Int.cast_add]
  linarith

private theorem winding_of_ratio {f g : ℝ→ℂ} {k : ℤ}
    (cf : Continuous f) (cg : Continuous g)
    (ef : f (2*π)=f 0) (eg : g (2*π)=g 0)
    (hq : ∀ t∈Icc 0 (2*π), 0<(g t/f t).re) (hw : angularWinding f k) :
    angularWinding g k := by
  let q := fun t => g t/f t
  have fn (t) (ht : t∈Icc 0 (2*π)) : f t≠0 := by intro h; simpa [h] using hq t ht
  have qn (t) (ht : t∈Icc 0 (2*π)) : q t≠0 := by intro h; have := hq t ht; change 0<(q t).re at this; simp [h] at this
  have cq : ContinuousOn q (Icc 0 (2*π)) := cg.continuousOn.div cf.continuousOn fn
  have aq : ContinuousOn (fun t=>(q t).arg) (Icc 0 (2*π)) :=
    fun t ht => (Complex.continuousAt_arg (show q t ∈ Complex.slitPlane from Or.inl (hq t ht))).comp_continuousWithinAt (f:=q) (cq t ht)
  have h := winding_mul hw (show angularWinding q 0 from ⟨_,aq,
    fun t ht=>⟨qn t ht,(norm_mul_exp_arg_mul_I _).symm⟩,by simp [q,ef,eg]⟩)
  apply (angularWinding_congrOn (f:=fun t=>f t*q t) (g:=g) (fun t ht => by dsimp only [q]; field_simp [fn t ht]) k).mp
  simpa using h

/-- A positive, angle-dependent stretch of the imaginary coordinate, and
a sufficiently small real translation of the cut, have no effect on the
winding. Only regularity of the original pair on the circle is used. -/
theorem regular_weighted_pair_winding (F G K : ℝ→ℝ) (cF : Continuous F) (cG : Continuous G)
    (cK : Continuous K) (pF : Function.Periodic F (2*π)) (pG : Function.Periodic G (2*π))
    (pK : Function.Periodic K (2*π)) (hK : ∀ t, 0<K t)
    (hn : ∀t, (F t:ℂ)+I*(K t:ℝ)*(G t:ℝ)≠0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (B : PeriodPair (fun t=>F (t+s)) (fun t=>G (t+s))) (k : ℤ),
      B.Winds k → angularWinding (fun t=>(F t:ℂ)+I*(K t:ℝ)*(G t:ℝ)) k := by
  let A := fun t=>(F t:ℂ)+I*(G t:ℂ)
  let C := fun t=>(F t:ℂ)+I*(K t:ℝ)*(G t:ℝ)
  have cn (t : ℝ) : F t≠0 ∨ G t≠0 := by
    by_contra! hh; obtain ⟨h₁,h₂⟩ := hh; simpa [h₁,h₂] using hn t
  have an (t : ℝ) : A t≠0 := by
    intro h
    have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
    simp [A] at hr hi
    exact (cn t).elim (· hr) (· hi)
  have hp (t : ℝ) : 0<(C t/A t).re := by
    rw [Complex.div_re,←add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr (an t))
    simp [A,C,Complex.mul_re,Complex.mul_im]
    rcases cn t with h | h
    · nlinarith [sq_pos_of_ne_zero h,mul_nonneg (hK t).le (sq_nonneg (G t))]
    · nlinarith [sq_nonneg (F t),mul_pos (hK t) (sq_pos_of_ne_zero h)]
  have ca : Continuous A := by dsimp [A]; fun_prop
  have cc : Continuous C := by dsimp [C]; fun_prop
  have hclose : ∀ᶠ s : ℝ in 𝓝 0, ∀ t∈Icc 0 (2*π), 0<(C t/A (t+s)).re := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have cf : Continuous (fun p : ℝ×ℝ => C p.2/A (p.2+p.1)) :=
      (cc.comp continuous_snd).div (ca.comp (continuous_snd.add continuous_fst)) (fun p => an _)
    apply (continuous_re.comp cf).continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hp t
  filter_upwards [hclose.filter_mono nhdsWithin_le_nhds] with s hs B k hw
  have wa : angularWinding (fun t=>A (t+s)) k := B.real_winding hw (fun t _=>an _)
  have pa : Function.Periodic A (2*π) := fun x=>by simp [A,pF x,pG x]
  have pc : Function.Periodic C (2*π) := fun x=>by simp [C,pF x,pG x,pK x]
  exact winding_of_ratio (ca.comp (continuous_id.add continuous_const)) cc
    (by simpa [add_comm (2*π) s] using pa s) (by simpa using pc 0) hs wa

end MixedLoewner.Crossings

namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic Crossings

theorem angle_eq_circle (t : ℝ) : angle t = circleMap 0 1 t := by
  apply Complex.ext <;> simp [angle,circleMap_zero,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

/-- A nonvanishing top pair cannot have an input zero of order greater
than the order of its upper differential operator. -/
theorem input_order_le {n : ℕ} {p q : Row} {f : ℝ→ℝ}
    (T : GlobalChainFunctions n p q f) (t : ℝ) (hn : T.F 0 t≠0 ∨ T.F 1 t≠0) :
    (scalarData f t).1 ≤ n+1 := by
  classical
  by_cases e : Nonempty (ScalarJet f t)
  · obtain ⟨J⟩ := e
    rw [J.data]
    change J.order ≤ n+1
    by_contra! h
    have zero (d : ℕ) (hd : d≤n+1) (row : Row) : applyRow d row f t=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have a := J.hasOrder_jet.1.1 (d-j) (by omega)
      simp only [TaylorToeplitz.jet,div_eq_zero_iff] at a
      rw [a.resolve_right (by positivity),mul_zero]
    exact hn.elim (fun h₀=>h₀ (T.first ▸ zero _ le_rfl p)) (fun h₁=>h₁ (T.second ▸ zero _ (by omega) q))
  · simp only [scalarData,dif_neg e,Nat.zero_le]

/-- Subtract the principal symbol winding from the true top mixed field.
The assertion is uniform for all sufficiently small real choices of cut. -/
theorem physical_winding_from_chain (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (f : ℝ→ℝ)
    (T : PeriodicChainFunctions bs.length (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) f (2*π)) (H : ℂ→ℂ)
    (hH : ∀ t, H (angle t)/angularPrincipal (b::bs) (angle t)=
      (T.F 0 t:ℂ)+I*(angularKappa (b::bs) m t:ℝ)*(T.F 1 t:ℝ))
    (hn : ∀t, H (angle t) ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (B : PeriodPair (fun t=>T.F 0 (t+s)) (fun t=>T.F 1 (t+s))) (k : ℤ),
      B.Winds k → circleWinding H 1 (k-(b::bs).length) := by
  let l := b::bs
  let K := angularKappa l m
  have ck : Continuous K := continuous_iff_continuousAt.mpr (fun t=>(normalizedPolar_regular l hb m t).2 1 |>.continuousAt)
  have hc (j) (hj : j ≤ bs.length+1) : Continuous (T.F j) := continuous_iff_continuousAt.mpr (fun t=>(T.regular j hj t).continuousAt)
  have hp := regular_weighted_pair_winding (T.F 0) (T.F 1) K (hc _ (by omega)) (hc _ (by omega)) ck
    (T.perF _ (by omega)) (T.perF _ (by omega)) (physical_angular_rows_periodic l m).2.2
    (angularKappa_pos b bs hb m hm) (fun t=>by rw [←hH]; exact div_ne_zero (hn _) (angularPrincipal_ne _ hb _))
  have ha : angularWinding (fun t=>angularPrincipal l (angle t)) (-(l.length:ℤ)) := by
    simpa only [angle_eq_circle] using (angularPrincipal_winding l hb 1 zero_lt_one)
  filter_upwards [hp] with s hs B k hw
  have wa := winding_mul (hs B k hw) ha
  change angularWinding (fun t=>H (circleMap 0 1 t)) (k-(l.length:ℤ))
  apply (angularWinding_congrOn (f:=fun t=>((T.F 0 t:ℂ)+I*(K t:ℝ)*(T.F 1 t:ℝ))*angularPrincipal l (angle t))
    (fun t _=>by rw [←angle_eq_circle]; exact (eq_div_iff (angularPrincipal_ne _ hb _)).mp (hH t).symm) _).mp
  simpa [sub_eq_add_neg] using wa

end MixedLoewner.SlopeOperator
