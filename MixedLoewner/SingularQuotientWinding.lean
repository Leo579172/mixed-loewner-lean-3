import MixedLoewner.LowDegreePeriodicProfiles
import MixedLoewner.AngularPrincipalParallel
import MixedLoewner.AxisScaling
import MixedLoewner.SeamedChainAssembly

/-! # Displaced winding of the actual low-degree quotient output

The top pair may vanish at real directions, and either of its components
may vanish identically. Its prescribed holomorphic continuation is divided
by the actual angular principal symbol. The latter contributes exactly
minus the operator order on upper parallels. -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open Analytic Crossings AngularSubresultant

private theorem mk_shift (t h s : ℝ) : (⟨t,h⟩:ℂ)+(s:ℂ)=⟨t+s,h⟩ := by
  apply Complex.ext <;> simp

private theorem parallel_period {H : ℂ→ℂ} (h : Function.Periodic H ((2*π:ℝ):ℂ)) (v : ℝ) :
    Function.Periodic (fun t : ℝ=>H ⟨t,v⟩) (2*π) := by
  intro t
  exact (congrArg H (mk_shift t v _).symm).trans (h _)

/-- Formula I3 for an arbitrary physical homogeneous Taylor diagonal with
its actual upper-parallel winding. No regularity of the real angular zeros
and no nontriviality assumption on any intermediate profile is required. -/
theorem singular_quotient_physical_winding (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi))
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ) (hn : applyRow (bs.length-m) D.terminal (angularInput P)≠0)
    (H : ℂ→ℂ) (hH : ∀ t : ℝ, AnalyticAt ℂ H (t:ℂ))
    (hper : Function.Periodic H ((2*π:ℝ):ℂ))
    (htrace : ∀ t : ℝ, H (t:ℂ)=mixed (b::bs) (inputDiagonal P) (angle t))
    (w : ℤ) (hw : ∀ᶠ h : ℝ in 𝓝[>] 0, angularWinding (fun t=>H ⟨t,h⟩) w) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ,
      (∀ t, t∈X ↔ t∈Ioo 0 (2*π) ∧ applyRow (bs.length-m) D.terminal (angularInput P) (t+s)=0) ∧
      ∑ t∈X, PeriodicDifferentialChain.credit m (scalarData (applyRow (bs.length-m) D.terminal (angularInput P)) (t+s)).1
        ≤ 2*(w+((b::bs).length:ℤ)) := by
  let l := b::bs
  let S := principalParallel l
  let K := angularKappa l m
  obtain ⟨T,hT⟩ := physical_quotient_periodic_profiles b bs hb m hm D P
  have hK (t : ℝ) : AnalyticAt ℝ K t := (normalizedPolar_regular l hb m t).2 1
  have hS (t : ℝ) : S (t:ℂ)≠0 := by simpa only [S,principalParallel_real] using angularPrincipal_ne l hb t
  have pS : Function.Periodic S ((2*π:ℝ):ℂ) := principalParallel_periodic l
  have sW := principalParallel_displaced l hb
  have seam := (T.relaxed_seams 0).filter_mono (nhdsWithin_mono _ (fun x hx=>ne_of_gt hx))
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, s<2*π := (eventually_lt_nhds two_pi_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [T.shifted_winding_bound_of_input hn,seam,self_mem_nhdsWithin,small] with s hbound hseam hs hsmall
  obtain ⟨B,k,X,hk,memX,eX⟩ := hbound
  let F := phaseTranslate (T.F 0) s
  let G := phaseTranslate (T.F 1) s
  let a := phaseTranslate K s
  let V (z : ℂ) := H (z+(s:ℂ))/S (z+(s:ℂ))
  have tr (t : ℝ) : V (t:ℂ)=(F t:ℂ)+I*((a*G) t:ℝ) := by
    simp only [V,←Complex.ofReal_add,htrace,S,principalParallel_real,F,G,a,phaseTranslate,Pi.mul_apply,Complex.ofReal_mul]
    simpa only [mul_assoc] using (hT (t+s)).2
  have perV : Function.Periodic V ((2*π:ℝ):ℂ) := by
    intro z; simp only [V,add_right_comm z,hper _,pS _]
  let Q : PeriodPair F (a*G) := {
    field := V
    regular := fun t _=>by
      have an : AnalyticAt ℂ (fun z=>H z/S z) ((t+s:ℝ):ℂ) := (hH _).div (principalParallel_analytic _ _) (hS _)
      exact an.comp_of_eq (f:=fun z : ℂ=>z+(s:ℂ)) (analyticAt_id.add analyticAt_const) (by simp)
    realPart := fun t=>by simp [tr]
    imagPart := fun t=>by simp [tr]
    closed := Eventually.of_forall fun h=>by simpa only [zero_add] using parallel_period perV h 0 }
  have seami (j : ℕ) (hj : j≤m+1) : phaseTranslate (T.F j) s=0 ∨
      (phaseTranslate (T.F j) s 0≠0 ∧ phaseTranslate (T.F j) s (2*π)≠0) := by
    rcases hseam j hj with e|e
    · exact Or.inl (funext fun x=>by simp [phaseTranslate,e])
    · right
      exact ⟨by simpa [phaseTranslate] using e,by
        change T.F j (2*π+s)≠0; rw [add_comm (2*π) s,T.perF j hj s]; exact e⟩
  have ha : AnalyticOnNhd ℝ a (Icc 0 (2*π)) := fun t _=>phaseTranslate_analytic (hK (t+s))
  have pos : ∀t∈Icc 0 (2*π), 0<a t := fun t _=>(hT (t+s)).1
  have qW := B.winding_scale_imag Q hk ((seami 0 (by omega)).imp_right And.left)
    (seami 1 (by omega)) ha pos
  have ew : k=w+(l.length:ℤ) := by
    obtain ⟨h,⟨hq,hp⟩,hh⟩ := ((qW.and sW).and hw).exists
    have hsp := (angularWinding_translate_iff hs hsmall (parallel_period pS h)).mpr hp
    have hhw := (angularWinding_translate_iff hs hsmall (parallel_period hper h)).mpr hh
    have prod := winding_mul hq hsp
    have he : EqOn (fun t : ℝ=>V ⟨t,h⟩*S ⟨t+s,h⟩) (fun t=>H ⟨t+s,h⟩) (Icc 0 (2*π)) := by
      rintro t ht
      have hz := (hsp.choose_spec.2.1 t ht).1
      simp only [V,mk_shift]; exact div_mul_cancel₀ _ hz
    have ej := winding_integer_unique ((angularWinding_congrOn he _).mp prod) hhw
    omega
  exact ⟨X,memX,ew ▸ eX⟩

end MixedLoewner.SlopeOperator
