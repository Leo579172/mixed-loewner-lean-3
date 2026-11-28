import MixedLoewner.PeriodicHolomorphic

/-! The winding of a displaced pair is independent of the holomorphic
representative. Compactness makes equality along one vertical displacement
simultaneous over the full period. -/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic

theorem angularWinding_congrOn {f g : ℝ→ℂ} (e : EqOn f g (Icc 0 (2*Real.pi))) (k : ℤ) :
    angularWinding f k ↔ angularWinding g k := by
  unfold angularWinding
  constructor
  · rintro ⟨a,ha,hp,he⟩; exact ⟨a,ha,fun x hx=>e hx ▸ hp x hx,he⟩
  · rintro ⟨a,ha,hp,he⟩; exact ⟨a,ha,fun x hx=>(e hx).symm ▸ hp x hx,he⟩

theorem eventually_eq_upper_parallel {H J : ℂ→ℂ}
    (h : ∀ t∈Icc 0 (2*Real.pi), H =ᶠ[𝓝 (t:ℂ)] J) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t∈Icc 0 (2*Real.pi), H ⟨t,s⟩=J ⟨t,s⟩ := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  let z := fun p : ℝ×ℝ => (⟨p.2,p.1⟩:ℂ)
  have hc : Continuous z := by dsimp [z]; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
  exact (hc.continuousAt (x:=(0,t))).tendsto.eventually (h t ht)

/-- A physical holomorphic angular expression with a prescribed trace has
the exact displaced winding of the abstractly constructed PeriodPair. -/
theorem PeriodPair.winds_iff_field {F G : ℝ→ℝ} (p : PeriodPair F G) {H : ℂ→ℂ}
    (hH : ∀t∈Icc 0 (2*Real.pi), AnalyticAt ℂ H (t:ℂ))
    (tr : ∀t∈Icc 0 (2*Real.pi), ∀ᶠ x : ℝ in 𝓝 t, H (x:ℂ)=F x+I*G x) (k : ℤ) :
    p.Winds k ↔ ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t=>H ⟨t,s⟩) k := by
  have near (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : p.field =ᶠ[𝓝 (t:ℂ)] H := by
    refine holomorphic_germ_ext (p.regular t ht) (hH t ht) ?_
    filter_upwards [tr t ht] with x hx
    rw [hx,←p.realPart,←p.imagPart,mul_comm I,Complex.re_add_im]
  apply Filter.eventually_congr
  filter_upwards [(eventually_eq_upper_parallel near).filter_mono nhdsWithin_le_nhds] with s hs
  exact angularWinding_congrOn (fun x hx=>hs x hx) k

theorem PeriodPair.winds_iff {F G : ℝ→ℝ} (p q : PeriodPair F G) (k : ℤ) : p.Winds k ↔ q.Winds k :=
  p.winds_iff_field q.regular (fun _ _=>Eventually.of_forall fun x=>by
    rw [←q.realPart,←q.imagPart,mul_comm I,Complex.re_add_im]) k

end MixedLoewner.Crossings
