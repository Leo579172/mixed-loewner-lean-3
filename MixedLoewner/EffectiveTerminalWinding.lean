import MixedLoewner.SingularQuotientWinding
import MixedLoewner.TerminalAngularOrder
import MixedLoewner.AllDegreeHomogeneousTransfer

/-! # The winding estimate at the actual terminal input

This is the positive quotient-chain half of the low-degree homogeneous
argument. The remaining relative Rolle step compares its terminal zero
credit with that of the original homogeneous input.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator AngularSubresultant Crossings
open private effective_output_data lower_credit from MixedLoewner.EffectiveMultiplicityBound

/-- A nonzero homogeneous diagonal cannot vanish in every angular direction. -/
theorem homogeneous_diagonal_angle_nonzero {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℂ)
    (hn : ∃ z, P (fun _=>z)≠0) : ∃ t, P (fun _=>angle t)≠0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := hn
  have sm := P.map_smul_univ (fun _=>‖z‖) (fun _=>angle z.arg)
  rw [h z.arg,smul_zero] at sm
  have polar : ‖z‖ • angle z.arg=z := by
    rw [Complex.real_smul,angle_eq_circle]
    simpa [circleMap_zero] using norm_mul_exp_arg_mul_I z
  simp only [polar] at sm
  exact hz sm

/-- Effectiveness forces the terminal quotient-chain input to be nonzero. -/
theorem effective_terminal_ne_zero {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi))
    (he : EffectiveDegree p (b::bs) (m+(b::bs).length)) :
    applyRow (bs.length-m) D.terminal (angularInput (p (m+(b::bs).length)))≠0 := by
  intro hz
  obtain ⟨T,hT⟩ := physical_quotient_periodic_profiles b bs hb m hm D (p (m+(b::bs).length))
  have z0 : T.F 0=0 := by rw [T.first,hz]; funext t; simp [applyRow]
  have z1 : T.F 1=0 := by rw [T.second,hz]; funext t; simp [applyRow]
  obtain ⟨t,ht⟩ := homogeneous_diagonal_angle_nonzero (outputTaylor p (b::bs) m)
    (effective_output_data he).2
  have out : mixed (b::bs) (inputDiagonal (p (m+(b::bs).length))) (angle t)=0 := by
    have e := (hT t).2
    rw [z0,z1] at e
    simp only [Pi.zero_apply,ofReal_zero,mul_zero,zero_add] at e
    exact (div_eq_zero_iff.mp e).resolve_right (angularPrincipal_ne (b::bs) hb t)
  apply ht
  rw [angle_eq_circle, ←effectiveAngleExtension_real, effectiveAngleExtension_mixed]
  exact out

/-- The terminal weighted zero credit is bounded by twice the actual upper
winding plus twice the original operator order. -/
theorem effective_terminal_multiplicity_bound {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (helow : e<bs.length)
    (D : PrefixFactorization (bs.length-e) e (normalizedPolarRows (b::bs) e).1
      (angularCompanion (b::bs) e) (2*Real.pi))
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) :
    let f := applyRow (bs.length-e) D.terminal (angularInput (p (e+(b::bs).length)))
    let w := (enclosed (initialAngular (outputTaylor p (b::bs)) e) 1:ℤ)-e
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ X : Finset ℝ,
      (∀ t, t∈X ↔ t∈Ioo 0 (2*π) ∧ f (t+s)=0) ∧
      ∑ t∈X, tangentCredit (e+1) (scalarData f (t+s)).1 ≤ 2*(w+((b::bs).length:ℤ)) := by
  let l := b::bs
  let q := outputTaylor p l
  let w : ℤ := (enclosed (initialAngular q e) 1:ℤ)-e
  have hf := (effective_output_data (p:=p) (l:=l) (e:=e) he).2
  have uw := effectiveAngleExtension_winding (p:=q) (e:=e) hf
  have fn := effective_terminal_ne_zero b bs hb e helow D he
  have aw := singular_quotient_physical_winding b bs hb e helow D (p (e+l.length)) fn
    (effectiveAngleExtension q e) (fun t=>effectiveAngleExtension_analytic q e (t:ℂ))
    (effectiveAngleExtension_periodic q e) (effectiveAngleExtension_mixed p l e) w uw
  filter_upwards [aw] with s hs
  obtain ⟨X,mem,bound⟩ := hs
  exact ⟨X,mem,(Finset.sum_le_sum (fun t _ => lower_credit e
    ((scalarData (applyRow (bs.length-e) D.terminal (angularInput (p (e+l.length)))) (t+s)).1))).trans bound⟩

end MixedLoewner.Analytic
