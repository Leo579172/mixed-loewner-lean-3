import MixedLoewner.TerminalQuotientChain
import MixedLoewner.PhysicalPeriodicProfiles

/-! # Periodic profiles of the low-degree quotient chain

The input to the complete positive chain is the actual terminal operator
applied to the homogeneous input. Its first pair is still exactly the
normalized physical mixed output (Section 15 of the paper).
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

theorem quotient_polar_profiles (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi))
    (f : ℝ → ℝ) (hf : ∀ t, AnalyticAt ℝ f t)
    (pf : Function.Periodic f (2*Real.pi)) :
    ∃ T : PeriodicChainFunctions m D.higher D.lower
      (applyRow (bs.length-m) D.terminal f) (2*Real.pi),
      ∀ t, polarApply (b::bs) m (fun s => (f s:ℂ)) t / angularPrincipal (b::bs) (angle t) =
        (T.F 0 t:ℂ)+I*(angularKappa (b::bs) m t:ℝ)*(T.F 1 t:ℝ) := by
  let l := b::bs
  let R := normalizedPolarRows l m
  let Q := angularCompanion l m
  let K := angularKappa l m
  have hs : bs.length-m+m=bs.length := Nat.sub_add_cancel hm.le
  have hg (t : ℝ) := applyRow_regular (bs.length-m) (D.terminalRegular t) (hf t)
  have pg := applyRow_periodic (bs.length-m) D.terminalPeriodic pf
  obtain ⟨T⟩ := periodic_chain_functions D.quotientChain D.higherHead D.lowerHead
    D.higherRegular D.lowerRegular D.lowerBound hg D.higherPeriodic D.lowerPeriodic pg
  have pad : R.2 = scale K (delay Q) := by
    funext j x
    cases j with
    | zero =>
      change (normalizedPolarRows l m).2 0 x = K x * 0
      rw [(normalizedPolar_head l hb m).2]
      simp
    | succ j =>
      change R.2 (j+1) x = K x*(R.2 (j+1) x/K x)
      have hx : K x≠0 := (angularKappa_pos_all_degrees b bs hb m x).ne'
      field_simp [hx]
  have htop : T.F 0=applyRow l.length R.1 f := by
    rw [T.first,←D.higherAction f hf,hs]
    rfl
  have hnext : T.F 1=applyRow bs.length Q f := by
    rw [T.second,←D.lowerAction f hf,hs]
  refine ⟨T,fun t => ?_⟩
  obtain ⟨re,im⟩ := normalizedPolar_action l m (hf t)
  rw [htop,hnext]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,add_zero] using re.symm
  · change applyRow l.length R.2 f t = _ at im
    rw [pad,applyRow_scale,show l.length=bs.length+1 by rfl,applyRow_delay,Pi.mul_apply] at im
    simpa only [Complex.add_im,Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero] using im.symm

theorem physical_quotient_periodic_profiles (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m<bs.length)
    (D : PrefixFactorization (bs.length-m) m (normalizedPolarRows (b::bs) m).1
      (angularCompanion (b::bs) m) (2*Real.pi))
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ) :
    ∃ T : PeriodicChainFunctions m D.higher D.lower
        (applyRow (bs.length-m) D.terminal (angularInput P)) (2*Real.pi),
      ∀ t, 0 < angularKappa (b::bs) m t ∧
        mixed (b::bs) (inputDiagonal P) (angle t) / angularPrincipal (b::bs) (angle t) =
          (T.F 0 t:ℂ)+I*(angularKappa (b::bs) m t:ℝ)*(T.F 1 t:ℝ) := by
  have hf (t : ℝ) : AnalyticAt ℝ (angularInput P) t :=
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic t)
  have pf : Function.Periodic (angularInput P) (2*Real.pi) := by
    intro x
    simp [angularInput,angle,Real.cos_add_two_pi,Real.sin_add_two_pi]
  obtain ⟨T,h⟩ := quotient_polar_profiles b bs hb m hm D _ hf pf
  exact ⟨T,fun t => ⟨angularKappa_pos_all_degrees b bs hb m t,
    (congrArg (· / angularPrincipal (b::bs) (angle t))
      (diagonalAgreement _ m P t)).trans (h t)⟩⟩

end MixedLoewner.SlopeOperator
