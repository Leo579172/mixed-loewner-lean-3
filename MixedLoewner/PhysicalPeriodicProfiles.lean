import MixedLoewner.MainPolynomialDefinitions
import MixedLoewner.GlobalPolarChain
import MixedLoewner.PeriodicChainFunctions

/-! A single periodic differential chain for the normalized physical mixed
output of every real homogeneous Taylor diagonal in the high-degree range. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

/-- The profiles are indexed from the top physical operator to the input.
Their recurrence equations are global function equalities. -/
theorem periodic_polar_profiles (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (f : ℝ → ℝ) (hf : ∀ t, AnalyticAt ℝ f t)
    (pf : Function.Periodic f (2*Real.pi)) :
    ∃ T : PeriodicChainFunctions bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) f (2*Real.pi),
      ∀ t, polarApply (b::bs) m (fun s => (f s:ℂ)) t / angularPrincipal (b::bs) (angle t) =
        (T.F 0 t:ℂ)+I*(angularKappa (b::bs) m t:ℝ)*(T.F 1 t:ℝ) := by
  let l := b::bs
  let R := normalizedPolarRows l m
  let Q := angularCompanion l m
  let K := angularKappa l m
  let h := physical_angular_rows b bs hb m hm
  have hper := physical_angular_rows_periodic l m
  obtain ⟨T⟩ := periodic_chain_functions (physical_global_angular_chain b bs hb m hm)
    (h 0).headP (h 0).headQ (fun x => (h x).regularP) (fun x => (h x).regularQ)
    (h 0).boundQ hf hper.1 hper.2.1 pf
  have pad : R.2 = scale K (delay Q) := by
    funext j x; cases j with
    | zero => change (normalizedPolarRows l m).2 0 x = K x * 0; rw [(normalizedPolar_head l hb m).2]; simp
    | succ j =>
      change R.2 (j+1) x = K x*(R.2 (j+1) x/K x)
      have hx : K x≠0 := (angularKappa_pos b bs hb m hm x).ne'
      field_simp [hx]
  refine ⟨T,fun t => ?_⟩
  obtain ⟨re,im⟩ := normalizedPolar_action l m (hf t)
  rw [T.first,T.second]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,add_zero] using re.symm
  · change applyRow l.length R.2 f t = _ at im
    rw [pad,applyRow_scale,show l.length=bs.length+1 by rfl,applyRow_delay,Pi.mul_apply] at im
    simpa only [Complex.add_im,Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero] using im.symm

/-- All coefficients and profiles are periodic on the actual unit circle,
and the first pair gives the original mixed output divided by its angular
principal symbol, with a strictly positive imaginary weight. -/
theorem physical_periodic_profiles (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m) (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ) :
    ∃ T : PeriodicChainFunctions bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)
        (angularInput P) (2*Real.pi),
      ∀ t, 0 < angularKappa (b::bs) m t ∧
        mixed (b::bs) (inputDiagonal P) (angle t) / angularPrincipal (b::bs) (angle t) =
          (T.F 0 t:ℂ)+I*(angularKappa (b::bs) m t:ℝ)*(T.F 1 t:ℝ) := by
  have hf (t : ℝ) : AnalyticAt ℝ (angularInput P) t :=
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic t)
  have pf : Function.Periodic (angularInput P) (2*Real.pi) := by
    intro x; simp [angularInput,angle,Real.cos_add_two_pi,Real.sin_add_two_pi]
  obtain ⟨T,h⟩ := periodic_polar_profiles b bs hb m hm _ hf pf
  exact ⟨T,fun t => ⟨angularKappa_pos b bs hb m hm t,(congrArg (· / angularPrincipal (b::bs) (angle t))
    (diagonalAgreement _ m P t)).trans (h t)⟩⟩

end MixedLoewner.SlopeOperator
