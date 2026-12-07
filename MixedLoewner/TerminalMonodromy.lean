import MixedLoewner.TerminalAngularOrder

/-! # Projective monodromy and periodicity of the terminal operator

Every terminal solution is a homogeneous angular polynomial and hence has
the same projective monodromy.  Surjective initial jets then force the
coefficients of the monic terminal operator to be pi-periodic.  This is
independent of any unproved Chebyshev bound.
-/
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.AngularSubresultant

/-- Every derivative has the same constant monodromy as an analytic function. -/
theorem iteratedDeriv_monodromy {f : ℝ → ℝ} {T e : ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (he : ∀ t, f (t+T) = e*f t) (j : ℕ) (t : ℝ) :
    iteratedDeriv j f (t+T) = e*iteratedDeriv j f t := by
  have h := congrArg (fun g : ℝ → ℝ => iteratedDeriv j g t) (funext he)
  dsimp only at h
  rw [iteratedDeriv_comp_add_const,iteratedDeriv_const_mul (hf t).contDiffAt] at h
  exact h

/-- A monic operator with all initial jets and common scalar monodromy of
its kernel necessarily has periodic coefficients. -/
theorem kernel_monodromy_forces_periodic {d : ℕ} {q : Row} {T e : ℝ}
    (hq0 : q 0 = 1) (hq : ∀ t, RegularAt q t) (bq : Bounded q (d+1))
    (hd : d+1 ≤ Module.finrank ℝ (analyticKernel (d+1) q)) (he : e ≠ 0)
    (hmono : ∀ f : analyticKernel (d+1) q, ∀ t, f.val (t+T) = e*f.val t) :
    PeriodicRow q T := by
  let shifted : Row := fun j t => q j (t+T)
  let difference : Row := fun j t => q (j+1) (t+T)-q (j+1) t
  have diff : delay difference = shifted-q := by
    funext j t
    cases j with
    | zero => simp [shifted,hq0]
    | succ j => rfl
  have bd : Bounded difference d := by
    intro j hj
    funext t
    simp [difference,bq (j+1) (by omega)]
  have lower (f : analyticKernel (d+1) q) (t : ℝ) : applyRow d difference f.val t = 0 := by
    have translated : applyRow (d+1) shifted f.val t = 0 := by
      have h := congrFun f.property.2 (t+T)
      have hprod : applyRow (d+1) q f.val (t+T) = e * applyRow (d+1) shifted f.val t := by
        simp only [applyRow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [iteratedDeriv_monodromy f.property.1 (hmono f)]
        dsimp [shifted]
        ring
      rw [hprod] at h
      exact (mul_eq_zero.mp h).resolve_left he
    rw [←applyRow_delay d difference f.val,diff,applyRow_sub]
    change applyRow (d+1) shifted f.val t - applyRow (d+1) q f.val t = 0
    rw [translated,f.property.2]
    simp
  intro j t
  cases j with
  | zero => simp [hq0]
  | succ j =>
    have surj := kernelJet_surjective_of_finrank (congrFun hq0 t) (hq t) bq hd
    have h := row_zero_of_kernel_annihilation surj bd (fun f => lower f t) j
    exact sub_eq_zero.mp h

end MixedLoewner.AngularSubresultant

namespace MixedLoewner.SlopeOperator
open AngularSubresultant

/-- The projective monodromy of a real homogeneous angular polynomial. -/
theorem angularInput_projective_monodromy {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (t : ℝ) :
    angularInput P (t+Real.pi) = (-1:ℝ)^M * angularInput P t := by
  have angle' : angle (t+Real.pi) = (-1:ℝ) • angle t := by
    apply Complex.ext <;> simp [angle,Real.cos_add_pi,Real.sin_add_pi]
  have h := P.map_smul_univ (fun _ => (-1:ℝ)) (fun _ => angle t)
  simpa only [angularInput,angle',Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

/-- The common kernel has precisely the parity required in Theorem 14.1. -/
theorem physical_terminal_kernel_monodromy (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length)
    (D : PrefixFactorization (bs.length-m) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) (2*Real.pi))
    (f : analyticKernel (bs.length-m) D.terminal) (t : ℝ) :
    f.val (t+Real.pi) = (-1:ℝ)^(bs.length-m-1) * f.val t := by
  have common : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) =
      analyticKernel (bs.length-m) D.terminal := by
    simpa only [Nat.sub_add_cancel hm.le] using D.commonKernel_eq
  obtain ⟨F,_,eF⟩ := angular_terminal_kernel_polynomial b bs hb m hm D.terminal D.terminalHead
    D.terminalRegular D.terminalBound common f.val f.property
  rw [←eF]
  rw [angularInput_projective_monodromy]
  have ex : m+(b::bs).length=(bs.length-m-1)+2*(m+1) := by simp only [List.length_cons]; omega
  have sign : (-1:ℝ)^(m+(b::bs).length) = (-1:ℝ)^(bs.length-m-1) := by
    rw [ex,pow_add,pow_mul]
    norm_num
  rw [sign]

/-- The actual global terminal operator is pi-periodic, as required by the
relative Rolle theorem on the projective circle. -/
theorem physical_terminal_pi_periodic (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length)
    (D : PrefixFactorization (bs.length-m) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) (2*Real.pi)) :
    PeriodicRow D.terminal Real.pi := by
  have common : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) =
      analyticKernel (bs.length-m) D.terminal := by
    simpa only [Nat.sub_add_cancel hm.le] using D.commonKernel_eq
  have dim : bs.length-m ≤ Module.finrank ℝ (analyticKernel (bs.length-m) D.terminal) := by
    rw [←common]
    simpa only [List.length_cons,Nat.add_sub_add_right] using physical_angular_common_kernel_dimension b bs hb m
  have order : bs.length-m=(bs.length-m-1)+1 := by omega
  have mono : ∀ f : analyticKernel (bs.length-m-1+1) D.terminal, ∀ t,
      f.val (t+Real.pi) = (-1:ℝ)^(bs.length-m-1) * f.val t := by
    rw [←order]
    exact physical_terminal_kernel_monodromy b bs hb m hm D
  refine kernel_monodromy_forces_periodic (d:=bs.length-m-1) D.terminalHead D.terminalRegular
    ?_ ?_ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) mono
  · rw [←order]
    exact D.terminalBound
  · rw [←order]
    exact dim

/-- The terminal output inherits the parity of its homogeneous input. -/
theorem physical_terminal_output_monodromy (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length)
    (D : PrefixFactorization (bs.length-m) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) (2*Real.pi))
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ) (t : ℝ) :
    applyRow (bs.length-m) D.terminal (angularInput P) (t+Real.pi) =
      (-1:ℝ)^(m+(b::bs).length) * applyRow (bs.length-m) D.terminal (angularInput P) t := by
  have per := physical_terminal_pi_periodic b bs hb m hm D
  have ha (x : ℝ) : AnalyticAt ℝ (angularInput P) x :=
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic x)
  simp only [applyRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [per j t,iteratedDeriv_monodromy ha (angularInput_projective_monodromy P)]
  ring

end MixedLoewner.SlopeOperator
