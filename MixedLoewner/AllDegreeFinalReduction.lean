import MixedLoewner.AllDegreeLocalCap
import MixedLoewner.AllDegreeReduction

/-! # Theorem B reduced solely to the new homogeneous inequality

The entire analytic low-degree argument, including transported residuals,
is supplied by `prepared_sector_at_low_degree`. The homogeneous input is the
boundary theorem of §§13–15, proved in AllDegreeHomogeneousEstimate and supplied
by Proofs.
-/
noncomputable section
namespace MixedLoewner
open Analytic Characteristic SlopeOperator PuiseuxSheets

/-- In the low-degree interval, combine the local analytic estimate with
the leading homogeneous boundary estimate. -/
theorem theoremB_low_degree_of_homogeneous
    (homogeneous : ∀ (p : FormalMultilinearSeries ℝ ℂ ℝ) (b : ℂ) (bs : List ℂ),
      (∀ a∈b::bs, ‖a‖<1) → ∀ e : ℕ, 0<e → e<bs.length →
      EffectiveDegree p (b::bs) (e+(b::bs).length) →
      HomogeneousTangentEstimate p (b::bs) e) : TheoremBLowDegree := by
  intro d hd U ops order _ha inside isolated n F effective dn low
  obtain ⟨p,hp,he,rfl⟩ := effective
  cases ops with
  | nil => simp at order; omega
  | cons b bs =>
    subst d
    let d := (b::bs).length
    let e := n-d
    have eq : e+d=n := Nat.sub_add_cancel dn.le
    have ep : 0<e := Nat.sub_pos_of_lt dn
    have er : e<bs.length := by dsimp [e,d]; simp only [List.length_cons] at *; omega
    have eff : EffectiveDegree p (b::bs) (e+d) := eq.symm ▸ he
    have hc := homogeneous p b bs inside e ep er eff
    have cap : DegreePreparedSectorCap d n n := by
      have base := prepared_sector_at_low_degree d e (by simp [d]) (by dsimp [d]; omega)
      have sum : d+e=n := by omega
      simpa only [sum] using base
    exact intrinsic_branch_index_of_estimates hp b bs inside he isolated hc cap

/-- Combine the local analytic proof with the low-degree homogeneous
estimate to obtain the unrestricted public theorem. -/
theorem theoremB_of_homogeneous
    (homogeneous : ∀ (p : FormalMultilinearSeries ℝ ℂ ℝ) (b : ℂ) (bs : List ℂ),
      (∀ a∈b::bs, ‖a‖<1) → ∀ e : ℕ, 0<e → e<bs.length →
      EffectiveDegree p (b::bs) (e+(b::bs).length) →
      HomogeneousTangentEstimate p (b::bs) e) : TheoremBBranchNumber :=
  theoremB_of_low_degree (theoremB_low_degree_of_homogeneous homogeneous)

end MixedLoewner
