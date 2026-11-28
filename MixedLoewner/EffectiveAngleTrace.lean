import MixedLoewner.EffectiveAngularWinding
import MixedLoewner.PhysicalRegularWinding

/-! Identifying the entire angular representative with the actual effective
mixed derivative and computing the elementary angular multiplicity credit. -/
noncomputable section
open Set Filter Complex Real
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open MixedLoewner.SlopeOperator MixedLoewner.Crossings

def outputTaylor (p : FormalMultilinearSeries ℝ ℂ ℝ) (bs : List ℂ) :=
  mixedSeries bs (ofRealCLM.compFormalMultilinearSeries p)

theorem effectiveAngleExtension_mixed (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (bs : List ℂ) (e : ℕ) (t : ℝ) :
    effectiveAngleExtension (outputTaylor p bs) e (t:ℂ) =
      mixed bs (inputDiagonal (p (e+bs.length))) (angle t) := by
  rw [effectiveAngleExtension_real,angle_eq_circle]
  have h := mixed_homogeneous_component (ofRealCLM.compFormalMultilinearSeries p) (e+bs.length) bs
    (circleMap 0 1 t)
  rw [if_neg (show ¬ e+bs.length<bs.length by omega)] at h
  let V (j : ℕ) := outputTaylor p bs j (fun _=>circleMap 0 1 t)
  exact (congrArg V (show e=e+bs.length-bs.length by omega)).trans h.symm

theorem effective_input_angle_ne_zero {p : FormalMultilinearSeries ℝ ℂ ℝ} {bs : List ℂ} {M : ℕ}
    (he : EffectiveDegree p bs M) : angularInput (p M)≠0 := by
  intro h
  obtain ⟨z,hz⟩ := he.2
  have flat : inputDiagonal (p M)=0 := by
    funext w
    have val := congrFun h w.arg
    change p M (fun _=>angle w.arg)=0 at val
    have sm := (p M).map_smul_univ (fun _ => ‖w‖) (fun _ => angle w.arg)
    rw [val,smul_zero] at sm
    have polar : ‖w‖ • angle w.arg=w := by
      rw [Complex.real_smul,angle_eq_circle]
      simpa [circleMap_zero] using norm_mul_exp_arg_mul_I w
    simp only [polar] at sm
    change ((p M (fun _=>w):ℝ):ℂ)=0
    exact_mod_cast sm
  have op (l : List ℂ) : mixed l 0=0 := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [mixed,ih]; funext x; simp [factor,dz,dbar]
  change mixed bs (inputDiagonal (p M)) z≠0 at hz
  exact hz (by rw [flat,op]; rfl)

theorem angularCredit_eq_min {n m : ℕ} (hm : 0<m) :
    PeriodicDifferentialChain.credit n m = min (m:ℤ) (2*((n:ℤ)+1)-m) := by
  unfold PeriodicDifferentialChain.credit
  omega

end MixedLoewner.Analytic
