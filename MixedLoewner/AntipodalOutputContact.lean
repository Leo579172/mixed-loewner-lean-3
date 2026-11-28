import MixedLoewner.OutputTangentMultiplicity
import MixedLoewner.ProjectiveTangentBound

/-! One projective input multiplicity determines the output contacts on
both oriented rays. -/
noncomputable section
open Complex Polynomial Real
namespace MixedLoewner.SlopeOperator
open Analytic Crossings

theorem antipodal_input_multiplicity {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M=>ℂ) ℝ)
    (hf : angularInput P≠0) (t : ℝ) :
    (inputSlope P (angle (t+π))).rootMultiplicity 0=(inputSlope P (angle t)).rootMultiplicity 0 := by
  rw [←angularInput_order_eq_rootMultiplicity P hf,←angularInput_order_eq_rootMultiplicity P hf]
  exact antipode_order P hf t

theorem antipodal_output_contact {p : FormalMultilinearSeries ℝ ℂ ℝ} (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ)
    (hm : bs.length ≤ (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0) :
    let Q := initialAngular (outputTaylor p bs) e
    let m := (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0
    ∀ u : ℂ, u=angle t ∨ u= -angle t → Q.roots.count u=m-bs.length ∧
      (u∈boundaryRoots Q ↔ bs.length<m) ∧ ∃ τ : ℝ, τ≠0 ∧
        angularLeading Q e (slopeDirection u)=(τ:ℂ)*((rotateFactors u bs).map Characteristic.prefactor).prod/u^bs.length := by
  have same := antipodal_input_multiplicity (p (e+bs.length)) (effective_input_angle_ne_zero he) t
  have hangle : angle (t+π)= -angle t := by apply Complex.ext <;> simp [angle,Real.cos_add,Real.sin_add]
  dsimp only
  intro u hu
  obtain rfl | rfl := hu
  · have h := output_tangent_contact bs hb e he t hm
    exact ⟨h.1,output_boundary_iff bs hb e he t hm,h.2⟩
  · have hh' : bs.length≤(inputSlope (p (e+bs.length)) (angle (t+π))).rootMultiplicity 0 := same.symm ▸ hm
    have h := output_tangent_contact bs hb e he (t+π) hh'
    have hmem := output_boundary_iff bs hb e he (t+π) hh'
    rw [← hangle]
    simpa only [same] using And.intro h.1 (And.intro hmem h.2)

end MixedLoewner.SlopeOperator
