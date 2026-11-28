import MixedLoewner.CharacteristicWaves
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The exact moving-center shear of the complementary operator

Constant directional derivatives commute on an analytic germ. Consequently
each cofactor solves its characteristic equation. Linear algebra on the
gradient then gives the sheared complementary component with exact weights. -/

noncomputable section
open Complex Filter
open scoped BigOperators Topology
namespace MixedLoewner.Characteristic

theorem directions_analyticAt {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) (vs : List ℂ) :
    AnalyticAt ℝ (directions vs F) z := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ih.fderiv

private theorem directions_swap (a b : ℂ) {F : ℂ → ℝ} {x : ℂ} (hf : AnalyticAt ℝ F x) :
    fderiv ℝ (fun z => fderiv ℝ F z a) x b = fderiv ℝ (fun z => fderiv ℝ F z b) x a := by
  have hd (w : ℂ) : fderiv ℝ (fun z => fderiv ℝ F z w) x =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ F) x) :=
    (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp x
      hf.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [hd,hd]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega b a

theorem directions_perm {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) {a b : List ℂ}
    (hp : a.Perm b) : directions a F =ᶠ[𝓝 z] directions b F := by
  induction hp with
  | nil => rfl
  | cons v h ih => exact (ih.fderiv (𝕜 := ℝ)).mono (fun w hw => congrArg (fun D : ℂ →L[ℝ] ℝ => D v) hw)
  | swap a b vs => exact (directions_analyticAt hf vs).eventually_analyticAt.mono (fun _ hh => directions_swap a b hh)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Omit the i-th characteristic direction. -/
def cofactor {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :=
  directions ((Finset.univ.erase i).toList.map (fun j => transDirection (c j)))

theorem cofactor_characteristic_equation {d : ℕ} (c : Fin d → ℝ) (i : Fin d)
    {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    fderiv ℝ (cofactor c i F) z (transDirection (c i)) = characteristicH c F z := by
  let s : Finset (Fin d) := Finset.univ.erase i
  have he : insert i s = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hp := Finset.toList_insert (show i ∉ s by simp [s])
  rw [he] at hp
  exact (directions_perm hf (hp.map (fun j => transDirection (c j))).symm).self_of_nhds

theorem cofactor_analyticAt {d : ℕ} (c : Fin d → ℝ) (i : Fin d)
    {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) : AnalyticAt ℝ (cofactor c i F) z :=
  directions_analyticAt hf _

/-- Along a center with slope b', the tangential derivative is X+b'T. -/
def shearDirection (b' : ℝ) : ℂ := 1 + b' • I

theorem cofactor_shear {d : ℕ} (c : Fin d → ℝ) (i : Fin d) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (b' : ℝ) (hden : 1+c i*b' ≠ 0) :
    fderiv ℝ (cofactor c i F) z 1 + b'*characteristicH c F z/(1+c i*b') =
      fderiv ℝ (cofactor c i F) z (shearDirection b')/(1+c i*b') := by
  let D := fderiv ℝ (cofactor c i F) z
  rw [← cofactor_characteristic_equation c i hf]
  have he : transDirection (c i) = -(c i) • (1 : ℂ) + I := by simp [transDirection,Complex.real_smul]
  rw [he]
  change D 1 + b'*D (-(c i) • 1 + I)/(1+c i*b') = D (1+b' • I)/(1+c i*b')
  simp only [map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem characteristicY_shear {d : ℕ} (c w : Fin d → ℝ) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (b' : ℝ) (hden : ∀ i, 1+c i*b' ≠ 0) :
    characteristicY c w F z + b'*characteristicH c F z * (∑ i, w i/(1+c i*b')) =
    ∑ i, (w i/(1+c i*b')) * fderiv ℝ (cofactor c i F) z (shearDirection b') := by
  change (∑ i, w i * fderiv ℝ (cofactor c i F) z 1) + _ = _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := congrArg (w i * ·) (cofactor_shear c i hf b' (hden i))
  convert hh using 1 <;> ring

end MixedLoewner.Characteristic
