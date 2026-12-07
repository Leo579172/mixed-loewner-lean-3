import MixedLoewner.AngularSlopeMultiplicity
import MixedLoewner.PolynomialMultiplicityRolle

/-!
# Passing affine root bounds to projective multiplicity bounds

Every finite sample in a half-open projective period has diameter strictly
less than pi. A chart centered at the midpoint of its extreme angles contains
all sample points, and its tangent coordinate is injective. This avoids any
choice of a global zero list or convention at the chart's missing ray.
-/
set_option maxHeartbeats 1000000

noncomputable section
open Polynomial Complex Set Finset
open scoped BigOperators
namespace MixedLoewner.SlopeOperator

/-- One open projective chart contains any finite sample in a half-open period. -/
theorem finite_projective_sample_chart (a : ℝ) (S : Finset ℝ)
    (hS : ∀ t ∈ S, t ∈ Ico a (a+Real.pi)) :
    ∃ c : ℝ, ∀ t ∈ S, t-c ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  classical
  by_cases he : S.Nonempty
  · let l := S.min' he
    let r := S.max' he
    have hl := (hS l (S.min'_mem he)).1
    have hr := (hS r (S.max'_mem he)).2
    refine ⟨(l+r)/2,fun t ht => ?_⟩
    have hlt : l ≤ t := S.min'_le t ht
    have htr : t ≤ r := S.le_max' t ht
    constructor <;> dsimp only [l,r] at * <;> linarith
  · exact ⟨a,fun t ht => (he ⟨t,ht⟩).elim⟩

/-- Uniform affine root bounds for all rotated slope polynomials imply the
multiplicity Chebyshev bound on every projective period. -/
theorem angular_zeroJet_sum_le_of_slope_root_bound {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (k : ℕ)
    (hbound : ∀ c : ℝ, (inputSlope P (angle c)).roots.card ≤ k)
    (a : ℝ) (S : Finset ℝ) (m : ℝ → ℕ)
    (hS : ∀ t ∈ S, t ∈ Ico a (a+Real.pi))
    (hz : ∀ t ∈ S, Analytic.ZeroJet (angularInput P) t (m t)) :
    ∑ t ∈ S,m t ≤ k := by
  classical
  obtain ⟨c,hc⟩ := finite_projective_sample_chart a S hS
  let v := fun t : ℝ => Real.tan (t-c)
  let Q := inputSlope P (angle c)
  have hinj : Set.InjOn v (S : Set ℝ) := by
    intro x hx y hy he
    have hx' := hc x hx
    have hy' := hc y hy
    have ht := Real.tan_inj_of_lt_of_lt_pi_div_two hx'.1 hx'.2 hy'.1 hy'.2 he
    linarith
  have hmult (t : ℝ) (ht : t ∈ S) : m t ≤ Q.rootMultiplicity (v t) :=
    zeroJet_le_inputSlope_rootMultiplicity P hn c t
      (Real.cos_pos_of_mem_Ioo (hc t ht)).ne' (m t) (hz t ht)
  calc
    _ ≤ ∑ t ∈ S,Q.rootMultiplicity (v t) := Finset.sum_le_sum hmult
    _ = ∑ x ∈ S.image v,Q.rootMultiplicity x :=
      (Finset.sum_image (s:=S) (g:=v) (f:=fun x : ℝ => Q.rootMultiplicity x)
        (fun x hx y hy he => hinj hx hy he)).symm
    _ ≤ Q.roots.card := KernelMoment.sum_rootMultiplicity_le_card_roots Q (S.image v)
    _ ≤ k := hbound c

end MixedLoewner.SlopeOperator
