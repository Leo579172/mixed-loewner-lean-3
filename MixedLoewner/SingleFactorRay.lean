import MixedLoewner.SingleRay
import MixedLoewner.SingleCompanion
import MixedLoewner.SpatialZeroExit
import MixedLoewner.RealGermPair

/-! # Unconditional single-factor estimate on high real tangent packets

All comparison, separation, termination, and charge data are constructed
at every input multiplicity. The physical slice field consists of the real
projected characteristic derivative and its horizontal companion.
-/
noncomputable section
open Filter Polynomial Complex
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Crossings

theorem single_factor_high_ray (A : GermPair) (x : A.Node) (β : ℂ) (c : ℝ) (hc : A.cs=[c])
    (hi : Analytic.IsolatedZero (Analytic.mixed [β] (Analytic.asComplex (realInput A.input)))) :
    let Y := fun z => fderiv ℝ (realInput A.input) z 1
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
        1-(x.inputCount:ℤ) := by
  let Y := fun z => fderiv ℝ (realInput A.input) z 1
  apply single_ray_of_zero_exits A x β hc hi (A.sliceField Y)
  intro y a _ hm
  have hlast : faceLevel y.g A.cs.length 1 = y.g := by simp [faceLevel,hc]
  rw [hlast] at hm ⊢
  have hg : y.g ≠ 0 := by
    intro h
    have hd := y.degree
    simp [h] at hd
  have hval : y.g.eval a ≠ 0 := by
    intro hz
    have hpos := (Polynomial.rootMultiplicity_pos hg).mpr hz
    omega
  let K := A.P.system.chartWeight y.bc y.p
  obtain ⟨hK,Z,hZ⟩ := GermPair.Node.companion_one_profile A y c hc
  obtain ⟨hZa,hZ0,hfit⟩ := hZ a
  have hpos : 0 < (K:ℝ)/(A.P.e:ℝ) := div_pos (by exact_mod_cast hK) (by exact_mod_cast A.P.positive)
  have hzero : Z (0,a) ≠ 0 := hZ0.trans_ne (mul_ne_zero hpos.ne' hval)
  have hsign : posSign (Z (0,a)) = posSign (y.g.eval a) := by
    rw [hZ0]
    change decide (0 < (K:ℝ)/(A.P.e:ℝ)*y.g.eval a) = decide (0 < y.g.eval a)
    by_cases hs : 0 < y.g.eval a
    · simp only [hs,mul_pos hpos hs,decide_true]
    · simp only [hs,not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_not_gt hs)),decide_false]
  filter_upwards [GermPair.Node.spatial_zero_terminal A y Y a Z (K-A.P.e) hZa hzero hfit] with t ht
  simpa only [hsign] using ht ((faceLevel y.g A.cs.length 0).rootMultiplicity a) rfl

end MixedLoewner.PuiseuxSheets
