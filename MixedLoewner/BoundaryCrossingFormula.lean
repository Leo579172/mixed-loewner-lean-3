import MixedLoewner.BoundaryArgument
import MixedLoewner.StraightRayIdentity

/-! # Exact displaced winding from real-axis zeros and signed crossings

The real interval covers one full period of the original field. Analyticity
and nonvanishing of the real projection at the two ends allow both zero
sets and the analytic quotient to be constructed from the field itself. -/

noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic

/-- All real zeros on the period and their actual complex analytic quotient. -/
structure BoundaryRemoval (f : ℂ → ℂ) where
  zeros : Finset ℝ
  unit : ℂ → ℂ
  mem_zeros : ∀ t, t ∈ zeros ↔ t ∈ Ioo 0 (2*π) ∧ f (t:ℂ) = 0
  regular : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ unit (t:ℂ)
  nonzero : ∀ t ∈ Icc 0 (2*π), unit (t:ℂ) ≠ 0
  factor : ∀ z, f z = (∏ x ∈ zeros, (z-(x:ℂ)) ^ analyticMultiplicity f x) * unit z

theorem exists_boundary_removal {f : ℂ → ℂ}
    (hf : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ f (t:ℂ))
    (h0 : f 0 ≠ 0) (hb : f ((2*π:ℝ):ℂ) ≠ 0) : Nonempty (BoundaryRemoval f) := by
  classical
  let K := Complex.ofReal '' Icc 0 (2*π)
  have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
  have aK : AnalyticOnNhd ℂ f K := by rintro _ ⟨t,ht,rfl⟩; exact hf t ht
  have hm {t : ℝ} (ht : t ∈ Icc 0 (2*π)) : (t:ℂ) ∈ K := ⟨t,ht,rfl⟩
  have last := hm (right_mem_Icc.mpr two_pi_pos.le)
  have hfin (z : ℂ) (hz : z ∈ K) : (aK z hz).order ≠ ⊤ := by
    apply aK.order_ne_top_of_isPreconnected (isPreconnected_Icc.image _ continuous_ofReal.continuousOn) last hz
    rw [(aK _ last).order_eq_zero_iff.mpr hb]; simp
  obtain ⟨T,u,hit,au,un,fac⟩ := factor_analytic_zeros_with_unit hK aK hfin
  have real (z : ℂ) (hz : z ∈ T) : ((z.re:ℝ):ℂ) = z := by
    obtain ⟨t,_,he⟩ := ((hit z).mp hz).1
    rw [←he]; rfl
  have inj : Set.InjOn Complex.re (↑T: Set ℂ) := fun x hx y hy eq =>
    (real x hx).symm.trans ((congrArg Complex.ofReal eq).trans (real y hy))
  refine ⟨⟨T.image Complex.re,u,?_,fun t ht => au _ (hm ht),fun t ht => un _ (hm ht),?_⟩⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨⟨t,hseg,rfl⟩,eq⟩ := (hit z).mp hz
      have lo : 0 < t := lt_of_le_of_ne hseg.1 (by rintro rfl; exact h0 (by simpa using eq))
      have hi : t < 2*π := lt_of_le_of_ne hseg.2 (by rintro rfl; exact hb eq)
      exact ⟨⟨lo,hi⟩,eq⟩
    · rintro ⟨h,eq⟩
      exact Finset.mem_image.mpr ⟨(t:ℂ),(hit _).mpr ⟨hm (Ioo_subset_Icc_self h),eq⟩,rfl⟩
  · intro z
    rw [fac,Finset.prod_image inj]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    rw [real x hx]

/-- The signed crossing formula includes a negative unit of twice the
winding per order of each removed real zero. It applies to multiple zeros,
tangencies and a period with no boundary zeros. -/
theorem BoundaryRemoval.displaced_winding {f : ℂ → ℂ} (R : BoundaryRemoval f)
    (h0 : (f 0).re ≠ 0) (hb : (f ((2*π:ℝ):ℂ)).re ≠ 0)
    {k : ℤ} (hw : ∀ᶠ s : ℝ in 𝓝[>] 0,
      angularWinding (fun t : ℝ => f ⟨t,s⟩) k) :
    ∃ S : Finset ℝ,
      (∀ t, t ∈ S ↔ t ∈ Ioo 0 (2*π) ∧ (R.unit (t:ℂ)).re = 0) ∧
      2*k = -(∑ x ∈ R.zeros, (analyticMultiplicity f x:ℤ)) -
        ∑ x ∈ S, crossingCharge (fun t : ℝ => R.unit (t:ℂ)) x := by
  let g := fun t : ℝ => R.unit (t:ℂ)
  have ga : AnalyticOnNhd ℝ g (Icc 0 (2*π)) := fun t ht =>
    ((R.regular t ht).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  have re_edge (t : ℝ) (h : (f (t:ℂ)).re ≠ 0) : (g t).re ≠ 0 := by
    intro eq
    apply h
    rw [R.factor]
    have val : (∏ x ∈ R.zeros, ((t:ℂ)-(x:ℂ)) ^ analyticMultiplicity f x) =
        ((∏ x ∈ R.zeros, (t-x) ^ analyticMultiplicity f x : ℝ):ℂ) := by
      push_cast; rfl
    rw [val,Complex.re_ofReal_mul,show (R.unit (t:ℂ)).re = 0 from eq,mul_zero]
  have ra : (g 0).re ≠ 0 := re_edge 0 (by simpa using h0)
  have rb := re_edge (2*π) hb
  obtain ⟨S,roots⟩ := real_analytic_projection_zeros two_pi_pos.le ga rb
  refine ⟨S,roots,?_⟩
  obtain ⟨v,hv,he⟩ := argument_after_removing_boundary_roots R.zeros
    (fun x => analyticMultiplicity f (x:ℂ)) (fun x hx => ((R.mem_zeros x).mp hx).1)
    R.regular R.nonzero R.factor hw
  let n : ℤ := 2*k + ∑ x ∈ R.zeros, (analyticMultiplicity f x:ℤ)
  have hinc : v (2*π)/π+1/2 = (v 0/π+1/2)+(n:ℝ) := by
    have ce : (n:ℝ) = 2*(k:ℝ)+∑ x ∈ R.zeros, (analyticMultiplicity f x:ℝ) := by dsimp [n]; push_cast; rfl
    rw [← ce] at he
    field_simp
    nlinarith
  have ct := (segments_of_finite_zeros g S two_pi_pos.le ga.continuousOn R.nonzero ra rb roots).count hv
  change (∑ x ∈ S, crossingCharge g x) = ⌊v 0/π+1/2⌋ - ⌊v (2*π)/π+1/2⌋ at ct
  rw [hinc, Int.floor_add_intCast] at ct
  dsimp [n,g] at ct
  omega

end MixedLoewner.Crossings
