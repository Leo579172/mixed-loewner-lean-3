import MixedLoewner.GradientBranchCircle

/-! The real link of the original critical level, rather than of any
polynomial approximation, determines the exact one-factor mixed index. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

/-- Every sufficiently small circle meets the original critical level in
exactly 2(k+1) distinct transverse points, for any admissible mixed factor. -/
theorem single_factor_level_link {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    {β : ℂ} (hb : ‖β‖<1) (hi : IsolatedZero (mixed [β] (asComplex u)))
    {k : ℤ} (hk : HasLocalIndex (mixed [β] (asComplex u)) k) :
    ∃ R : ℝ, 0<R ∧ ∀ r : ℝ, 0<r → r<R →
      ∃ X : Finset ℂ, (∀ z, z∈X ↔ z∈sphere 0 r ∧ u z=u 0) ∧
        (X.card:ℤ)=2*(k+1) ∧ ∀ z∈X, angularD u z≠0 := by
  have sign := analytic_criticalSign hu (isolated_gradient_of_single hb hi)
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp
    (hu.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp sign))
  obtain ⟨R,hR,hw⟩ := (localIndex_single_iff hu hb hi k).mpr hk
  refine ⟨min R δ,lt_min hR hδ,fun r hr hs => ?_⟩
  have onS (z : ℂ) (hz : z∈sphere 0 r) := good (y:=z) (by
    rw [Metric.mem_sphere] at hz; exact hz ▸ (lt_min_iff.mp hs).2)
  apply circle_level_count hr (fun z hz => (onS z hz).1) _ (hw r hr (lt_min_iff.mp hs).1)
  intro z hz; apply (onS z hz).2; intro e; subst z; exact hr.ne (by simpa using hz)

/-- The half-cardinality of the link is intrinsic and the bound for d=1 is
always attained. -/
theorem single_factor_exact_index {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {β : ℂ} (hb : ‖β‖<1)
    (hi : IsolatedZero (mixed [β] (asComplex u))) :
    ∃ b : ℕ, HasLocalIndex (mixed [β] (asComplex u)) ((b:ℤ)-1) ∧
      ∃ R : ℝ, 0<R ∧ ∀ r : ℝ, 0<r → r<R →
        ∃ X : Finset ℂ, (∀ z, z∈X ↔ z∈sphere 0 r ∧ u z=u 0) ∧
          X.card=2*b ∧ ∀ z∈X, angularD u z≠0 := by
  obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu [β] hi
  obtain ⟨R,hR,H⟩ := single_factor_level_link hu hb hi hk
  obtain ⟨X,_,num,_⟩ := H (R/2) (half_pos hR) (half_lt_self hR)
  have kn : 0≤k+1 := by
    have non : 0≤(X.card:ℤ) := by positivity
    omega
  let b := (k+1).toNat
  have be : (b:ℤ)=k+1 := Int.toNat_of_nonneg kn
  refine ⟨b,?_,R,hR,?_⟩
  · rwa [be,add_sub_cancel_right]
  · intro r hr hrs
    obtain ⟨S,mem,card,htr⟩ := H r hr hrs
    refine ⟨S,mem,?_,htr⟩; omega

end MixedLoewner.Analytic.Gradient
