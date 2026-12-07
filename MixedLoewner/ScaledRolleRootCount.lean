import MixedLoewner.ScaledSimpleRootCount
import MixedLoewner.SmoothFiniteRolle
import MixedLoewner.WeightedRolleFamilies

/-! The low-multiplicity scaled family has as many real roots in its
limiting profile as its vanishing order. Nonvanishing of that derivative
and finite Rolle exclude additional roots in the fixed physical interval. -/
noncomputable section
open Filter Set Finset
open scoped Topology ContDiff
namespace MixedLoewner.Analytic
open private scaled_germ_deriv_ne_zero from MixedLoewner.ScaledSimpleRootCount

/-- Exact simple count from a fully real scaled profile. The family is an
actual jointly smooth function, and the m-th derivative bound is inherited
from its central member by compactness. -/
theorem scaled_rolle_root_count (f : ℝ→ℝ→ℝ) (G : ℝ×ℝ→ℝ)
    (m : ℕ) (r L : ℝ) (Z : Finset ℝ)
    (hr : 0<r) (hL : 0<L)
    (smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>f p.1 p.2))
    (top : ∀x∈Icc (-r) r, iteratedDeriv m (f 0) x≠0)
    (hcard : Z.card=m)
    (hA : ∀u∈Icc (-L) L, AnalyticAt ℝ G (0,u))
    (hZ : ∀u,u∈Z ↔ u∈Icc (-L) L ∧ G (0,u)=0)
    (inside : ∀u∈Z,u∈Ioo (-L) L)
    (simple : ∀u∈Z,fderiv ℝ G (0,u) (0,1)≠0)
    (scale : ∀u∈Icc (-L) L,
      (fun p : ℝ×ℝ=>f p.1 (p.1*p.2)) =ᶠ[𝓝 (0,u)] fun p=>p.1^m*G p) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∃S : Finset ℝ,
      S.card=m ∧ (∀x∈S,x∈Ioo (-r/2) (r/2)) ∧
      (∀x,x∈S ↔ x∈Icc (-r) r ∧ f ε x=0) ∧
      ∀x∈S,deriv (f ε) x≠0 := by
  classical
  have persist := compact_simple_root_persistence G (-L) L Z hA hZ inside simple
  have uniform : ∀ᶠ ε : ℝ in 𝓝 0, ∀u∈Icc (-L) L,
      AnalyticAt ℝ G (ε,u) ∧
      ((fun v=>f ε (ε*v)) =ᶠ[𝓝 u] fun v=>ε^m*G (ε,v)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    filter_upwards [(hA u hu).eventually_analyticAt,(scale u hu).eventuallyEq_nhds] with p hp hs
    refine ⟨hp,?_⟩
    exact hs.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε*L<r/2 :=
    (continuousAt_id.mul_const L).eventually (Iio_mem_nhds (by simpa using half_pos hr))
  have nonzero : ∀ᶠ ε : ℝ in 𝓝 0, ∀x∈Icc (-r) r, iteratedDeriv m (f ε) x≠0 := by
    apply AngularSubresultant.compact_eventually_zero_free isCompact_Icc
      (fun _ _=>(AngularSubresultant.smooth_spatial_jets smooth m).continuous.continuousAt)
    exact top
  filter_upwards [persist.filter_mono nhdsWithin_le_nhds,
    uniform.filter_mono nhdsWithin_le_nhds,small.filter_mono nhdsWithin_le_nhds,
    nonzero.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε hp hu he hn hε
  have hεpos : 0<ε := hε
  have hεne : ε≠0 := ne_of_gt hεpos
  obtain ⟨T,hT,card,simpT⟩ := hp
  let S := T.image (fun u=>ε*u)
  have tin (u : ℝ) (htu : u∈T) : u∈Icc (-L) L := ((hT u).mp htu).1
  have xsmall (u : ℝ) (htu : u∈T) : |ε*u|<r/2 := by
    rw [abs_mul,abs_of_pos hεpos]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr (tin u htu)) hεpos.le).trans_lt he
  have cardS : S.card=m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h=>mul_left_cancel₀ hεne h),card,hcard]
  have zerosS (x : ℝ) (hx : x∈S) : x∈Icc (-r) r ∧ f ε x=0 := by
    obtain ⟨u,htu,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_,?_⟩
    · have b := abs_lt.mp (xsmall u htu)
      constructor <;> linarith [b.1,b.2]
    · rw [(hu u (tin u htu)).2.eq_of_nhds,((hT u).mp htu).2,mul_zero]
  have fsmooth : ContDiff ℝ ∞ (f ε) :=
    smooth.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨S,cardS,?_,smooth_zero_sample_complete (f ε) fsmooth m hn S cardS zerosS,?_⟩
  · intro x hx
    obtain ⟨u,htu,rfl⟩ := Finset.mem_image.mp hx
    simpa only [neg_div] using abs_lt.mp (xsmall u htu)
  · intro x hx
    obtain ⟨u,htu,rfl⟩ := Finset.mem_image.mp hx
    have slice : AnalyticAt ℝ (fun v=>G (ε,v)) u :=
      (hu u (tin u htu)).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact scaled_germ_deriv_ne_zero hεne slice.differentiableAt (simpT u htu)
      (hu u (tin u htu)).2

end MixedLoewner.Analytic
