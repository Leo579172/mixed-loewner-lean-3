import MixedLoewner.RegularFiberDiskWinding
import MixedLoewner.RegularFiberLinearFactor

/-! # Boundary winding from a finite regular fiber

At each simple real zero, divide out the real derivative applied to the
displacement. The residual extends continuously and without zeros on the
disk. This yields the signed Jacobian formula through disk contraction.
-/

noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

private def fiberProduct (S : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ :=
  ∏ a∈S, L a (z-a)

private theorem continuous_fiberProduct (S : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ) :
    Continuous (fiberProduct S L) := by
  unfold fiberProduct
  exact continuous_finset_prod _ (fun a _ => (L a).continuous.comp (continuous_id.sub continuous_const))

private theorem fiberProduct_ne (S : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hL : ∀ a∈S, ∀ w : ℂ, w≠0 → L a w≠0) {z : ℂ} (hz : z∉S) :
    fiberProduct S L z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact hL a ha _ (sub_ne_zero.mpr (fun e => hz (e ▸ ha)))

private def fiberResidual (f : ℂ→ℂ) (S : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ :=
  if z∈S then (fiberProduct (S.erase z) L z)⁻¹ else f z / fiberProduct S L z

private theorem residual_at_root {f : ℂ→ℂ} (S : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hL : ∀ a∈S, ∀ w : ℂ, w≠0 → L a w≠0) {a : ℂ} (ha : a∈S)
    (hlim : Tendsto (fun z => f z / L a (z-a)) (𝓝[≠] a) (𝓝 1)) :
    ContinuousAt (fiberResidual f S L) a := by
  classical
  let T := S.erase a
  have haT : a∉T := by simp [T]
  have hsub : T ⊆ S := Finset.erase_subset a S
  have nT := fiberProduct_ne T L (fun b hb=>hL b (hsub hb)) haT
  have nbd : ∀ᶠ z in 𝓝[≠] a, z∉T :=
    mem_nhdsWithin_of_mem_nhds (T.finite_toSet.isClosed.isOpen_compl.mem_nhds haT)
  have neq : ∀ᶠ z in 𝓝[≠] a, z≠a := self_mem_nhdsWithin
  apply continuousWithinAt_compl_self.mp
  change Tendsto (fiberResidual f S L) (𝓝[≠] a) (𝓝 (fiberResidual f S L a))
  rw [fiberResidual,if_pos ha]
  have q := hlim.div ((continuous_fiberProduct T L).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) nT
  rw [one_div] at q
  apply q.congr'
  filter_upwards [nbd,neq] with z hz hza
  have zS : z∉S := fun h=>hz (Finset.mem_erase.mpr ⟨hza,h⟩)
  simp only [fiberResidual,if_neg zS]
  have eq : L a (z-a)*fiberProduct T L z=fiberProduct S L z :=
    Finset.mul_prod_erase S (fun b=>L b (z-b)) ha
  rw [←eq]
  exact div_div _ _ _

/-- The product of local nonsingular real-linear factors accounts for every
zero on the disk. The quotient extends continuously across all marked points. -/
theorem exists_nonzero_fiber_residual {f : ℂ→ℂ} {r : ℝ} (S : Finset ℂ)
    (L : ℂ → ℂ →L[ℝ] ℂ) (hc : Continuous f)
    (hS : ∀ z, z∈S ↔ z∈closedBall 0 r ∧ f z=0)
    (hL : ∀ a∈S, ∀ w : ℂ, w≠0 → L a w≠0)
    (hlim : ∀ a∈S, Tendsto (fun z => f z / L a (z-a)) (𝓝[≠] a) (𝓝 1)) :
    ∃ R : ℂ→ℂ, Continuous R ∧ (∀ z∈closedBall 0 r, R z≠0) ∧
      ∀ z : ℂ, (∏ a∈S, L a (z-a))*R z=f z := by
  classical
  refine ⟨fiberResidual f S L,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases hz : z∈S
    · exact residual_at_root S L hL hz (hlim z hz)
    · have nbd : ∀ᶠ w in 𝓝 z, w∉S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
      have eq : fiberResidual f S L =ᶠ[𝓝 z] (fun w=>f w/fiberProduct S L w) := by
        filter_upwards [nbd] with w hw using if_neg hw
      exact ((hc.continuousAt.div (continuous_fiberProduct S L).continuousAt
        (fiberProduct_ne S L hL hz))).congr_of_eventuallyEq eq
  · intro z hd
    by_cases hz : z∈S
    · simp only [fiberResidual,if_pos hz,inv_ne_zero]
      exact inv_ne_zero (fiberProduct_ne (S.erase z) L (fun b hb=>hL b (Finset.mem_of_mem_erase hb)) (z:=z) (by simp))
    · rw [fiberResidual,if_neg hz]
      exact div_ne_zero (fun e=>hz ((hS z).mpr ⟨hd,e⟩)) (fiberProduct_ne S L hL hz)
  · intro z
    by_cases hz : z∈S
    · have eq : (∏ a∈S, L a (z-a))=0 :=
        Finset.prod_eq_zero hz (by simp)
      rw [eq,zero_mul,((hS z).mp hz).2]
    · change fiberProduct S L z * fiberResidual f S L z = f z
      rw [fiberResidual,if_neg hz]
      field_simp [fiberProduct_ne S L hL hz]

/-- A regular real fiber computes the boundary winding through the signs of
the real Jacobian determinants. The field only needs to be differentiable
at points in the specified fiber. -/
theorem circleWinding_eq_signed_fiber {f : ℂ→ℂ} {r : ℝ} (hr : 0<r) (S : Finset ℂ)
    (hc : Continuous f) (hS : ∀ z, z∈S ↔ z∈closedBall 0 r ∧ f z=0)
    (hin : ∀ a∈S, ‖a‖<r) (hd : ∀ a∈S, DifferentiableAt ℝ f a)
    (hdet : ∀ a∈S, (fderiv ℝ f a).det ≠ 0) :
    circleWinding f r (∑ a∈S, if 0 < (fderiv ℝ f a).det then (1:ℤ) else -1) := by
  classical
  let L := fderiv ℝ f
  obtain ⟨R,hcR,hnR,fact⟩ := exists_nonzero_fiber_residual S L hc hS
    (fun a ha _ hw=>linear_ne_zero_of_det (hdet a ha) hw)
    (fun a ha=>tendsto_linear_quotient (hd a ha).hasFDerivAt ((hS a).mp ha).2 (hdet a ha))
  have prod := circleWinding_finset_prod S hr (fun a z=>L a (z-a))
    (fun a=>if 0 < (L a).det then (1:ℤ) else -1)
    (fun a ha=>winding_realLinear_translated (hin a ha) (L a) (hdet a ha))
  have wind := circleWinding_mul prod (circleWinding_zero_of_disk hr hcR.continuousOn hnR)
  simp only [add_zero] at wind
  exact (circleWinding_congr_on (fun t=>fact (circleMap 0 r t))).mp wind

end MixedLoewner.Analytic
