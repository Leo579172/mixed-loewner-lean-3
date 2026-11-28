import MixedLoewner.HarmonicGerm
import MixedLoewner.HarmonicIndex
import MixedLoewner.HolomorphicIndex

/-! For the real part of an arbitrary holomorphic germ, the complete mixed
index is the order of the ordinary iterated complex derivative. -/

noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- For a nonempty admissible list, the mixed index of Re(h) at an isolated
zero is exactly the finite positive order of the ordinary d-th derivative. -/
theorem mixed_realPart_index (bs : List ℂ) (hne : bs ≠ [])
    (hadm : ∀ b ∈ bs, ‖b‖ < 1) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero (mixed bs (asComplex fun z => (h z).re))) :
    (hh.iterated_deriv bs.length).order ≠ ⊤ ∧
    0 < (hh.iterated_deriv bs.length).order.toNat ∧
    HasLocalIndex (mixed bs (asComplex fun z => (h z).re))
      ((hh.iterated_deriv bs.length).order.toNat : ℤ) := by
  let g := deriv^[bs.length] h
  have hg : AnalyticAt ℂ g 0 := hh.iterated_deriv bs.length
  have ha := prod_norm_lt_one bs hne hadm
  have hC : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have he : mixed bs (asComplex fun z => (h z).re) =ᶠ[𝓝 0]
      fun z => (1/2 : ℂ) * (g z + bs.prod * conj (g z)) := by
    apply (mixed_realPart_germ bs hh).trans
    apply Filter.Eventually.of_forall
    intro z
    change (g z + bs.prod * conj (g z)) / 2 = _
    ring
  have hgi : IsolatedZero g :=
    (isolatedZero_of_twist_scaled ha hC).mp ((isolatedZero_congr_germ he).mp hi)
  exact ⟨holomorphic_order_ne_top hg hgi, holomorphic_order_pos hg hgi,
    (localIndex_congr_germ he).mpr (holomorphic_twist_scaled_hasLocalIndex hg hgi ha hC)⟩

/-- The Loewner lower bound for every such real part, with all local index
and isolation predicates evaluated on the actual mixed derivative. -/
theorem mixed_bound_realPart (bs : List ℂ) (hne : bs ≠ [])
    (hadm : ∀ b ∈ bs, ‖b‖ < 1) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hi : IsolatedZero (mixed bs (asComplex fun z => (h z).re))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex fun z => (h z).re)) k ∧
      -(bs.length : ℤ) ≤ k := by
  obtain ⟨_, _, hk⟩ := mixed_realPart_index bs hne hadm hh hi
  exact ⟨_, hk, by omega⟩

end MixedLoewner.Analytic
