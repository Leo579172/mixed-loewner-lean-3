import MixedLoewner.DiskRouche
import Mathlib.Analysis.Analytic.Order

/-! # Removing all zeros from an analytic function on a compact set

Finite nonzero germ order at every point makes the zeros finite by
compactness. Dividing by the product of the corresponding linear factors
leaves a continuous, nowhere-zero function on the set, including the zeros
where the quotient is extended by the local analytic unit.
-/
noncomputable section
open Complex Set Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

open scoped Classical in
def analyticMultiplicity (f : ℂ → ℂ) (a : ℂ) : ℕ :=
  if h : AnalyticAt ℂ f a then h.order.toNat else 0

theorem analyticMultiplicity_eq {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a) :
    analyticMultiplicity f a = h.order.toNat := by simp [analyticMultiplicity,h]

/-- All the zeros in the compact set form a finite set whenever the germs are nontrivial. -/
theorem finite_analytic_zeros {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hn : ∀ a, ∀ ha : a ∈ K, (hf a ha).order ≠ ⊤) :
    (K ∩ {a : ℂ | f a = 0}).Finite := by
  by_contra h
  obtain ⟨a,ha,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK inter_subset_left
  have hp := (hf a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun hh => hn a ha ((hf a ha).order_eq_top_iff.mpr hh))
  have hnear := (eventually_nhdsWithin_iff.mp hp)
  obtain ⟨z, ⟨hne, _, hzero⟩, hz⟩ := ((accPt_iff_frequently.mp hacc).and_eventually hnear).exists
  exact (hz hne) hzero

private theorem loc_avoid {T : Finset ℂ} {a : ℂ} (h : a ∉ T) :
    ∀ᶠ z in 𝓝 a, z ∉ T := T.finite_toSet.isClosed.isOpen_compl.mem_nhds h

/-- The finite set of actual zeros is recorded explicitly, and all powers
are the intrinsic analytic vanishing orders of the original function. -/
theorem factor_analytic_zeros_with_unit {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hn : ∀ a, ∀ ha : a ∈ K, (hf a ha).order ≠ ⊤) :
    ∃ (T : Finset ℂ) (g : ℂ → ℂ),
      (∀ a, a ∈ T ↔ a ∈ K ∧ f a = 0) ∧ AnalyticOnNhd ℂ g K ∧
      (∀ a ∈ K, g a ≠ 0) ∧
      ∀ z, f z = (∏ a ∈ T, (z-a)^(analyticMultiplicity f a)) * g z := by
  classical
  let T := (finite_analytic_zeros hK hf hn).toFinset
  have hT (a : ℂ) : a ∈ T ↔ a ∈ K ∧ f a = 0 := by simp [T]
  let n := analyticMultiplicity f
  have lf (a : ℂ) (ha : a ∈ T) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^(n a) * g z := by
    have hK' := (hT a).mp ha
    obtain ⟨g, hg, hg0, he⟩ := (hf a hK'.1).order_ne_top_iff.mp (hn _ hK'.1)
    refine ⟨g,hg,hg0,?_⟩
    simpa [n,analyticMultiplicity_eq (hf a hK'.1),smul_eq_mul] using he
  let v (a : ℂ) : ℂ → ℂ := if ha : a ∈ T then (lf a ha).choose else 1
  have hv (a : ℂ) (ha : a ∈ T) : AnalyticAt ℂ (v a) a ∧ v a a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^(n a) * v a z := by
    simpa only [v,dif_pos ha] using (lf a ha).choose_spec
  let P (S : Finset ℂ) (z : ℂ) := ∏ a ∈ S, (z-a)^(n a)
  have hP (S : Finset ℂ) (a : ℂ) : AnalyticAt ℂ (P S) a := by
    unfold P; fun_prop
  have hPn (S : Finset ℂ) (z : ℂ) (hz : z ∉ S) : P S z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun b hb => pow_ne_zero _ (sub_ne_zero.mpr (fun h => hz (h ▸ hb))))
  have hPe (a : ℂ) (ha : a ∈ T) (z : ℂ) : P T z = (z-a)^(n a) * P (T.erase a) z :=
    (Finset.mul_prod_erase T _ ha).symm
  let g (z : ℂ) := if z ∈ T then v z z / P (T.erase z) z else f z / P T z
  have cg (a : ℂ) (ha : a ∈ K) : AnalyticAt ℂ g a := by
    by_cases h : a ∈ T
    · have hv' := hv a h
      have hne : a ∉ T.erase a := Finset.not_mem_erase _ _
      have ev : g =ᶠ[𝓝 a] (fun z => v a z / P (T.erase a) z) := by
        filter_upwards [loc_avoid hne, hv'.2.2] with z hz he
        by_cases hza : z=a
        · subst z; simp [g,h]
        · have hzt : z ∉ T := fun hh => hz (Finset.mem_erase.mpr ⟨hza,hh⟩)
          rw [show g z = f z/P T z by simp [g,hzt], he, hPe a h z]
          field_simp [pow_ne_zero (n a) (sub_ne_zero.mpr hza), hPn (T.erase a) z hz]
          ring
      exact (hv'.1.div (hP _ _) (hPn _ _ hne)).congr ev.symm
    · have ev : g =ᶠ[𝓝 a] (fun z => f z / P T z) := by
        filter_upwards [loc_avoid h] with z hz
        simp [g,hz]
      exact ((hf a ha).div (hP T _) (hPn _ _ h)).congr ev.symm
  refine ⟨T, g, hT, cg, ?_, ?_⟩
  · intro a ha
    by_cases h : a ∈ T
    · simpa only [g,if_pos h] using div_ne_zero (hv a h).2.1 (hPn _ _ (Finset.not_mem_erase a T))
    · have hfa : f a ≠ 0 := fun hz => h ((hT a).mpr ⟨ha,hz⟩)
      simpa only [g,if_neg h] using div_ne_zero hfa (hPn _ _ h)
  · intro z
    change f z = P T z * g z
    by_cases h : z ∈ T
    · rw [hPe z h z, (hv z h).2.2.self_of_nhds]
      simp only [g,if_pos h]
      field_simp [hPn _ _ (Finset.not_mem_erase z T)]
      ring
    · simp only [g,if_neg h]
      field_simp [hPn T z h]

/-- Continuous-unit form for applications involving only winding on the compact set. -/
theorem factor_analytic_zeros {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hn : ∀ a, ∀ ha : a ∈ K, (hf a ha).order ≠ ⊤) :
    ∃ (T : Finset ℂ) (g : ℂ → ℂ),
      (∀ a, a ∈ T ↔ a ∈ K ∧ f a = 0) ∧ ContinuousOn g K ∧
      (∀ a ∈ K, g a ≠ 0) ∧
      ∀ z ∈ K, f z = (∏ a ∈ T, (z-a)^(analyticMultiplicity f a)) * g z := by
  obtain ⟨T,g,hT,hg,hgn,he⟩ := factor_analytic_zeros_with_unit hK hf hn
  exact ⟨T,g,hT,hg.continuousOn,hgn,fun z _ => he z⟩

end MixedLoewner.Analytic
