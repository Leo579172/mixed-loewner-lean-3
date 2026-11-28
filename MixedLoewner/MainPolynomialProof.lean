import MixedLoewner.MainStatements
import MixedLoewner.RegularHomogeneousBound
import MixedLoewner.ProjectiveTangentBound
import MixedLoewner.ProjectiveCountShift
import Mathlib.Order.Interval.Set.Infinite

/-! # The real-line multiplicity bound for homogeneous binary forms -/

noncomputable section
open Set Real Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator Crossings

private theorem angularMultiplicity_eq_scalarData {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (t : ℝ) :
    angularMultiplicity (angularInput P) t = (scalarData (angularInput P) t).1 := by
  have ha : AnalyticOnNhd ℝ (angularInput P) univ :=
    fun x _ => P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic x)
  obtain ⟨x, hx⟩ : ∃ x, angularInput P x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have ht := ha t (mem_univ t)
  have fin := ha.order_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ t)
    (by rw [(ha x (mem_univ x)).order_eq_zero_iff.mpr hx]; simp)
  obtain ⟨J⟩ := exists_scalar_jet ht fin
  have hord := ht.order_eq_nat_iff.mpr ⟨J.unit, J.regular, J.nonzero, J.expansion⟩
  simp [angularMultiplicity, ht, hord, J.data]

/-- The mixed index of a homogeneous real polynomial is bounded below by its
total real-line multiplicity minus the order of the operator. -/
theorem homogeneous_polynomial_index_bound : HomogeneousPolynomialIndexBound := by
  intro b bs
  dsimp only
  intro hb M hM
  have hd : (b :: bs).length ≤ M := by simpa using (show bs.length + 1 ≤ M by
    simp only [List.length_cons] at hM; omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  intro P regular
  have hm : bs.length ≤ m := by simp only [List.length_cons] at hM; omega
  obtain ⟨k, hk, _, cut⟩ := regular_homogeneous_multiplicity_bound b bs hb m hm P regular
  refine ⟨k, hk, ?_⟩
  have fn : angularInput P ≠ 0 := by
    intro h
    obtain ⟨s, X, mem, _⟩ := cut.exists
    apply Set.Ioo_infinite (show (0 : ℝ) < 2 * π by positivity)
    exact X.finite_toSet.subset (fun t ht => (mem t).mpr ⟨ht, by simp [h]⟩)
  have hz (t : ℝ) : angularInput P (t + π) = 0 ↔ angularInput P t = 0 := by
    simp [antipode_input]
  let w := angularMultiplicity (angularInput P)
  have agree (t : ℝ) : w t = (scalarData (angularInput P) t).1 :=
    angularMultiplicity_eq_scalarData P fn t
  have hw (t : ℝ) (ht : angularInput P t ≠ 0) : w t = 0 := by
    have ha : AnalyticAt ℝ (angularInput P) t :=
      P.analyticAt.comp (analyticAt_pi_iff.mpr fun _ => angle_analytic t)
    simp [w, angularMultiplicity, ha, ha.order_eq_zero_iff.mpr ht]
  have seam := avoid_input_zero P fn
  have fixed := fixed_projective_sum (angularInput P) w seam hz hw
  obtain ⟨s, hc, hs, hfixed⟩ := (cut.and (seam.and fixed)).exists
  obtain ⟨X, mem, bound⟩ := hc
  have periodic (t : ℝ) : (w (t+π) : ℤ) = (w t : ℤ) := by
    simp only [agree, antipode_order P fn]
  obtain ⟨Y, hY, twice⟩ := projective_sum (fun t => (w t : ℤ)) hs hz periodic X mem
  change realDirectionMultiplicity P - ((b :: bs).length : ℤ) ≤ k
  have eq : realDirectionMultiplicity P = ∑ t ∈ Y, (w (t + s) : ℤ) := hfixed Y hY
  simp only [← agree] at bound
  rw [twice, ← eq] at bound
  omega

end MixedLoewner.Analytic
