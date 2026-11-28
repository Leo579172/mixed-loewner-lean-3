import MixedLoewner.AnalyticTraceExistence
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Uniqueness and first coefficients of analytic mixed trace inversion -/
open Filter FormalMultilinearSeries MixedLoewner.Interpolation MixedLoewner.Moments
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem Represents.uniqueCoefficients {a b : ℕ → ℝ} {f g : ℝ → ℝ}
    (hf : Represents f a) (hg : Represents g b) (same : f =ᶠ[𝓝 0] g) : a = b := by
  have hs := hf.eq_formalMultilinearSeries_of_eventually hg same
  funext n
  simpa only [coeff_ofScalars] using congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) hs

/-- Analytic amplitudes giving the same prescribed rows have the same germ
in every characteristic direction. -/
theorem analytic_trace_unique {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (order : Fin d → ℕ) (E : ℝ) (hsE : ∀ i, (order i : ℝ) ≤ E)
    (H U V : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 1)
    (hU : ∀ i, AnalyticAt ℝ (U i) 0) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (same : ∀ row, (fun t => ∑ i, characteristicMatrix v weights r row i *
        normalizedIterate e E (H i) (U i) (order row) t) =ᶠ[𝓝 0]
        (fun t => ∑ i, characteristicMatrix v weights r row i *
        normalizedIterate e E (H i) (V i) (order row) t)) :
    ∀ i, U i =ᶠ[𝓝 0] V i := by
  choose b hb using fun i => exists_represents (hH i)
  choose u hu using fun i => exists_represents (hU i)
  choose v' hv' using fun i => exists_represents (hV i)
  have b₀ (i : Fin d) : b i 0 = 1 := by
    have hh := (hb i).coeff_zero (fun _ => (1 : ℝ))
    change (ofScalars ℝ (b i)).coeff 0 = _ at hh
    simpa only [coeff_ofScalars, h₀] using hh
  let M := characteristicMatrix v weights r
  let data := fun n => trace M order e E b (fun j i => u i j) n
  have sameData (n : ℕ) : trace M order e E b (fun j i => v' i j) n = data n := by
    funext row
    have hu' := Represents.weightedSum (fun i => represents_iterated e E (hb i) (hu i) (order row)) (M row)
    have hw' := Represents.weightedSum (fun i => represents_iterated e E (hb i) (hv' i) (order row)) (M row)
    exact congrFun (hu'.uniqueCoefficients hw' (same row)).symm n
  obtain ⟨_,_,unique⟩ := unique_mixed_trace hr he v weights hv hw order E hsE b b₀ data
  have hcoeff := (unique (fun j i => u i j) (fun _ => rfl)).trans (unique _ sameData).symm
  intro i
  have hh : u i = v' i := funext (fun n => congrFun (congrFun hcoeff n) i)
  exact (hu i).eventuallyEq (hh.symm ▸ hv' i)

theorem normalizedIterate_zero (e : ℕ) (E : ℝ) (H U : ℝ → ℝ) (h₀ : H 0 = 1) (s : ℕ) :
    normalizedIterate e E H U s 0 = fallingFactor E s * U 0 := by
  induction s with
  | zero => simp [normalizedIterate, fallingFactor]
  | succ s ih =>
    simp only [normalizedIterate, h₀, one_mul, zero_mul, mul_zero, add_zero, ih,
      fallingFactor, Finset.prod_range_succ]
    ring

/-- The response multiplier with the monic orthogonal polynomial specified
explicitly, independent of the chosen leading datum. -/
theorem analytic_pure_trace_exact {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree = r) (hp : OrthogonalBelow v weights p)
    (e : ℕ) (E datum : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (hin : ∀ l ≤ L, (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i)
      = if l = L then datum else 0)
    (hout : ∀ a < r, (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) = 0) :
    (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+r) 0 * v i^r)
      = weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hi (l : ℕ) : (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i) =
      fallingFactor E l * PureMode.inputRow v (fun i => U i 0) l := by
    simp only [PureMode.inputRow, Finset.mul_sum, normalizedIterate_zero e E _ _ (h₀ _)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ho (a : ℕ) : (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) =
      fallingFactor E (d+a) * PureMode.outputRow v weights (fun i => U i 0) a := by
    simp only [PureMode.outputRow, Finset.mul_sum, normalizedIterate_zero e E _ _ (h₀ _)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (ho r).trans (PureMode.firstOutputCoefficient shape v weights hv hw p hm hd hp E datum hE _
    ⟨fun l hl => (hi l).symm.trans (hin l hl), fun a ha => (ho a).symm.trans (hout a ha)⟩)

/-- Given pure normalized data for one mode, the next actual normalized output
has exactly the M2 coefficient. The hypotheses refer only to values of the
normalized input and output traces at the origin, so higher corrections are allowed. -/
theorem analytic_pure_trace_coefficient {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (e : ℕ) (E datum : ℝ) (hE : ((2*d-1:ℕ):ℝ) ≤ E)
    (H U : Fin d → ℝ → ℝ) (h₀ : ∀ i, H i 0 = 1)
    (hin : ∀ l ≤ L, (∑ i, normalizedIterate e E (H i) (U i) l 0 * v i^l * barycentric v i)
      = if l = L then datum else 0)
    (hout : ∀ a < r, (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+a) 0 * v i^a) = 0) :
    ∃ C : ℝ, 0 < C ∧ (∑ i, weights i * normalizedIterate e E (H i) (U i) (d+r) 0 * v i^r)
      = C*datum := by
  obtain ⟨p,hm,hd,ho,hpos,_,_⟩ := PureMode.pureIndicialMode shape v weights hv hw E datum hE
  exact ⟨_, hpos, analytic_pure_trace_exact shape v weights hv hw p hm hd ho e E datum hE H U h₀ hin hout⟩

end
end MixedLoewner.RamifiedTrace
