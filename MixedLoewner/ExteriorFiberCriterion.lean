import MixedLoewner.GlobalHarmonicFiberCount
import MixedLoewner.HigherOrderSignedTest

/-! Exact counts outside a disk and the remaining higher-order mixed inequality. -/

noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- The part of the full finite real fiber strictly outside the closed disk. -/
def normalizedExteriorFiber (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v : ℂ) : Finset ℂ :=
  (finite_normalized_tail_fiber ts tail n degree v).toFinset.filter (fun a=>r<‖a‖)

@[simp] theorem mem_normalizedExteriorFiber (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v a : ℂ) :
    a∈normalizedExteriorFiber ts tail n degree r v ↔ r<‖a‖ ∧
      mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n)) a=v := by
  simp [normalizedExteriorFiber,and_comm]

/-- Interior and exterior Wirtinger counts sum to exactly n at every
regular target and at every disk radius. -/
theorem normalized_disk_add_exterior_count (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v : ℂ) :
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    IsRegularValue f v →
      wirtingerRegularCount f (normalizedDiskFiber ts tail n degree r v) +
      wirtingerRegularCount f (normalizedExteriorFiber ts tail n degree r v) = (n:ℤ) := by
  classical
  let f := mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n))
  let S := (finite_normalized_tail_fiber ts tail n degree v).toFinset
  dsimp only
  intro reg
  have inside := signedJacobian_sum_eq_wirtinger_cards f (normalizedDiskFiber ts tail n degree r v)
    (fun a ha => reg a ((mem_normalizedDiskFiber _ _ _ _ _ _ _).mp ha).2)
  have outside := signedJacobian_sum_eq_wirtinger_cards f (normalizedExteriorFiber ts tail n degree r v)
    (fun a ha => reg a ((mem_normalizedExteriorFiber _ _ _ _ _ _ _).mp ha).2)
  change wirtingerRegularCount f _ + wirtingerRegularCount f _ = _
  change signedRegularCount f _ = wirtingerRegularCount f _ at inside outside
  rw [←inside,←outside,←normalized_total_signed_fiber ts tail n degree v reg]
  simpa only [signedRegularCount,normalizedDiskFiber,normalizedExteriorFiber,not_le] using
    Finset.sum_filter_add_sum_filter_not S (fun z => ‖z‖≤r)
      (fun z => if 0<(fderiv ℝ f z).det then (1:ℤ) else -1)

/-- The exterior count equals degree minus local index uniformly on small
disks, for every sufficiently small regular target of each disk. -/
theorem eventually_normalized_exterior_count (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) :
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    f 0=0 → ∀ k : ℤ, HasLocalIndex f k →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0<ε ∧ ∀ v : ℂ, ‖v‖<ε → IsRegularValue f v →
        wirtingerRegularCount f (normalizedExteriorFiber ts tail n degree r v) = (n:ℤ)-k := by
  dsimp only
  intro at0 k hk
  filter_upwards [eventually_normalized_disk_count ts tail n degree at0 k hk] with r h
  obtain ⟨ε,hε,localCount⟩ := h
  refine ⟨ε,hε,fun v hv reg => ?_⟩
  have one := normalized_disk_add_exterior_count ts tail n degree r v reg
  have two := localCount v hv reg
  omega

/-- The exterior counting problem uses only operators of order at least
three, with positive orientation counted by ‖dz f‖ > ‖dbar f‖. -/
def HigherNormalizedExteriorBound : Prop :=
  ∀ (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ), 2≤tail.length → (∀ b∈tail, ‖b‖<1) →
    ∀ n : ℕ, ceiling (lift ts)<n → ∀ degree : ceiling (mixedTerms (0::tail) (lift ts))<n,
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    f 0=0 → ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0<ε → ∃ v : ℂ,
      ‖v‖<ε ∧ v≠0 ∧ IsRegularValue f v ∧
      wirtingerRegularCount f (normalizedExteriorFiber ts tail n degree r v) ≤ (n:ℤ)+bs.length

theorem mixedIndexBound_iff_higherNormalizedExteriorBound :
    MixedIndexBound ↔ HigherNormalizedExteriorBound := by
  rw [mixedIndexBound_iff_higherNormalizedFiberBound]
  constructor <;> intro test ts tail high hb n hn degree <;> dsimp only <;> intro at0 <;>
    apply (test ts tail high hb n hn degree at0).mono <;>
    intro r good ε hp <;>
    obtain ⟨v,small,nzero,reg,bound⟩ := good ε hp <;>
    refine ⟨v,small,nzero,reg,?_⟩ <;>
    have sum := normalized_disk_add_exterior_count ts tail n degree r v reg <;>
    omega

end MixedLoewner.HarmonicTail
