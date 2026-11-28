import MixedLoewner.NormalizedHarmonicFibers
import MixedLoewner.SignedRegularFiberTest
import MixedLoewner.AnalyticOrderTwo
import MixedLoewner.SingleFactorIndex
import MixedLoewner.Normalization

/-! # The remaining mixed inequality as an ordinary finite counting problem

Only normalized operators of order at least three are tested. Their inputs
have an explicit harmonic highest term. Every fiber, at every target, is
finite. The local test counts points in a disk by two strict inequalities
between the moduli of their polynomial Wirtinger derivatives.
-/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic

theorem mixed_bound_of_length_le_two {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {bs : List ℂ}
    (hn : bs≠[]) (hlen : bs.length≤2) (hb : ∀ b∈bs,‖b‖<1)
    (hi : IsolatedZero (mixed bs (asComplex U))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧ -(bs.length:ℤ)≤k := by
  by_cases one : bs.length=1
  · exact mixed_bound_of_length_one hU one hb hi
  obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (show bs.length=2 by
    have : 0<bs.length := List.length_pos_iff.mpr hn
    omega)
  simpa using Characteristic.mixed_index_bound_order_two U b c hU (hb b (by simp)) (hb c (by simp)) hi

end MixedLoewner.Analytic

namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- The actual, canonical finite fiber intersected with the closed disk. -/
def normalizedDiskFiber (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v : ℂ) : Finset ℂ :=
  (finite_normalized_tail_fiber ts tail n degree v).toFinset.filter (fun a=>‖a‖≤r)

@[simp] theorem mem_normalizedDiskFiber (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (r : ℝ) (v a : ℂ) :
    a∈normalizedDiskFiber ts tail n degree r v ↔ a∈closedBall (0:ℂ) r ∧
      mixed (0::tail) (asComplex (harmonicTailInput ts (0::tail) n)) a=v := by
  simp [normalizedDiskFiber,and_comm]

private theorem isolated_from_finite {f : ℂ→ℂ} (fin : {z : ℂ | f z=0}.Finite) (at0 : f 0=0) :
    IsolatedZero f := by
  let E := {z : ℂ | f z=0} \ {0}
  have hE : E.Finite := fin.subset (fun _ h=>h.1)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds
    (show (0:ℂ)∉E from fun h=>h.2 (Set.mem_singleton 0)))
  exact ⟨at0,r,hr,fun z hp hz eq=>h (by simpa using hz)
    ⟨eq,fun he => (norm_pos_iff.mp hp) (Set.mem_singleton_iff.mp he)⟩⟩

private theorem normalized_smooth (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ) :
    let bs := (0:ℂ)::tail
    ContDiff ℝ 1 (mixed bs (asComplex (harmonicTailInput ts bs n))) := by
  let bs := (0:ℂ)::tail
  exact contDiff_iff_contDiffAt.mpr (fun z =>
    (mixed_analyticAt ((ofRealCLM.analyticAt _).comp (harmonicTailInput_analytic ts bs n z)) bs).contDiffAt)

/-- For each normalized field the canonical count agrees with the local
index for every sufficiently small radius and sufficiently small regular
target. The targets and radii are independently free to tend to zero. -/
theorem eventually_normalized_disk_count (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) :
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    f 0=0 → ∀ k : ℤ, HasLocalIndex f k →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0<ε ∧ ∀ v : ℂ, ‖v‖<ε → IsRegularValue f v →
        wirtingerRegularCount f (normalizedDiskFiber ts tail n degree r v)=k := by
  dsimp only
  let f := mixed ((0:ℂ)::tail) (asComplex (harmonicTailInput ts (0::tail) n))
  intro at0 k hk
  have hi := isolated_from_finite (finite_normalized_tail_fiber ts tail n degree 0) at0
  filter_upwards [eventually_signed_regular_fiber (normalized_smooth ts tail n) hi hk] with r hr
  obtain ⟨ε,he,h⟩ := hr
  refine ⟨ε,he,fun v hv reg=>?_⟩
  obtain ⟨S,mem,cnt⟩ := h v hv reg
  have eq : normalizedDiskFiber ts tail n degree r v = S := Finset.ext
    (fun a=>(mem_normalizedDiskFiber ts tail n degree r v a).trans (mem a).symm)
  rw [eq,←cnt]
  exact (signedJacobian_sum_eq_wirtinger_cards f S (fun a ha=>reg a ((mem a).mp ha).2)).symm

/-- In this test there are at least three factors, the first coefficient
is zero, and every fiber used in the count is a canonical finite set. -/
def HigherNormalizedFiberBound : Prop :=
  ∀ (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ), 2≤tail.length → (∀ b∈tail, ‖b‖<1) →
    ∀ n : ℕ, ceiling (lift ts)<n → ∀ degree : ceiling (mixedTerms (0::tail) (lift ts))<n,
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    f 0=0 → ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0<ε → ∃ v : ℂ,
      ‖v‖<ε ∧ v≠0 ∧ IsRegularValue f v ∧
      -(bs.length:ℤ) ≤ wirtingerRegularCount f (normalizedDiskFiber ts tail n degree r v)

theorem mixedIndexBound_iff_higherNormalizedFiberBound :
    MixedIndexBound ↔ HigherNormalizedFiberBound := by
  constructor
  · intro bound ts tail _ hb n _ degree
    dsimp only
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (harmonicTailInput ts bs n))
    intro at0
    have hi := isolated_from_finite (finite_normalized_tail_fiber ts tail n degree 0) at0
    have adm : ∀ b∈bs,‖b‖<1 := by simpa [bs] using hb
    obtain ⟨k,hk,lb⟩ := bound _ bs (harmonicTailInput_analytic ts bs n 0) (by simp [bs]) adm hi
    apply Eventually.frequently
    filter_upwards [eventually_normalized_disk_count ts tail n degree at0 k hk] with r hr
    obtain ⟨δ,hδ,h⟩ := hr
    intro ε he
    obtain ⟨v,hv,hn,reg⟩ := exists_small_regular_value ((normalized_smooth ts tail n).differentiable (by decide)) (lt_min he hδ)
    exact ⟨v,(lt_min_iff.mp hv).1,hn,reg,(h v (lt_min_iff.mp hv).2 reg).symm ▸ lb⟩
  · intro test
    apply mixed_iff_zeroFirst.mpr
    intro U tail hU hb hi
    let bs := (0:ℂ)::tail
    by_cases small : bs.length≤2
    · exact mixed_bound_of_length_le_two hU (by simp [bs]) small (by simpa [bs] using hb) hi
    have high : 2≤tail.length := by
      simp only [bs,List.length_cons] at small
      omega
    obtain ⟨ts,K,inp,out,all⟩ := exists_index_preserving_harmonic_tail hU bs hi
    let n := K+1
    have less : K<n := Nat.lt_succ_self _
    have degree := out.trans_lt less
    obtain ⟨iso,same⟩ := all n less
    obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex (harmonicTailInput_analytic ts bs n 0) bs iso
    obtain ⟨r,good,δ,hδ,stable⟩ := ((test ts tail high hb n (inp.trans_lt less) degree iso.1).and_eventually
      (eventually_normalized_disk_count ts tail n degree iso.1 k hk)).exists
    obtain ⟨v,hv,_,reg,lb⟩ := good δ hδ
    exact ⟨k,(same k).mpr hk,(stable v hv reg) ▸ lb⟩

end MixedLoewner.HarmonicTail
