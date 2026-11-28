import MixedLoewner.BoundedTangentTransfer

/-! # A Taylor series with zero lower coefficients from the initial physical weight -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open Characteristic

theorem GermPair.input_analytic (A : GermPair) : AnalyticAt ℝ (realInput A.input) 0 := by
  have emb : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
    ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
  exact (reCLM.analyticAt _).comp ((A.analyticInput.restrictScalars (𝕜:=ℝ)).comp_of_eq emb (by simp))

/-- If the initial prepared weight is at least the ramification times k, the
original input admits a convergent multilinear Taylor expansion zero below k.
The argument also covers nonsymmetric initial choices of Taylor coefficients. -/
theorem GermPair.input_series_of_initial_weight (A : GermPair) (k : ℕ)
    (weight : A.P.e*k ≤ A.P.system.chartWeight 0 A.P.e) :
    ∃ p : FormalMultilinearSeries ℝ ℂ ℝ, HasFPowerSeriesAt (realInput A.input) p 0 ∧
      ∀ j<k, p j=0 := by
  classical
  obtain ⟨p,hp⟩ := A.input_analytic
  have lower (j : ℕ) (hj : j<k) (z : ℂ) : p j (fun _ => z)=0 := by
    by_contra hn
    let test (n : ℕ) := ∃ v : ℂ, p n (fun _ => v)≠0
    have ex : ∃ n, test n := ⟨j,z,hn⟩
    let M := Nat.find ex
    have late : M≤j := Nat.find_min' ex ⟨z,hn⟩
    have low (a : ℕ) (ha : a<M) (v : ℂ) : p a (fun _=>v)=0 :=
      by_contra fun h => Nat.find_min ex ha ⟨v,h⟩
    have eq := (A.axis_mass_from_taylor (Filter.EventuallyEq.rfl) hp M low (Nat.find_spec ex)).2
    have m := (Nat.le_of_mul_le_mul_left (weight.trans_eq eq) A.P.positive)
    omega
  have zeros : p.partialSum k=0 := by
    funext z
    exact Finset.sum_eq_zero (fun j hj=>lower j (Finset.mem_range.mp hj) z)
  have hq := hp.sub (PowerSeriesJet.hasFPowerSeriesAt_partialSum p k)
  rw [zeros,sub_zero] at hq
  exact ⟨_,hq,fun j hj => by simp [PowerSeriesJet.truncate,hj]⟩

end MixedLoewner.PuiseuxSheets
