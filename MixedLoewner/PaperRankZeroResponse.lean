import MixedLoewner.RecenteredResponse
import MixedLoewner.ContinueProfile
import MixedLoewner.RamifiedF1Cap
/-! # The normalized rank-zero coefficient in (M2) -/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Moments

/-- At rank zero the monic orthogonal polynomial is one. For normalized
weights the exact input multiplier consequently equals the exponent of
the first input trace. -/
theorem inputMultiplier_rank_zero {d L : ℕ} (dim : L+0+1=d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (norm : ∑ i,w i=1) (E : ℝ) (bound : ((2*d-1:ℕ):ℝ)≤E) :
    inputMultiplier (L:=L) (r:=0) dim v w hv hw E bound = E-L := by
  have spec := (PureMode.pureIndicialMode (L:=L) (r:=0) dim v w hv hw E 0 bound).choose_spec
  have one := eq_one_of_monic_natDegree_zero spec.1 spec.2.1
  unfold inputMultiplier
  dsimp only
  rw [one]
  simp [weightedPair,norm,fallingFactor]

/-- Matching center values determine whether the rank-zero mode appears
at the full companion height, including a vanishing constant coefficient. -/
theorem rank_zero_height_comparison {a b : ℝ→ℝ} (ha : ContinuousAt a 0)
    (hb : ContinuousAt b 0) (nz : b 0≠0) {m n : ℕ}
    (eq : ∀ᶠ t : ℝ in 𝓝[>] 0,t^m*a t=t^n*b t) :
    m≤n ∧ (a 0 = if m=n then b 0 else 0) := by
  have pull (i j : ℕ) (hi : i≤j) (u v : ℝ→ℝ) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
      (h : ∀ᶠ t : ℝ in 𝓝[>] 0, t^i*u t=t^j*v t) : u 0=0^(j-i)*v 0 := by
    have con : ContinuousAt (fun t : ℝ=>t^(j-i)*v t) 0 := (continuousAt_id.pow _).mul hv
    apply tendsto_nhds_unique_of_eventuallyEq (hu.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      (con.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [h,self_mem_nhdsWithin] with t eq ht
    apply mul_left_cancel₀ (pow_ne_zero i (ne_of_gt ht))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi,eq]
  have mn : m≤n := by
    by_contra h
    have lt : n<m := Nat.lt_of_not_ge h
    have val := pull n m lt.le b a hb ha (eq.mono (fun _ hh=>hh.symm))
    exact nz (by simpa [zero_pow (Nat.sub_ne_zero_of_lt lt)] using val)
  refine ⟨mn,?_⟩
  have val := pull m n mn a b ha hb eq
  by_cases h : m=n
  · simpa [h] using val
  · simpa [h,zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne mn h))] using val

end MixedLoewner.RamifiedTrace
