import MixedLoewner.TerminalRank

/-! # Recentered old-companion columns from the actual carried field -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- For an old companion of weight e(d−1)+rδ+n, its recentered derivative
rows have the exact old-column powers required in M5. All angular
coefficients are obtained from the same carried physical field. -/
theorem old_companion_readings {d r e δ n : ℕ} (hr : r < d) {a : ℝ} {b path : ℝ → ℝ}
    {Z : ℂ → ℝ} {Q : ℝ × ℝ → ℝ} (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (hQ : AnalyticAt ℝ Q (0,a)) (car : Carries b e (e+δ) (e*(d-1)+r*δ+n) a Z Q)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ Z (polyChart b e (e+δ) z))
    (j : ℕ) (hj : j ≤ r) :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧ C 0 = iteratedDeriv j (fun x => Q (0,x)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j Z (polyChart b e (e+δ) (t,path t)) =
        t^(e*(2*d-1)-e*(d+j)) * (t^n * (t^((r-j)*δ)*C t)) := by
  obtain ⟨C,hC,c0,fac⟩ := carried_descendant_trace hp p0 hQ car regular j
  refine ⟨C,hC,c0,?_⟩
  filter_upwards [fac,self_mem_nhdsWithin] with t ht hpos
  apply mul_left_cancel₀ (pow_ne_zero ((e+δ)*j) (ne_of_gt hpos))
  rw [ht,← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
  have eqExp : (e+δ)*j + (e*(2*d-1)-e*(d+j)) + n + (r-j)*δ = e*(d-1)+r*δ+n := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ d from hr)
    subst d
    subst r
    have s₁ : 2*(j+u+1+s)-1 = (j+u+1+s+j)+(u+s) := by omega
    have s₂ : j+u+1+s-1 = j+u+s := by omega
    rw [s₁,s₂,Nat.mul_add,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  rw [eqExp]

end
end MixedLoewner.RamifiedTrace
