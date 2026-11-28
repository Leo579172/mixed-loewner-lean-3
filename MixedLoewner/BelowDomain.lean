import MixedLoewner.CompanionReadings

/-! # Vanishing of inadmissibly early companion coefficients in an actual kernel -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- If the parent companion weight is earlier than the physical derivative
domain at rank r, Q^(r)(a) necessarily vanishes. Thus an old-column sign
witness cannot occur outside that domain. In particular this argument does
not normalize or invert a mixed Cauchy map at a negative order. -/
theorem below_domain_derivative_zero {d r e δ ω k : ℕ} (hr : r<d) (he : 0<e) (hk : e*(2*d-1) ≤ k)
    (early : ω < (e+δ)*r+(k-e*(d+r)))
    (v w : Fin d → ℝ) (hv : Function.Injective v) {a : ℝ} {b B path : ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (center : ∀ᶠ t in 𝓝[>] (0:ℝ), centerPoint e B t = polyChart b e (e+δ) (t,path t))
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    {Q : ℝ × ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,a))
    (car : Carries b e (e+δ) ω a (characteristicY v w (kernel v φ)) Q)
    (reg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ (characteristicY v w (kernel v φ)) (polyChart b e (e+δ) z)) :
    iteratedDeriv r (fun x => Q (0,x)) a = 0 := by
  obtain ⟨C,hC,val,measure⟩ := carried_descendant_trace hp p0 hQ car reg r
  obtain ⟨U,hU,rows⟩ := kernel_at_new_center hr he v w hv k hk hB V φ hV shape
  let N := (e+δ)*r+(k-e*(d+r))
  let R := nextOutput v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U
  have hR : AnalyticAt ℝ R 0 := by
    unfold R nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (centerMultiplier_analytic hB _ _).1 (hU i).1 _ _ _)).mul analyticAt_const
  have factor : C =ᶠ[𝓝 0] fun t => t^(N-ω)*R t := by
    apply analytic_germ_of_right hC ((analyticAt_id.pow _).mul hR)
    filter_upwards [rows,measure,center,self_mem_nhdsWithin] with t hs hm hc ht
    rw [← hc,hs.2,← mul_assoc,← pow_add] at hm
    apply mul_left_cancel₀ (pow_ne_zero ω (ne_of_gt ht))
    change t^ω*C t = t^ω*(t^(N-ω)*R t)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show ω ≤ N from early.le)]
    exact hm.symm
  rw [← val,factor.eq_of_nhds,zero_pow (show N-ω ≠ 0 by exact (Nat.sub_pos_of_lt early).ne'),zero_mul]

end
end MixedLoewner.RamifiedTrace
