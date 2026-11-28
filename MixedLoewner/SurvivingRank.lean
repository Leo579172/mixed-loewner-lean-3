import MixedLoewner.FineRankWeight
import MixedLoewner.RankFace

/-! # Passing from a computed M5 coefficient to an actual nonzero mode order -/
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Two analytic factorizations of one actual radial trace compare their
orders, even when the coefficient predicted by the coarser formula vanishes.
At the predicted nonzero order, its signed coefficient survives exactly. -/
theorem measured_order {a b : ℕ} {C D : ℝ → ℝ}
    (hC : AnalyticAt ℝ C 0) (hD : AnalyticAt ℝ D 0) (hd : D 0 ≠ 0)
    (same : (fun t : ℝ => t^a*C t) =ᶠ[𝓝[>] 0] fun t => t^b*D t) :
    a ≤ b ∧ (C 0 ≠ 0 → a=b ∧ C 0 = D 0) := by
  have early (i j : ℕ) (hi : i<j) (A B : ℝ → ℝ) (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
      (eq' : (fun t : ℝ => t^i*A t) =ᶠ[𝓝[>] 0] fun t => t^j*B t) : A 0 = 0 := by
    have fac : A =ᶠ[𝓝 0] fun t => t^(j-i)*B t := by
      apply analytic_germ_of_right ha ((analyticAt_id.pow _).mul hb)
      filter_upwards [eq',self_mem_nhdsWithin] with t h ht
      apply mul_left_cancel₀ (pow_ne_zero i (ne_of_gt ht))
      change t^i*A t=t^i*(t^(j-i)*B t)
      rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le]
    rw [fac.eq_of_nhds,zero_pow (Nat.sub_pos_of_lt hi).ne',zero_mul]
  have hab : a ≤ b := by
    by_contra! h
    exact hd (early b a h D C hD hC same.symm)
  refine ⟨hab,fun hc => ?_⟩
  have eqdeg : a=b := by
    by_contra h
    exact hc (early a b (lt_of_le_of_ne hab h) C D hC hD same)
  subst b
  refine ⟨rfl,(analytic_germ_of_right hC hD ?_).eq_of_nhds⟩
  filter_upwards [same,self_mem_nhdsWithin] with t h ht
  exact mul_left_cancel₀ (pow_ne_zero a (ne_of_gt ht)) h

/-- Given a matched actual nonzero rank at the issuing root, the two-column
bound for each active rank suffices for a signed cutoff face on every strict
child. The hypothesis on a rank coefficient is just its actual normalized
trace equality. In particular the higher ranks need no sign hypotheses. -/
theorem surviving_rank_face {I : Finset ℕ} {L low h ω δ η : ℕ} (hη : δ<η)
    (hlow : low ≤ L) (hL : L∈I) (m : ℕ → ℕ) (A B : ℕ → ℝ → ℝ)
    (ha : ∀ r∈I, AnalyticAt ℝ (A r) 0) (hb : ∀ r∈I, AnalyticAt ℝ (B r) 0)
    (active : ∀ r∈I, B r 0 ≠ 0) (witness : A L 0 ≠ 0)
    (bounds : ∀ r∈I, (fun t : ℝ => t^(min (h+(r+1)*δ) (ω-r*δ))*A r t) =ᶠ[𝓝[>] 0]
                     fun t => t^(m r)*B r t) :
    ∃ (p : Polynomial ℝ), p ≠ 0 ∧ p.natDegree ≤ L ∧
      (p.natDegree=L → p.leadingCoeff=A L 0 / (L.factorial:ℝ)) ∧
      ∃ b : ℕ, ∀ j, p.coeff j = if j∈I ∧ low ≤ j ∧ m j+η*j=b then B j 0/(j.factorial:ℝ) else 0 := by
  let W := fun r => m r+η*r
  let c := fun r => B r 0 / (r.factorial:ℝ)
  have order (r : ℕ) (hr : r∈I) := measured_order (ha r hr) (hb r hr) (active r hr) (bounds r hr)
  obtain ⟨top,sign⟩ := (order L hL).2 witness
  have later (r : ℕ) (hr : r∈I) (hl : L<r) : W L<W r := by
    have hh := higher_actual_weight (d:=0) (k:=0) hη hl le_rfl top.symm (order r hr).1
    simpa [W] using hh
  obtain ⟨b,p,_,coef,_,pn,pd,lead⟩ := cutoff_face hL hlow W c
    (fun r hr => div_ne_zero (active r hr) (by exact_mod_cast Nat.factorial_ne_zero r)) later
  exact ⟨p,pn,pd,fun deg => (lead deg).trans (by rw [sign]),b,coef⟩
end
end MixedLoewner.RamifiedTrace
