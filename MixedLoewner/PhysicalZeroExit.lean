import MixedLoewner.RamifiedF1Cap

/-! # The physical rank-zero terminal at an arbitrary polynomial face root -/
noncomputable section
open Polynomial Set Filter Metric MixedLoewner.PolynomialSites
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

private theorem sameSign {x y : ℝ} (h : 0 < x*y) : posSign x = posSign y := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · simp [posSign,hx,hy]
  · simp [posSign,not_lt_of_gt hx,not_lt_of_gt hy]

/-- All sufficiently small packet radii work. The endpoint signs and the
parity in the terminal assignment are computed from the divisor polynomial.
The actual branch count can replace its multiplicity whenever the two have
the same parity. -/
theorem zero_exit_profile {H Z : ℝ × ℝ → ℝ} {a : ℝ} (hH : AnalyticAt ℝ H (0,a))
    (hZ : AnalyticAt ℝ Z (0,a)) (P : ℝ[X]) (hp : P ≠ 0)
    (h0 : (fun w => H (0,w)) =ᶠ[𝓝 a] P.eval) (hz : Z (0,a) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ S : Finset ℝ,
      (∀ x, x ∈ S ↔ x ∈ Ioo (a-r) (a+r) ∧ H (t,x)=0) ∧
      ∀ n : ℕ, n%2 = P.rootMultiplicity a%2 →
        ∑ x ∈ S, crossingCharge (physicalPair H Z t) x =
          ChartAssembly.alternating n (posSign (unitValue P a)) (posSign (Z (0,a))) := by
  let u := unitValue P a
  let q := Z (0,a)
  let m := P.rootMultiplicity a
  have hu : u ≠ 0 := unitValue_ne hp a
  have hlim : Tendsto (fun v : ℝ => ((0,v):ℝ × ℝ)) (𝓝 a) (𝓝 (0,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hU : ∀ᶠ y in 𝓝 a, 0 < (reduced P a).eval y*u :=
    continuousAt_const.eventually_lt ((reduced P a).continuous.continuousAt.mul continuousAt_const) (mul_self_pos.mpr hu)
  have hZn : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0 < Z z*q :=
    continuousAt_const.eventually_lt (hZ.continuousAt.mul continuousAt_const) (mul_self_pos.mpr hz)
  have hall := h0.and (hU.and (hlim.eventually (hH.eventually_analyticAt.and (hZ.eventually_analyticAt.and hZn))))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  filter_upwards [hpos,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hsmall
  let L := a-r
  let R := a+r
  have hLR : L ≤ R := by dsimp [L,R]; linarith
  have data (x : ℝ) (hx : x ∈ Icc L R) := hball (y:=x) (by
    rw [Real.dist_eq,abs_lt]; dsimp [L,R] at hx; constructor <;> linarith [hx.1,hx.2] : dist x a < ε)
  have dL := data L (left_mem_Icc.mpr hLR)
  have dR := data R (right_mem_Icc.mpr hLR)
  have hunitR := sameSign dR.2.1
  have hunitL := sameSign dL.2.1
  have Pl : H (0,L) = (-r)^m*(reduced P a).eval L := by
    rw [show H (0,L) = P.eval L from dL.1,eval_from_unit P a]; simp [L,m]
  have Pr : H (0,R) = r^m*(reduced P a).eval R := by
    rw [show H (0,R) = P.eval R from dR.1,eval_from_unit P a]; simp [R,m]
  have hln : H (0,L) ≠ 0 := Pl ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hr.ne')) (left_ne_zero_of_mul dL.2.1.ne')
  have hrn : H (0,R) ≠ 0 := Pr ▸ mul_ne_zero (pow_ne_zero _ hr.ne') (left_ne_zero_of_mul dR.2.1.ne')
  have sR : posSign (H (0,R)) = posSign u := by rw [Pr,←hunitR]; simp only [posSign,mul_pos_iff_of_pos_left (pow_pos hr _)]
  have sL : posSign (H (0,L)) = if m%2=1 then !posSign u else posSign u := by
    rw [Pl,←hunitL]
    split_ifs with hodd
    · have neg := (Nat.odd_iff.mpr hodd).pow_neg (neg_lt_zero.mpr hr)
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul dL.2.1.ne') with h|h
      · simp [posSign,not_lt_of_gt h,mul_pos_of_neg_of_neg neg h]
      · simp [posSign,h,not_lt_of_gt (mul_neg_of_neg_of_pos neg h)]
    · have he : Even m := Nat.even_iff.mpr (by omega)
      simp only [posSign,mul_pos_iff_of_pos_left (he.pow_pos (neg_ne_zero.mpr hr.ne'))]
  have hsY : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Icc L R, 0 < Z (t,x)*q := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have dat := data x hx
    exact continuousAt_const.eventually_lt (dat.2.2.2.1.continuousAt.mul continuousAt_const) dat.2.2.2.2
  have hHt := angular_slice_uniform (fun x hx => (data x hx).2.2.1)
  have hZt := angular_slice_uniform (fun x hx => (data x hx).2.2.2.1)
  filter_upwards [nhdsWithin_le_nhds hHt,nhdsWithin_le_nhds hZt,nhdsWithin_le_nhds hsY,
    nhdsWithin_le_nhds (profile_endpoint dL.2.2.1.continuousAt rfl hln),
    nhdsWithin_le_nhds (profile_endpoint dR.2.2.1.continuousAt rfl hrn)]
    with t hHt hZt hY htL htR
  have hA : AnalyticOnNhd ℝ (physicalPair H Z t) (Icc L R) := fun x hx => physicalPair_analytic (hHt x hx) (hZt x hx)
  have sR' := (sameSign htR).trans sR
  have sL' := (sameSign htL).trans sL
  have eL := left_ne_zero_of_mul htL.ne'
  have eR := left_ne_zero_of_mul htR.ne'
  obtain ⟨S,hs⟩ := Analytic.real_analytic_projection_zeros hLR hA eR
  refine ⟨S,hs,fun n hn => ?_⟩
  have hsg (x : ℝ) (hx : x ∈ S) : (0 < (physicalPair H Z t x).im) ↔ posSign q = true := by
    have h := sameSign (hY x (Ioo_subset_Icc_self ((hs x).mp hx).1))
    rw [←h]; simp [physicalPair,posSign]
  have hends : posSign (H (t,L)) = if n%2=1 then !posSign (H (t,R)) else posSign (H (t,R)) := by
    rw [sL',sR',hn]
  have h := zero_exit_charge (physicalPair H Z t) S hLR hA.continuousOn eL eR hs (posSign q) hsg n hends
  change ∑ x ∈ S, crossingCharge (physicalPair H Z t) x = ChartAssembly.alternating n (posSign u) (posSign q)
  exact h.trans (congrArg (fun b => ChartAssembly.alternating n b (posSign q)) sR')

end MixedLoewner.Crossings
