import MixedLoewner.EqualFactors
import MixedLoewner.HolomorphicIndex

/-! # Simultaneous disk normalization of a list of admissible factors -/
noncomputable section
open Complex Filter Set
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- Disk automorphism induced on the factor coefficient by the coordinate map. -/
def diskShift (β γ : ℂ) : ℂ := (β+γ)/(1+γ*conj β)

theorem diskShift_data {β γ : ℂ} (hb : ‖β‖ < 1) (hg : ‖γ‖ < 1) :
    1+γ*conj β ≠ 0 ∧ ‖diskShift β γ‖ < 1 := by
  have hsq : normSq (1+γ*conj β) - normSq (β+γ) =
      (1-normSq β)*(1-normSq γ) := by
    simp [normSq_apply, mul_re, mul_im]
    ring
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at hsq
  have hb1 : 0 < 1-‖β‖^2 := by nlinarith [norm_nonneg β]
  have hg1 : 0 < 1-‖γ‖^2 := by nlinarith [norm_nonneg γ]
  have hlt : ‖β+γ‖ < ‖1+γ*conj β‖ := by nlinarith [mul_pos hb1 hg1, norm_nonneg (β+γ), norm_nonneg (1+γ*conj β)]
  have hn := (norm_nonneg _).trans_lt hlt
  exact ⟨norm_pos_iff.mp hn, by rw [diskShift,norm_div,div_lt_one hn]; exact hlt⟩

theorem diskShift_inverse {β γ : ℂ} (hb : ‖β‖ < 1) (hg : ‖γ‖ < 1) :
    diskShift β (diskShift (-β) γ) = γ := by
  have hm : ‖-β‖ < 1 := by simpa using hb
  have hn := (diskShift_data hm hg).1
  have hn' := (diskShift_data hb (diskShift_data hm hg).2).1
  unfold diskShift at hn' ⊢
  apply (div_eq_iff hn').mpr
  simp only [map_neg, mul_neg, ← sub_eq_add_neg] at hn ⊢
  field_simp [hn]
  ring

/-- Product of the scalar multipliers induced by a coordinate change. -/
def shiftCoefficientProduct (β : ℂ) (params : List ℂ) : ℂ := (params.map (fun γ => 1+γ*conj β)).prod

theorem shiftCoefficientProduct_ne_zero {β : ℂ} (hb : ‖β‖ < 1) (params : List ℂ)
    (hp : ∀ γ ∈ params, ‖γ‖ < 1) : shiftCoefficientProduct β params ≠ 0 := by
  induction params with
  | nil => simp [shiftCoefficientProduct]
  | cons γ tail ih =>
    simpa [shiftCoefficientProduct] using mul_ne_zero (diskShift_data hb (hp _ (by simp))).1
      (ih (fun γ hγ => hp γ (by simp [hγ])))

private theorem factor_comp_tilt {f : ℂ → ℂ} {β γ : ℂ} (hb : ‖β‖ < 1) (hg : ‖γ‖ < 1) (z : ℂ)
    (hf : DifferentiableAt ℝ f (tilt β z)) :
    factor γ (fun w => f (tilt β w)) z =
      (1+γ*conj β) * factor (diskShift β γ) f (tilt β z) := by
  have hbar : dbar (fun w => f (tilt β w)) z =
      conj β * dz f (tilt β z) + dbar f (tilt β z) := by
    have he := (hf.hasFDerivAt.comp z (tilt β).hasFDerivAt).fderiv
    change (fderiv ℝ (f ∘ tilt β) z 1 + I * fderiv ℝ (f ∘ tilt β) z I)/2 = _
    rw [he]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_wirtinger f _ (tilt β 1), fderiv_wirtinger f _ (tilt β I)]
    simp
    ring_nf
    simp [I_sq]
    ring
  rw [factor, dz_comp_tilt β z hf, hbar]
  simp only [factor, diskShift]
  field_simp [(diskShift_data hb hg).1]
  ring

private theorem factor_scale (c γ : ℂ) {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    factor γ (fun w => c * g w) z = c * factor γ g z := by
  have hd := (hg.hasFDerivAt.const_smul c).fderiv
  unfold factor dz dbar
  change (fderiv ℝ (fun w => c • g w) z 1 - I * fderiv ℝ (fun w => c • g w) z I)/2 + _ = _
  simp only [smul_eq_mul] at hd
  simp only [smul_eq_mul]
  rw [hd]
  simp [smul_eq_mul]
  ring

theorem mixed_comp_tilt {f : ℂ → ℂ} {β : ℂ} (hb : ‖β‖ < 1) (z : ℂ)
    (hf : AnalyticAt ℝ f (tilt β z)) (params : List ℂ) (hp : ∀ γ ∈ params, ‖γ‖ < 1) :
    mixed params (f ∘ tilt β) =ᶠ[𝓝 z] fun w =>
      shiftCoefficientProduct β params * mixed (params.map (diskShift β)) f (tilt β w) := by
  induction params with
  | nil => simp [mixed, shiftCoefficientProduct, Function.comp_def]
  | cons γ t ih =>
    let F := mixed (t.map (diskShift β)) f
    have hF : AnalyticAt ℝ F (tilt β z) := mixed_analyticAt hf _
    have he := ih (fun δ hδ => hp δ (by simp [hδ]))
    have hnear : ∀ᶠ w in 𝓝 z, AnalyticAt ℝ F (tilt β w) :=
      (tilt β).continuous.continuousAt.tendsto.eventually hF.eventually_analyticAt
    filter_upwards [he.fderiv (𝕜 := ℝ), hnear] with w hw hFw
    have he' : factor γ (mixed t (f ∘ tilt β)) w = factor γ (fun v => shiftCoefficientProduct β t * F (tilt β v)) w := by
      unfold factor dz dbar
      rw [hw]
    change factor γ (mixed t (f ∘ tilt β)) w =
      ((1+γ*conj β)*shiftCoefficientProduct β t)*factor (diskShift β γ) F (tilt β w)
    have hd : DifferentiableAt ℝ (fun v => F (tilt β v)) w := hFw.differentiableAt.comp w (tilt β).differentiableAt
    rw [he', factor_scale (shiftCoefficientProduct β t) γ hd,
      factor_comp_tilt hb (hp _ (by simp)) w hFw.differentiableAt]
    ring

/-- The collection of problems with the first coefficient equal to zero. -/
def ZeroFirstMixedIndexBound : Prop :=
  ∀ (u : ℂ → ℝ) (tail : List ℂ), AnalyticAt ℝ u 0 →
    (∀ γ ∈ tail, ‖γ‖ < 1) → IsolatedZero (mixed (0::tail) (asComplex u)) →
    ∃ k : ℤ, HasLocalIndex (mixed (0::tail) (asComplex u)) k ∧
      -((0::tail).length : ℤ) ≤ k

/-- For every list length it suffices to handle a zero leading parameter. -/
theorem mixed_iff_zeroFirst : MixedIndexBound ↔ ZeroFirstMixedIndexBound := by
  constructor
  · intro h u tail hu hp hz
    exact h u (0::tail) hu (by simp) (by
      intro γ hγ
      rcases List.mem_cons.mp hγ with he | hmem
      · simp [he]
      · exact hp γ hmem) hz
  intro h u params hu hne hp hz
  cases params with
  | nil => exact (hne rfl).elim
  | cons β tail =>
    let p := β::tail
    let t := tail.map (diskShift (-β))
    let q := (0:ℂ)::t
    have hb : ‖β‖ < 1 := hp _ (by simp)
    have hm : ‖-β‖ < 1 := by simpa using hb
    have hq : p.map (diskShift (-β)) = q := by simp [p,q,t,diskShift]
    have had : ∀ η ∈ q, ‖η‖ < 1 := by
      intro η hη
      rw [← hq] at hη
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hη
      exact (diskShift_data hm (hp γ hγ)).2
    have hback : q.map (diskShift β) = p := by
      rw [← hq,List.map_map]
      trans p.map id
      · apply List.map_congr_left
        intro γ hγ
        exact diskShift_inverse hb (hp γ hγ)
      · simp
    let F := mixed p (asComplex u)
    let v := u ∘ tilt β
    let C := shiftCoefficientProduct β q
    have hC : C ≠ 0 := shiftCoefficientProduct_ne_zero hb q had
    have hfu : AnalyticAt ℝ (asComplex u) 0 := (ofRealCLM.analyticAt _).comp hu
    have hF : AnalyticAt ℝ F 0 := mixed_analyticAt hfu p
    have hv : AnalyticAt ℝ v 0 :=
      (show AnalyticAt ℝ u (tilt β 0) by simpa using hu).comp ((tilt β).analyticAt 0)
    have he : mixed q (asComplex v) =ᶠ[𝓝 0] fun w => C * F (tilt β w) := by
      have hh := mixed_comp_tilt hb 0 (f := asComplex u) (by simpa using hfu) q had
      rw [hback] at hh
      exact hh
    have hzq : IsolatedZero (mixed q (asComplex v)) := by
      apply (isolatedZero_congr_germ he).mpr
      obtain ⟨h0,R,hR,hn⟩ := isolatedZero_comp_tilt (F := F) hz hb
      exact ⟨by simpa using congrArg (C * ·) h0,R,hR,fun z hz hs => mul_ne_zero hC (hn z hz hs)⟩
    obtain ⟨k,hk,hnum⟩ := h v t hv (fun γ hγ => had γ (List.mem_cons_of_mem _ hγ)) hzq
    have hscaled := (localIndex_congr_germ he).mp hk
    have hcomp : HasLocalIndex (F ∘ tilt β) k := by
      have hh := hasLocalIndex_const_mul (inv_ne_zero hC) hscaled
      simpa only [← mul_assoc, inv_mul_cancel₀ hC, one_mul] using hh
    exact ⟨k,(localIndex_comp_tilt hF hz hb k).mpr hcomp, by simpa [t] using hnum⟩

end MixedLoewner.Analytic
