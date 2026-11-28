import MixedLoewner.PhysicalZeroExit

/-! Changes of the real angular coordinate and of the two normalized
components at actual projected zeros. -/
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

private theorem affine_forward {a b x : ℝ} (ha : 0<a) :
    Tendsto (fun v => b+a*v) (𝓝[>] x) (𝓝[>] (b+a*x)) ∧
    Tendsto (fun v => b+a*v) (𝓝[<] x) (𝓝[<] (b+a*x)) := by
  have hc : Continuous (fun v : ℝ => b+a*v) := by fun_prop
  constructor
  · exact hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun y hy =>
      add_lt_add_left (mul_lt_mul_of_pos_left hy ha) b
  · exact hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun y hy =>
      add_lt_add_left (mul_lt_mul_of_pos_left hy ha) b

theorem crossingCharge_affine (g : ℝ → ℂ) (b : ℝ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    crossingCharge (fun v => g (b+a*v)) x = crossingCharge g (b+a*x) := by
  classical
  let f (v : ℝ) := b+a*v
  let h (y : ℝ) := -b/a+a⁻¹*y
  have hf := affine_forward (b:=b) (x:=x) ha
  have hr := affine_forward (b:= -b/a) (x:=f x) (inv_pos.mpr ha)
  have hfx : h (f x) = x := by unfold f h; field_simp; ring
  have hfh (y : ℝ) : f (h y) = y := by unfold f h; field_simp; ring
  change Tendsto h (𝓝[>] (f x)) (𝓝[>] (h (f x))) ∧ Tendsto h (𝓝[<] (f x)) (𝓝[<] (h (f x))) at hr
  rw [hfx] at hr
  have eqF {L M : Filter ℝ} (F : Tendsto f L M) (G : Tendsto h M L) :
      (∀ᶠ v in L, 0 < (g (f v)).re) ↔ ∀ᶠ y in M, 0 < (g y).re := by
    exact ⟨fun hh => (G.eventually hh).mono fun y hy => by simpa only [hfh] using hy,fun hh => F.eventually hh⟩
  have eqR := eqF hf.1 hr.1
  have eqL := eqF hf.2 hr.2
  unfold crossingCharge
  change _ * ((if ∀ᶠ v in 𝓝[>] x, 0 < (g (f v)).re then _ else _) -
    (if ∀ᶠ v in 𝓝[<] x, 0 < (g (f v)).re then _ else _)) = _
  by_cases rr : ∀ᶠ v in 𝓝[>] (f x), 0 < (g v).re <;> by_cases ll : ∀ᶠ v in 𝓝[<] (f x), 0 < (g v).re
  all_goals
    first | have rr' := eqR.mpr rr | have rr' := eqR.not.mpr rr
    first | have ll' := eqL.mpr ll | have ll' := eqL.not.mpr ll
    dsimp only [f] at rr ll rr' ll' ⊢
    simp only [rr,ll,rr',ll',if_true,if_false]

/-- Only a germ of positive scaling of the real component and a positive
scale of the companion at the zero are needed for a single charge. -/
theorem crossingCharge_scaled_germ {f g : ℝ → ℂ} {x : ℝ} {scale μ : ℝ}
    (hscale : 0<scale) (hμ : 0<μ) (hH : (fun y => (f y).re) =ᶠ[𝓝 x] fun y => scale*(g y).re)
    (hY : (f x).im=μ*(g x).im) : crossingCharge f x = crossingCharge g x := by
  have equiv {L : Filter ℝ} (hL : L ≤ 𝓝 x) : (∀ᶠ y in L, 0 < (f y).re) ↔ ∀ᶠ y in L, 0<(g y).re :=
    eventually_congr ((hH.filter_mono hL).mono (fun y h => by
      change (f y).re = scale*(g y).re at h
      simp only [h,mul_pos_iff_of_pos_left hscale]))
  have ER := equiv (nhdsWithin_le_nhds (s := Ioi x))
  have EL := equiv (nhdsWithin_le_nhds (s := Iio x))
  unfold crossingCharge
  simp only [hY,mul_pos_iff_of_pos_left hμ]
  by_cases rr : ∀ᶠ y in 𝓝[>] x, 0 < (g y).re <;> by_cases ll : ∀ᶠ y in 𝓝[<] x, 0 < (g y).re
  all_goals
    first | have rr' := ER.mpr rr | have rr' := ER.not.mpr rr
    first | have ll' := EL.mpr ll | have ll' := EL.not.mpr ll
    simp only [rr,ll,rr',ll',if_true,if_false]

/-- Exact transfer of the charge sum from angular zeros to the physical
transverse points. The equality for the real component is local and the
companion is only compared at those points. -/
theorem sum_charges_affine {g f : ℝ → ℂ} {a b : ℝ} (ha : 0<a) (S : Finset ℝ) {scale μ : ℝ}
    (hscale : 0<scale) (hμ : 0<μ)
    (realEq : ∀ x ∈ S, (fun v => (g (b+a*v)).re) =ᶠ[𝓝 x] fun v => scale*(f v).re)
    (compEq : ∀ x ∈ S, (g (b+a*x)).im=μ*(f x).im) :
    ∑ y ∈ S.image (fun v => b+a*v), crossingCharge g y = ∑ x ∈ S, crossingCharge f x := by
  classical
  have inj : Function.Injective (fun v : ℝ => b+a*v) :=
    fun _ _ h => mul_left_cancel₀ ha.ne' (add_left_cancel h)
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_congr rfl
  intro v hv
  rw [←crossingCharge_affine g b ha v]
  exact crossingCharge_scaled_germ hscale hμ (realEq v hv) (compEq v hv)

end MixedLoewner.Crossings
