import MixedLoewner.NativeAxisWindow
import MixedLoewner.PreparedTangentShear

/-! # Capturing tangent sheets in a physical cone

The shear (x,y) ↦ (x + τy,y) moves the slices x = constant. Inside a
sufficiently narrow positive cone, the native horizontal coordinate x − τy
is positive and comparable to x. Thus every physical zero in that cone
is represented by a native real tangent sheet at a small positive parameter.
-/

noncomputable section
open Filter Set Complex
open scoped Topology

namespace MixedLoewner.PuiseuxSheets

theorem axis_physical_window (A : GermPair) (τ : ℝ) {F : ℂ → ℝ}
    (hA : realInput A.input =ᶠ[𝓝 0] F ∘ Characteristic.tangentShear τ)
    (Q : ℝ → Prop) (hq : ∀ᶠ t : ℝ in 𝓝[>] 0, Q t) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ ≤ R →
      ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ y : ℝ, |y| < x * δ → F ⟨x,y⟩ = 0 →
        ∃ t : ℝ, 0 < t ∧ Q t ∧ t ^ A.P.e = x - τ*y ∧
          ∃ i ∈ A.P.system.realPacket 0 (A.P.e+1),
            (A.P.system.sheets.get i (t : ℂ)).re = y := by
  obtain ⟨r, hr, window⟩ := axis_window A
  let c : ℝ := |τ| + 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min 1 (min (1/(2*c)) (r/2)), lt_min (by norm_num) (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ hδ hle
  have hδ₁ := hle.trans (min_le_left _ _)
  have hδ₂ := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ₃ := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hcoeff : |τ| * δ ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*c by positivity)).mp hδ₂
    dsimp [c] at h
    nlinarith
  obtain ⟨s, hs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((window r hr le_rfl).and hq)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hA
  have hp : 0 < s^A.P.e := pow_pos hs _
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show 0 < s^A.P.e / 2 by positivity)
    (show 0 < ε/3 by positivity))] with x hx'
  have hx : 0 < x := hx'.1
  have hxs : x < s^A.P.e / 2 := hx'.2.trans_le (min_le_left _ _)
  have hxε : x < ε/3 := hx'.2.trans_le (min_le_right _ _)
  intro y hy hF
  have hty : |τ*y| ≤ x/2 := calc
    |τ*y| = |τ| * |y| := abs_mul _ _
    _ ≤ |τ| * (x*δ) := mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
    _ = x * (|τ| * δ) := by ring
    _ ≤ x * (1/2) := mul_le_mul_of_nonneg_left hcoeff hx.le
    _ = x/2 := by ring
  obtain ⟨hlo,hhi⟩ := abs_le.mp hty
  let w := x-τ*y
  have hw : 0 < w := by dsimp [w]; linarith
  have hwlo : x/2 ≤ w := by dsimp [w]; linarith
  have hwhi : w < 2*x := by dsimp [w]; linarith
  let t := w ^ ((A.P.e : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hw _
  have hpow : t^A.P.e = w := Real.rpow_inv_natCast_pow hw.le A.P.positive.ne'
  have hts : t ≤ s := by
    by_contra! h
    have hh : s^A.P.e < t^A.P.e := pow_lt_pow_left₀ h hs.le A.P.positive.ne'
    rw [hpow] at hh
    linarith
  obtain ⟨hwindow,hQ⟩ := hsmall (show t ∈ Ioc 0 s from ⟨ht,hts⟩)
  refine ⟨t,ht,hQ,hpow,(hwindow y).mpr ⟨?_,?_⟩⟩
  · rw [hpow]
    calc
      |y| < x * δ := hy
      _ ≤ x * (r/2) := mul_le_mul_of_nonneg_left hδ₃ hx.le
      _ = (x/2)*r := by ring
      _ ≤ w*r := mul_le_mul_of_nonneg_right hwlo hr.le
  · rw [hpow]
    have hyx := hy.trans_le (show x * δ ≤ x by simpa using mul_le_mul_of_nonneg_left hδ₁ hx.le)
    have hz : dist (⟨w,y⟩ : ℂ) 0 < ε := by
      rw [dist_zero_right]
      calc
        ‖(⟨w,y⟩ : ℂ)‖ ≤ |w| + |y| := Complex.norm_le_abs_re_add_abs_im _
        _ < ε := by rw [abs_of_pos hw]; linarith
    have eq := hnear hz
    have shear : Characteristic.tangentShear τ ⟨w,y⟩ = ⟨x,y⟩ := by
      apply Complex.ext <;> simp [Characteristic.tangentShear_apply, w]
    exact eq.trans ((congrArg F shear).trans hF)

end MixedLoewner.PuiseuxSheets
