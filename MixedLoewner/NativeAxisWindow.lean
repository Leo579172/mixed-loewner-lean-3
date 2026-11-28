import MixedLoewner.AxisAttachment

/-! # Real sheet values in a cone about the positive horizontal axis -/

noncomputable section
open Complex Filter Set
open scoped Topology

namespace MixedLoewner.PuiseuxSheets

/-- For all sufficiently small transverse slices, the real sheets tangent
to the positive horizontal axis give precisely the zeros in a fixed cone. -/
theorem axis_window (A : GermPair) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ ≤ R →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : ℝ,
        (∃ i ∈ A.P.system.realPacket 0 (A.P.e + 1), (A.P.system.sheets.get i (t : ℂ)).re = y) ↔
        |y| < t ^ A.P.e * δ ∧ realInput A.input ⟨t ^ A.P.e, y⟩ = 0 := by
  obtain ⟨R, hR, sites⟩ :=
    A.P.child_chart_sites A.realInputGerm (fun _ => 0) A.P.positive rfl 0
  refine ⟨R, hR, fun δ hδ hd => ?_⟩
  filter_upwards [sites δ hδ hd, self_mem_nhdsWithin] with t hw ht
  intro y
  have wpos : 0 < t ^ A.P.e := pow_pos (show 0 < t from ht) _
  have scaled : t ^ A.P.e * (y / t ^ A.P.e) = y := by field_simp [wpos.ne']
  have center : nextCenter (fun _ : ℕ => (0 : ℂ)) A.P.e 0 = 0 := by
    ext j
    simp [nextCenter]
  have window : y ∈ A.P.system.sliceSites 0 (A.P.e + 1) t ↔
      y / t ^ A.P.e ∈ Ioo (-δ) δ ∧ realInput A.input ⟨t ^ A.P.e, y⟩ = 0 := by
    simpa only [realCenter, mul_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_zero,
      center, chart_spatial_point, scaled, zero_sub] using hw (y / t ^ A.P.e)
  rw [← Finset.mem_image]
  change y ∈ A.P.system.sliceSites 0 (A.P.e + 1) t ↔ _
  rw [window]
  apply and_congr_left
  intro _
  rw [Set.mem_Ioo, lt_div_iff₀ wpos, div_lt_iff₀ wpos, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

end MixedLoewner.PuiseuxSheets
