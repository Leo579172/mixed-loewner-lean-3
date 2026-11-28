import MixedLoewner.BoundaryCrossingFormula

/-! # Existence of the upper displaced winding for periodic analytic germs -/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic

private theorem Lift.integer_increment {f v} (h : Lift f v 0 (2*π)) (hf : f (2*π) = f 0) :
    ∃ k : ℤ, v (2*π)-v 0 = 2*π*(k:ℝ) := by
  obtain ⟨hn,e⟩ := h.phase 0 ⟨le_rfl,two_pi_pos.le⟩
  have b := (h.phase (2*π) ⟨two_pi_pos.le,le_rfl⟩).2
  rw [hf] at b
  have hn' : (‖f 0‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have same : Circle.exp (v (2*π)) = Circle.exp (v 0) :=
    Subtype.ext (mul_left_cancel₀ hn' (b.symm.trans e))
  obtain ⟨n,he⟩ := Circle.exp_eq_exp.mp same
  exact ⟨n,by linarith⟩

theorem exists_displaced_winding {f : ℂ → ℂ}
    (hf : ∀ t ∈ Icc 0 (2*π), AnalyticAt ℂ f (t:ℂ))
    (h0 : f 0 ≠ 0) (hb : f ((2*π:ℝ):ℂ) ≠ 0)
    (seam : ∀ᶠ s : ℝ in 𝓝[>] 0, f ⟨2*π,s⟩ = f ⟨0,s⟩) :
    ∃ k : ℤ, ∀ᶠ s : ℝ in 𝓝[>] 0, angularWinding (fun t : ℝ => f ⟨t,s⟩) k := by
  obtain ⟨R⟩ := exists_boundary_removal hf h0 hb
  obtain ⟨v,w,_,lift,limit⟩ := boundary_argument_family R.zeros _
    (fun x hx => ((R.mem_zeros x).mp hx).1) R.regular R.nonzero R.factor
  let D := fun s => (w s (2*π)-w s 0)/(2*π)
  let L := (v (2*π)-v 0-π*∑ x ∈ R.zeros, (analyticMultiplicity f x:ℝ))/(2*π)
  have lim : Tendsto D (𝓝[>] 0) (𝓝 L) := limit.div_const _
  have close : ∀ᶠ s in 𝓝[>] (0:ℝ), D s ∈ Ioo (L-1/3) (L+1/3) :=
    lim (Ioo_mem_nhds (by linarith) (by linarith))
  have ints : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ k : ℤ, D s = (k:ℝ) := by
    filter_upwards [seam,lift] with s hs hw
    obtain ⟨k,e⟩ := hw.integer_increment hs
    exact ⟨k,(div_eq_iff two_pi_pos.ne').mpr (by linarith)⟩
  obtain ⟨s₀,near,n,e⟩ := (close.and ints).exists
  refine ⟨n,?_⟩
  filter_upwards [close,ints,lift] with s hs hz h
  obtain ⟨j,ej⟩ := hz
  have low : (n:ℝ) < (j:ℝ)+1 := by linarith [near.1,near.2,hs.1,hs.2]
  have high : (j:ℝ) < (n:ℝ)+1 := by linarith [near.1,near.2,hs.1,hs.2]
  have lo : n < j+1 := by exact_mod_cast low
  have hi : j < n+1 := by exact_mod_cast high
  have ee := (div_eq_iff two_pi_pos.ne').mp ej
  refine ⟨w s,h.cont,h.phase,?_⟩
  rw [show j=n by omega] at ee
  linarith

end MixedLoewner.Crossings
