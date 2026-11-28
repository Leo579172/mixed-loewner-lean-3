import MixedLoewner.AutomaticRankModes
import Mathlib.Algebra.BigOperators.Fin

/-! # Uniqueness of physical waves reconstructed from their center traces -/
open Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- The positive characteristic abscissa parametrizes the whole germ of the
positive line, so matching along the center identifies ordinary waves. -/
theorem characteristicAbscissa_cancel {e : ℕ} (he : 0 < e) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (c : ℝ) {α : Type*} {f g : ℝ → α}
    (h : f ∘ characteristicAbscissa e c B =ᶠ[𝓝[>] 0] g ∘ characteristicAbscissa e c B) :
    f =ᶠ[𝓝[>] 0] g := by
  obtain ⟨b,b0,ban,bd,_,inv,powe⟩ := exists_characteristicCoordinate_inverse hB e he.ne' c
  let p := fun s : ℝ => s^(e:ℝ)⁻¹
  have hpos : 0 < (e:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr he)
  have pt : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    simpa [p,Real.zero_rpow hpos.ne'] using
      ((Real.continuous_rpow_const hpos.le).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have bt : Tendsto (fun s => b (p s)) (𝓝[>] 0) (𝓝 0) :=
    (b0 ▸ ban.continuousAt.tendsto).comp pt
  have hq : ContinuousAt (dslope b 0) 0 := by
    obtain ⟨A,hA⟩ := ban
    exact hA.has_fpower_series_dslope_fslope.analyticAt.continuousAt
  have qpos : 0 < dslope b 0 0 := by rw [dslope_same,bd.deriv]; norm_num
  have bpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < b (p s) := by
    filter_upwards [pt.eventually (hq.eventually (lt_mem_nhds qpos)),self_mem_nhdsWithin] with s hq hs
    have hh : p s * dslope b 0 (p s) = b (p s) := by simpa [b0] using sub_smul_dslope b 0 (p s)
    exact hh ▸ mul_pos (Real.rpow_pos_of_pos hs _) hq
  have hg := (tendsto_nhdsWithin_iff.mpr ⟨bt,bpos⟩).eventually h
  filter_upwards [hg,pt.eventually inv,bt.eventually powe,self_mem_nhdsWithin] with s hs hi hp hspos
  have heq : characteristicAbscissa e c B (b (p s)) = s := by
    change _ + _ = _
    rw [← hp,hi]
    exact Real.rpow_inv_natCast_pow (le_of_lt hspos) he.ne'
  simpa only [Function.comp_apply,heq] using hs

/-- All center-constructed nonzero difference waves, with zero waves for
absent ranks, sum to the original ordinary wave as an entire positive germ. -/
theorem telescoping_wave_germ {d e k : ℕ} (he : 0 < e) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (c : ℝ) (K : Fin (d+1) → ℝ → ℝ) (U φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (source : ∀ᶠ t in 𝓝[>] (0:ℝ), φ (characteristicAbscissa e c B t) = t^k * U t)
    (first : K 0 =ᶠ[𝓝 0] U) (last : K (Fin.last d) =ᶠ[𝓝 0] fun _ => 0)
    (modes : ∀ r, ∀ᶠ t in 𝓝[>] (0:ℝ), ψ r (characteristicAbscissa e c B t) =
      t^k*(K r.castSucc t - K r.succ t)) :
    φ =ᶠ[𝓝[>] 0] fun x => ∑ r, ψ r x := by
  apply characteristicAbscissa_cancel he hB c
  filter_upwards [source,nhdsWithin_le_nhds first,nhdsWithin_le_nhds last,eventually_all.mpr modes]
    with t hs hf hl hm
  simp only [Function.comp_apply,hs,hm,← Finset.mul_sum,Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ (fun i => K i t)
  have h₂ := Fin.sum_univ_castSucc (fun i => K i t)
  rw [hf] at h₁
  rw [hl] at h₂
  congr 1
  linarith

end
end MixedLoewner.RamifiedTrace
