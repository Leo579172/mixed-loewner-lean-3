import MixedLoewner.PositivePowers
import MixedLoewner.LocalIndex
import MixedLoewner.HarmonicGerm
import MixedLoewner.Homotopy

/-! # The coordinate change for a repeated Wirtinger factor -/

noncomputable section
open Complex Filter Set Metric
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- The real-linear coordinate map used to straighten a single repeated factor. -/
def tilt (β : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + (conj β) • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem tilt_apply (β z : ℂ) : tilt β z = z + conj β * conj z := rfl

theorem dz_comp_tilt {f : ℂ → ℂ} (β z : ℂ) (hf : DifferentiableAt ℝ f (tilt β z)) :
    dz (fun w => f (tilt β w)) z = factor β f (tilt β z) := by
  have he := (hf.hasFDerivAt.comp z (tilt β).hasFDerivAt).fderiv
  change (fderiv ℝ (f ∘ tilt β) z 1 - I * fderiv ℝ (f ∘ tilt β) z I)/2 = _
  rw [he]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_wirtinger f _ (tilt β 1), fderiv_wirtinger f _ (tilt β I)]
  simp [factor]
  ring_nf
  simp [I_sq]
  ring

/-- At an analytic germ, pullback by the coordinate map turns all the repeated
factors into pure derivatives. The germ equality suffices for every index. -/
theorem repeated_comp_tilt {f : ℂ → ℂ} (β z : ℂ) (hf : AnalyticAt ℝ f (tilt β z)) (d : ℕ) :
    mixed (List.replicate d 0) (f ∘ tilt β) =ᶠ[𝓝 z]
      (mixed (List.replicate d β) f) ∘ tilt β := by
  induction d with
  | zero => exact Filter.EventuallyEq.rfl
  | succ d ih =>
    let F := mixed (List.replicate d β) f
    have hF : AnalyticAt ℝ F (tilt β z) := mixed_analyticAt hf _
    have hdif : ∀ᶠ w in 𝓝 z, AnalyticAt ℝ F (tilt β w) :=
      (tilt β).continuous.continuousAt.tendsto.eventually hF.eventually_analyticAt
    filter_upwards [ih.fderiv (𝕜 := ℝ), hdif] with w hw hFw
    simp only [List.replicate_succ, mixed, Function.comp_apply]
    change dz _ w + 0 * dbar _ w = factor β F (tilt β w)
    rw [zero_mul, add_zero, ← dz_comp_tilt β w hFw.differentiableAt]
    unfold dz
    rw [hw]
    rfl

private theorem tilt_path_norm (β z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-‖β‖)*‖z‖ ≤ ‖tilt ((s:ℂ)*β) z‖ ∧
    ‖tilt ((s:ℂ)*β) z‖ ≤ (1+‖β‖)*‖z‖ := by
  let u := conj ((s:ℂ)*β) * conj z
  have hu : ‖u‖ ≤ ‖β‖*‖z‖ := by
    calc
      ‖u‖ = s * (‖β‖ * ‖z‖) := by simp [u, norm_mul, abs_of_nonneg hs.1, mul_assoc]
      _ ≤ 1 * (‖β‖ * ‖z‖) := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := one_mul _
  change (1-‖β‖)*‖z‖ ≤ ‖z+u‖ ∧ ‖z+u‖ ≤ (1+‖β‖)*‖z‖
  constructor
  · have ha := norm_add_le (z+u) (-u)
    simp at ha
    linarith
  · linarith [norm_add_le z u]

private theorem tilt_path_mem {β : ℂ} (hb : ‖β‖ < 1) {r R : ℝ} (hr : 0 < r)
    (hsmall : r < R/2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ sphere (0:ℂ) r) :
    0 < ‖tilt ((s:ℂ)*β) z‖ ∧ ‖tilt ((s:ℂ)*β) z‖ < R := by
  have hzr : ‖z‖ = r := by simpa using hz
  obtain ⟨lo, hi⟩ := tilt_path_norm β z hs
  rw [hzr] at lo hi
  refine ⟨lt_of_lt_of_le (mul_pos (by linarith) hr) lo, ?_⟩
  have hf : (1+‖β‖)*r < 2*r := mul_lt_mul_of_pos_right (by linarith) hr
  linarith

theorem isolatedZero_comp_tilt {F : ℂ → ℂ} (hz : IsolatedZero F)
    {β : ℂ} (hb : ‖β‖ < 1) : IsolatedZero (F ∘ tilt β) := by
  obtain ⟨h0, R, hR, hn⟩ := hz
  refine ⟨by simpa, R/2, half_pos hR, fun z hzp hs => ?_⟩
  have h := tilt_path_mem hb hzp hs (s := 1) (by simp) (z := z) (by simp)
  simp only [ofReal_one, one_mul] at h
  exact hn _ h.1 h.2

/-- The orientation-preserving real coordinate change preserves the winding index. -/
theorem localIndex_comp_tilt {F : ℂ → ℂ} (hF : AnalyticAt ℝ F 0) (hz : IsolatedZero F)
    {β : ℂ} (hb : ‖β‖ < 1) (k : ℤ) : HasLocalIndex F k ↔ HasLocalIndex (F ∘ tilt β) k := by
  obtain ⟨_, ρ, hρ, hn⟩ := hz
  obtain ⟨δ, hδ, hc⟩ := Metric.mem_nhds_iff.mp hF.eventually_continuousAt
  let R := min ρ δ
  have hR : 0 < R := lt_min hρ hδ
  have circles (r : ℝ) (hr : 0 < r) (hsmall : r < R/2) :
      circleWinding F r k ↔ circleWinding (F ∘ tilt β) r k := by
    let A (p : ℝ × ℂ) := tilt ((p.1:ℂ)*β) p.2
    let H (s : ℝ) (z : ℂ) := F (tilt ((s:ℂ)*β) z)
    have hA : Continuous A := continuous_snd.add
      ((continuous_conj.comp ((continuous_ofReal.comp continuous_fst).mul continuous_const)).mul
        (continuous_conj.comp continuous_snd))
    have hm {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {z : ℂ} (hzs : z ∈ sphere (0:ℂ) r) :
        0 < ‖A (s,z)‖ ∧ ‖A (s,z)‖ < R := tilt_path_mem hb hr hsmall hs hzs
    have hH : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) r) := by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact ((hc (by simpa using (hm hs hz).2.trans_le (min_le_right ρ δ) : A (s,z) ∈ ball 0 δ)).comp
        hA.continuousAt).continuousWithinAt
    have hN s hs z hz := hn (A (s,z)) (hm hs hz).1 ((hm hs hz).2.trans_le (min_le_left ρ δ))
    simpa [H, Function.comp_def] using circleWinding_iff_of_homotopy hr hH hN k
  constructor <;> rintro ⟨S,hS,hw⟩ <;>
    refine ⟨min S (R/2), lt_min hS (half_pos hR), fun r hr hs => ?_⟩
  · exact (circles r hr (lt_min_iff.mp hs).2).mp (hw r hr (lt_min_iff.mp hs).1)
  · exact (circles r hr (lt_min_iff.mp hs).2).mpr (hw r hr (lt_min_iff.mp hs).1)

/-- The pure analytic conjecture implies the conjectural lower bound when one
admissible factor is repeated any positive number of times. -/
theorem repeatedFactor_of_pure (hpure : PureIndexBound) {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    {β : ℂ} (hb : ‖β‖ < 1) (d : ℕ) (hd : 0 < d)
    (hiso : IsolatedZero (mixed (List.replicate d β) (asComplex u))) :
    ∃ k : ℤ, HasLocalIndex (mixed (List.replicate d β) (asComplex u)) k ∧ -(d : ℤ) ≤ k := by
  let F := mixed (List.replicate d β) (asComplex u)
  let v := u ∘ tilt β
  have hF : AnalyticAt ℝ F 0 := mixed_analyticAt ((ofRealCLM.analyticAt _).comp hu) _
  have hv : AnalyticAt ℝ v 0 := (show AnalyticAt ℝ u (tilt β 0) by simpa using hu).comp ((tilt β).analyticAt 0)
  have he : mixed (List.replicate d 0) (asComplex v) =ᶠ[𝓝 0] F ∘ tilt β :=
    repeated_comp_tilt β 0 (f := asComplex u) (by simpa using (show AnalyticAt ℝ (asComplex u) 0 from (ofRealCLM.analyticAt _).comp hu)) d
  let G := mixed (List.replicate d 0) (asComplex v)
  have hzG : IsolatedZero G := (isolatedZero_congr_germ he).mpr (isolatedZero_comp_tilt hiso hb)
  have hzconj : IsolatedZero (fun z => conj (G z)) := by
    obtain ⟨hzero,R,hR,hh⟩ := hzG
    exact ⟨by simp [hzero], R,hR, fun z hz hs => by simpa using hh z hz hs⟩
  have hpos : IsolatedZero (positivePowers d (asComplex v)) := by rw [pure_eq_conj]; exact hzconj
  obtain ⟨j, hj, hjd⟩ := hpure v d hv hd hpos
  rw [pure_eq_conj] at hj
  have hjG : HasLocalIndex G (-j) := by simpa using localIndex_conj hj
  have hjF := (localIndex_congr_germ he).mp hjG
  exact ⟨-j, (localIndex_comp_tilt hF hiso hb (-j)).mpr hjF, neg_le_neg hjd⟩

end MixedLoewner.Analytic
