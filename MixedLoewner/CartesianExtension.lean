import MixedLoewner.TaylorPolynomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

/-! A real analytic planar field has a holomorphic extension in its two
Cartesian coordinates. Complex multilinear extension of a Taylor coefficient
costs at most a factor of 2 per argument, hence preserves convergence. -/
noncomputable section
open Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

private def coordinateProjection {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : (ℂ × ℂ) →L[ℂ] ℂ :=
  if i ∈ s then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

private def coordinateBasis {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℂ :=
  if i ∈ s then 1 else I

def complexifySeries (p : FormalMultilinearSeries ℝ ℂ ℂ) :
    FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n =>
  ∑ s : Finset (Fin n), p n (coordinateBasis s) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (coordinateProjection s)

theorem complexifySeries_bound (p : FormalMultilinearSeries ℝ ℂ ℂ) (n : ℕ) :
    ‖complexifySeries p n‖ ≤ 2^n * ‖p n‖ := by
  have hb (s : Finset (Fin n)) : ‖p n (coordinateBasis s)‖ ≤ ‖p n‖ := by
    apply ((p n).le_opNorm _).trans
    have h (i : Fin n) : ‖coordinateBasis s i‖ = 1 := by
      by_cases hi : i ∈ s <;> simp [coordinateBasis, hi]
    simp [h]
  have hπ (s : Finset (Fin n)) (i : Fin n) : ‖coordinateProjection s i‖ = 1 := by
    by_cases hi : i ∈ s <;> simp [coordinateProjection,hi]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s : Finset (Fin n), ‖p n‖ := by
      apply Finset.sum_le_sum
      intro s _
      apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
      intro x
      simp only [ContinuousMultilinearMap.smul_apply,smul_eq_mul,norm_mul,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.mkPiAlgebra_apply,
        norm_prod]
      apply mul_le_mul (hb s) _ (by positivity) (norm_nonneg _)
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [hπ,one_mul] using (coordinateProjection s i).le_opNorm (x i)
    _ = _ := by simp [Fintype.card_finset]

theorem complexifySeries_real (p : FormalMultilinearSeries ℝ ℂ ℂ) (n : ℕ) (z : ℂ) :
    complexifySeries p n (fun _ => ((z.re : ℂ),(z.im : ℂ))) = p n (fun _ => z) := by
  classical
  let x : Fin n → ℂ := fun _ => z.re • (1:ℂ)
  let y : Fin n → ℂ := fun _ => z.im • I
  have hxy : (fun _ : Fin n => z) = x+y := by funext i; simp [x,y,Complex.real_smul]
  conv_rhs => rw [hxy,(p n).map_add_univ]
  simp only [complexifySeries,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousMultilinearMap.mkPiAlgebra_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  let a (i : Fin n) : ℝ := if i ∈ s then z.re else z.im
  have H : s.piecewise x y = fun i => a i • coordinateBasis s i := by
    funext i
    by_cases hi : i ∈ s <;> simp [a,coordinateBasis,Finset.piecewise,hi,x,y]
  rw [H,(p n).map_smul_univ,Complex.real_smul,Complex.ofReal_prod]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [a,coordinateProjection,hi]

theorem complexifySeries_radius (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius) :
    0 < (complexifySeries p).radius := by
  obtain ⟨C,r,hC,hr,hb⟩ := p.le_mul_pow_of_radius_pos hp
  let R : NNReal := ⟨(2*r)⁻¹,by positivity⟩
  have hR : (0 : ENNReal) < R := by
    apply ENNReal.coe_pos.mpr
    change 0 < (2*r)⁻¹
    positivity
  apply hR.trans_le ((complexifySeries p).le_radius_of_bound C _)
  intro n
  change ‖complexifySeries p n‖ * ((2*r)⁻¹)^n ≤ C
  calc
    _ ≤ (2^n * (C*r^n)) * ((2*r)⁻¹)^n := by
      gcongr
      exact (complexifySeries_bound p n).trans (mul_le_mul_of_nonneg_left (hb n) (by positivity))
    _ = C := by
      rw [inv_pow,mul_pow]
      field_simp
      ring

/-- Restriction to the real coordinate plane recovers the original function
on one neighborhood. The extension is jointly holomorphic in x and y. -/
theorem exists_cartesian_holomorphic_extension {f : ℂ → ℂ} (h : AnalyticAt ℝ f 0) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ z : ℂ in 𝓝 0, F ((z.re:ℂ),(z.im:ℂ)) = f z := by
  obtain ⟨p,hp⟩ := h
  let q := complexifySeries p
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall (complexifySeries_radius p hp.radius_pos)).analyticAt,?_⟩
  obtain ⟨R,hR⟩ := hp
  filter_upwards [EMetric.ball_mem_nhds (0:ℂ) hR.r_pos] with z hz
  change (∑' n, complexifySeries p n (fun _ => _)) = f z
  simp only [complexifySeries_real]
  simpa only [zero_add] using (hR.hasSum hz).tsum_eq

end MixedLoewner.Analytic
