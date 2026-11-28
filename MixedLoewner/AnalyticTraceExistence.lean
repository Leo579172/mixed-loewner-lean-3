import MixedLoewner.AnalyticTraceSeries

/-! # Solvability of the normalized ramified mixed trace system in analytic germs -/
open Filter FormalMultilinearSeries MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem represents_sum {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : Summable (fun n : ℕ => |a n| * ρ^n)) :
    Represents (fun t : ℝ => ∑' n, a n * t^n) a := by
  apply represents_iff.mpr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with t ht
  have ht' : |t| ≤ ρ := (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht : |t| < ρ).le
  apply Summable.hasSum
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ ha
  intro n
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht' n) (abs_nonneg _)

theorem Represents.eventuallyEq {a : ℕ → ℝ} {f g : ℝ → ℝ}
    (hf : Represents f a) (hg : Represents g a) : f =ᶠ[𝓝 0] g := by
  filter_upwards [represents_iff.mp hf, represents_iff.mp hg] with t ht hu
  exact ht.unique hu

theorem Represents.weightedSum {ι : Type*} [Fintype ι] {a : ι → ℕ → ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, Represents (f i) (a i)) (c : ι → ℝ) :
    Represents (fun t => ∑ i, c i*f i t) (fun n => ∑ i, c i*a i n) := by
  apply represents_iff.mpr
  filter_upwards [eventually_all.mpr fun i => represents_iff.mp (hf i)] with t H
  have hs := hasSum_sum (s := Finset.univ) (fun i _hi => (H i).mul_left (c i))
  convert hs using 1
  funext n
  simp [Finset.sum_mul, mul_assoc]

theorem Represents.commonGeometric {ι : Type*} [Fintype ι] {a : ι → ℕ → ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, Represents (f i) (a i)) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ i n, |a i n| ≤ A*R^n := by
  classical
  choose A R hA hR hb using fun i => (hf i).geometric
  let amax := 1 + ∑ i, A i
  let rmax := 1 + ∑ i, R i
  have hmax (F : ι → ℝ) (hF : ∀ i, 0 < F i) (i : ι) : F i ≤ 1 + ∑ j, F j :=
    le_trans (Finset.single_le_sum (fun j _ => (hF j).le) (Finset.mem_univ i)) (by linarith)
  have pos (F : ι → ℝ) (hF : ∀ i, 0 < F i) : 0 < 1 + ∑ i, F i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => (hF j).le))
  refine ⟨amax,rmax,pos A hA,pos R hR,fun i n => ?_⟩
  apply (hb i n).trans
  exact mul_le_mul (hmax A hA i) (pow_le_pow_left₀ (hR i).le (hmax R hR i) n)
    (pow_nonneg (hR i).le n) (le_trans (hA i).le (hmax A hA i))

/-- For arbitrary analytic trace data and unit multipliers, the normalized
differential equations hold as equalities of real analytic germs. -/
theorem analytic_mixed_trace {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (order : Fin d → ℕ) (S : ℕ) (horder : ∀ i, order i ≤ S)
    (E : ℝ) (hsE : ∀ i, (order i : ℝ) ≤ E)
    (H F : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0)
    (h₀ : ∀ i, H i 0 = 1) (hF : ∀ i, AnalyticAt ℝ (F i) 0) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0) ∧ ∀ row,
      (fun t => ∑ i, characteristicMatrix v weights r row i *
        normalizedIterate e E (H i) (U i) (order row) t) =ᶠ[𝓝 0] F row := by
  choose b hb using fun i => exists_represents (hH i)
  choose a ha using fun i => exists_represents (hF i)
  obtain ⟨A,R,hA,hR,boundsH⟩ := Represents.commonGeometric hb
  obtain ⟨D,Q,hD,hQ,boundsF⟩ := Represents.commonGeometric ha
  have b₀ (i : Fin d) : b i 0 = 1 := by
    have hh := (hb i).coeff_zero (fun _ => (1 : ℝ))
    change (ofScalars ℝ (b i)).coeff 0 = _ at hh
    simpa only [coeff_ofScalars, h₀] using hh
  have RB : 0 < max R Q := hR.trans_le (le_max_left _ _)
  obtain ⟨u,⟨solve, ρ,hρ,summ⟩,_⟩ := convergent_mixed_trace hr he v weights hv hw order S horder
    E hsE b b₀ (fun n i => a i n) hA RB hD.le
    (fun i n => (boundsH i n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le (le_max_left _ _) n) hA.le))
    (fun n i => (boundsF i n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hQ.le (le_max_right _ _) n) hD.le))
  let U := fun (i : Fin d) (t : ℝ) => ∑' n, u n i * t^n
  have hU (i : Fin d) : Represents (U i) (fun n => u n i) := represents_sum hρ (summ i)
  refine ⟨U,fun i => (hU i).analyticAt,fun row => ?_⟩
  have hh := Represents.weightedSum
    (fun i => represents_iterated e E (hb i) (hU i) (order row))
    (fun i => characteristicMatrix v weights r row i)
  have hcoeff (n : ℕ) : (∑ i, characteristicMatrix v weights r row i *
      iterated e E (b i) (fun j => u j i) (order row) n) = a row n :=
    congrFun (solve n) row
  simp only [hcoeff] at hh
  exact hh.eventuallyEq (ha row)

end
end MixedLoewner.RamifiedTrace
