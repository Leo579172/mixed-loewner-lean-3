import MixedLoewner.AngularTaylorInner
import MixedLoewner.AngularIndexInterval

/-! # Simultaneous angular estimates away from the characteristic points

The Laurent angular Taylor numerators approximate the initial form uniformly
on a whole closed annulus, for all truncation degrees, as the physical radius
shrinks. Thus every zero in a fixed compact subset disjoint from the limiting
characteristic points is excluded, uniformly in the truncation degree.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

theorem angularTaylor_uniform_on_annulus (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s S ε : ℝ} (hs : 0 < s) (_hS : 0 ≤ S) (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ N, e ≤ N → ∀ w : ℂ, s ≤ ‖w‖ → ‖w‖ ≤ S →
      ‖(angularPolynomial e N (fun j => diagonalCoefficients (p j)) ρ).eval w / w^(N-e) -
        (coordinatePolynomial e (diagonalCoefficients (p e))).eval (w^2)‖ < ε := by
  obtain ⟨C,r,hC,hr,hpbound⟩ := p.le_mul_pow_of_radius_pos hp
  let Q := 4 * max 1 (S^2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let K := Q*r
  have hK : 0 < K := by dsimp [K]; positivity
  let a := fun ρ : ℝ => ‖ρ‖/s*K
  have a0 : a 0 = 0 := by simp [a]
  have ac : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have ha : ∀ᶠ ρ in 𝓝 0, a ρ < 1/2 :=
    ac.eventually_lt continuousAt_const (by rw [a0]; norm_num)
  have hc : ∀ᶠ ρ in 𝓝 0, C*K^e*a ρ*2 < ε := by
    apply ContinuousAt.eventually_lt (g := fun _ => ε) _ continuousAt_const
    · simpa [a0] using hε
    · fun_prop
  filter_upwards [ha,hc] with ρ ha hc
  intro N hN w hlo hhi
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hs.trans_le hlo)
  have hq (j : ℕ) :
      ‖(coordinatePolynomial j (diagonalCoefficients (p j))).eval (w^2)‖ ≤ C*K^j := by
    calc
      _ ≤ Q^j * ‖p j‖ := by
        have h := norm_coordinatePolynomial_diagonal_on_disk (p j) (w^2)
        apply h.trans
        have hw2 : ‖w^2‖ ≤ S^2 := (norm_pow w 2).le.trans (pow_le_pow_left₀ (norm_nonneg _) hhi 2)
        dsimp [Q]
        gcongr
      _ ≤ Q^j * (C*r^j) := by gcongr; exact hpbound j
      _ = _ := by dsimp [K]; rw [mul_pow]; ring
  have ha0 : 0 ≤ a ρ := by dsimp [a]; positivity
  have hterm (t : ℕ) :
      ‖((ρ:ℂ)/w)^(t+1) * (coordinatePolynomial (e+(t+1))
        (diagonalCoefficients (p (e+(t+1))))).eval (w^2)‖ ≤
        (C*K^e*a ρ) * ((1/2:ℝ)^t) := by
    simp only [norm_mul,norm_pow,norm_div,Complex.norm_real]
    calc
      _ ≤ (‖ρ‖/s)^(t+1) * (C*K^(e+(t+1))) := by
        gcongr
        exact hq _
      _ = C*K^e*a ρ * (a ρ)^t := by simp only [a,mul_pow,pow_add,pow_one]; ring
      _ ≤ _ := by gcongr
  rw [angularPolynomial_div_pow hN _ ρ hw0,Finset.sum_range_succ']
  simp only [add_zero,pow_zero,one_mul,add_sub_cancel_right]
  change ‖(∑ t ∈ Finset.range (N-e), ((ρ:ℂ)/w)^(t+1) * (coordinatePolynomial (e+(t+1)) (diagonalCoefficients (p (e+(t+1))))).eval (w^2)) + (coordinatePolynomial e (diagonalCoefficients (p e))).eval (w^2) - (coordinatePolynomial e (diagonalCoefficients (p e))).eval (w^2)‖ < ε
  rw [add_sub_cancel_right]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range (N-e), (C*K^e*a ρ) * ((1/2:ℝ)^t) :=
      Finset.sum_le_sum fun t _ => hterm t
    _ = (C*K^e*a ρ) * ∑ t ∈ Finset.range (N-e), (1/2:ℝ)^t := (Finset.mul_sum _ _ _).symm
    _ ≤ (C*K^e*a ρ)*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ < ε := hc


/-- Relative Rouché comparison on any compact subset of a closed angular annulus
on which the initial polynomial is nonvanishing. All truncation orders work. -/
theorem angularTaylor_relative_on_compact (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s S : ℝ} (hs : 0 < s) (hS : 0 ≤ S) {K : Set ℂ} (hK : IsCompact K)
    (hlo : ∀ w ∈ K, s ≤ ‖w‖) (hhi : ∀ w ∈ K, ‖w‖ ≤ S)
    (hn : ∀ w ∈ K, (angularInitial e (fun j => diagonalCoefficients (p j))).eval w ≠ 0) :
    let cs := fun j => diagonalCoefficients (p j)
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ N, e ≤ N → ∀ w ∈ K,
      ‖(angularPolynomial e N cs ρ).eval w -
        w^(N-e)*(angularInitial e cs).eval w‖ <
      ‖w^(N-e)*(angularInitial e cs).eval w‖ := by
  dsimp only
  by_cases hne : K.Nonempty
  · let cs := fun j => diagonalCoefficients (p j)
    let Q := angularInitial e cs
    obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hne Q.continuous.norm.continuousOn
    have hε : 0 < ‖Q.eval u‖ := norm_pos_iff.mpr (hn u hu)
    filter_upwards [angularTaylor_uniform_on_annulus p hp e hs hS hε] with ρ hρ
    intro N hN w hw
    have hwn : w ≠ 0 := norm_pos_iff.mp (hs.trans_le (hlo w hw))
    have hwN := pow_ne_zero (N-e) hwn
    have hh := hρ N hN w (hlo w hw) (hhi w hw)
    have herr : ‖(angularPolynomial e N cs ρ).eval w / w^(N-e) - Q.eval w‖ < ‖Q.eval w‖ := by
      apply lt_of_lt_of_le _ (hmin hw)
      simpa only [cs,Q,angularInitial,eval_comp,eval_pow,eval_X] using hh
    have heq : (angularPolynomial e N cs ρ).eval w - w^(N-e)*Q.eval w =
        w^(N-e)*((angularPolynomial e N cs ρ).eval w / w^(N-e) - Q.eval w) := by field_simp
    change ‖(angularPolynomial e N cs ρ).eval w - w^(N-e)*Q.eval w‖ < ‖w^(N-e)*Q.eval w‖
    rw [heq,norm_mul,norm_mul]
    exact mul_lt_mul_of_pos_left herr (norm_pos_iff.mpr hwN)
  · exact Eventually.of_forall fun _ _ _ w hw => (hne ⟨w,hw⟩).elim

end MixedLoewner.Analytic
