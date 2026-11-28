import MixedLoewner.AngularPolynomialFamily

/-! # Inner-circle estimates uniform over all Taylor truncations

A real multilinear coefficient of order j gives an angular polynomial with size
at most 4^j times the operator norm throughout the closed unit disk. For a
convergent formal Taylor series the resulting geometric majorant controls the
inner-circle approximation uniformly in the truncation degree.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators ComplexConjugate Topology
namespace MixedLoewner.Analytic

private theorem diagonalCoefficient_norm {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) (i : ℕ) :
    ‖diagonalCoefficients A i‖ ≤ 2^j * ‖A‖ := by
  classical
  let S := Finset.univ.filter (fun s : Finset (Fin j) => s.card = i)
  have hterm (s : Finset (Fin j)) : ‖A (s.piecewise (fun _ => 1) (fun _ => I))‖ ≤ ‖A‖ := by
    apply (A.le_opNorm _).trans
    have h (k : Fin j) : ‖s.piecewise (fun _ => (1:ℂ)) (fun _ => I) k‖ = 1 := by
      by_cases hk : k ∈ s <;> simp [Finset.piecewise,hk]
    simp [h]
  have hc : (S.card : ℝ) ≤ (2:ℝ)^j := by
    exact_mod_cast (show S.card ≤ (2:ℕ)^j by simpa [Fintype.card_finset] using S.card_le_univ)
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_card_nsmul S _ ‖A‖ (fun s _ => hterm s)).trans
    (by simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg A))

/-- A disk bound for an angular coefficient on any circle, including exterior circles. -/
theorem norm_coordinatePolynomial_diagonal_on_disk {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) (v : ℂ) :
    ‖(coordinatePolynomial j (diagonalCoefficients A)).eval v‖ ≤
      (4 * max 1 ‖v‖)^j * ‖A‖ := by
  let b := max 1 ‖v‖
  have hb : 0 ≤ b := le_trans zero_le_one (le_max_left _ _)
  have hx : ‖xPolynomial.eval v‖ ≤ b := by
    simp [xPolynomial,norm_mul]
    calc
      _ ≤ (2:ℝ)⁻¹ * (‖v‖ + ‖(1:ℂ)‖) := by gcongr; exact norm_add_le _ _
      _ ≤ b := by simp; dsimp [b]; linarith [le_max_left (1:ℝ) ‖v‖, le_max_right (1:ℝ) ‖v‖]
  have hy : ‖yPolynomial.eval v‖ ≤ b := by
    simp [yPolynomial,norm_mul]
    calc
      _ ≤ (2:ℝ)⁻¹ * (‖v‖ + ‖(1:ℂ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ b := by simp; dsimp [b]; linarith [le_max_left (1:ℝ) ‖v‖, le_max_right (1:ℝ) ‖v‖]
  simp only [coordinatePolynomial,eval_finset_sum,eval_mul,eval_C,eval_pow]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j+1)) : ‖diagonalCoefficients A i *
      (xPolynomial.eval v ^ i * yPolynomial.eval v ^ (j-i))‖ ≤ 2^j * ‖A‖ * b^j := by
    have hij : i ≤ j := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ (2^j * ‖A‖) * (b^i * b^(j-i)) := by
        gcongr
        exact diagonalCoefficient_norm A i
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hij]
  apply (Finset.sum_le_card_nsmul (Finset.range (j+1)) _ _ hterm).trans
  simp only [Finset.card_range,nsmul_eq_mul]
  have hcard : ((j+1:ℕ):ℝ) ≤ 2^j := by exact_mod_cast j.lt_two_pow_self
  calc
    _ ≤ (2:ℝ)^j * (2^j * ‖A‖ * b^j) := by gcongr
    _ = ((2:ℝ)^j * 2^j) * b^j * ‖A‖ := by ring
    _ = _ := by rw [←mul_pow,←mul_pow]; norm_num [b]

theorem norm_coordinatePolynomial_diagonal {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖(coordinatePolynomial j (diagonalCoefficients A)).eval v‖ ≤ 4^j * ‖A‖ := by
  simpa [max_eq_left hv] using norm_coordinatePolynomial_diagonal_on_disk A v

/-- Dehomogenize after separating the compulsory zeros at zero of the limiting
numerator. This equality holds at each finite truncation, when w is nonzero. -/
theorem angularPolynomial_div_pow {e N : ℕ} (he : e ≤ N) (cs : ℕ → ℕ → ℂ)
    (ρ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (angularPolynomial e N cs ρ).eval w / w^(N-e) =
      ∑ t ∈ Finset.range (N-e+1),
        ((ρ:ℂ)/w)^t * (coordinatePolynomial (e+t) (cs (e+t))).eval (w^2) := by
  simp only [angularPolynomial,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,eval_comp,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t < N-e+1 := Finset.mem_range.mp ht
  have h : N-e = N-(e+t)+t := by omega
  rw [h,pow_add,div_pow]
  field_simp
  ring

/-- Inner-circle approximation for the angular polynomials of *every* truncation
of a single convergent series, with one bound on ρ independent of N. -/
theorem angularTaylor_uniform_at_radius (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ N, e ≤ N → ∀ w : ℂ, ‖w‖ = s →
      ‖(angularPolynomial e N (fun j => diagonalCoefficients (p j)) ρ).eval w / w^(N-e) -
        (coordinatePolynomial e (diagonalCoefficients (p e))).eval (w^2)‖ < ε := by
  obtain ⟨C,r,hC,hr,hpbound⟩ := p.le_mul_pow_of_radius_pos hp
  let Q := 4 * max 1 (s^2)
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
  intro N hN w hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rwa [hw])
  have hq (j : ℕ) :
      ‖(coordinatePolynomial j (diagonalCoefficients (p j))).eval (w^2)‖ ≤ C*K^j := by
    calc
      _ ≤ Q^j * ‖p j‖ := by
        have h := norm_coordinatePolynomial_diagonal_on_disk (p j) (w^2)
        have hw2 : ‖w^2‖ = s^2 := (norm_pow w 2).trans (congrArg (·^2) hw)
        rw [hw2] at h
        exact h
      _ ≤ Q^j * (C*r^j) := by gcongr; exact hpbound j
      _ = _ := by dsimp [K]; rw [mul_pow]; ring
  have ha0 : 0 ≤ a ρ := by dsimp [a]; positivity
  have hterm (t : ℕ) :
      ‖((ρ:ℂ)/w)^(t+1) * (coordinatePolynomial (e+(t+1))
        (diagonalCoefficients (p (e+(t+1))))).eval (w^2)‖ ≤
        (C*K^e*a ρ) * ((1/2:ℝ)^t) := by
    simp only [norm_mul,norm_pow,norm_div,Complex.norm_real,hw]
    calc
      _ ≤ (‖ρ‖/s)^(t+1) * (C*K^(e+(t+1))) := by gcongr; exact hq _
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

/-- The form used for comparison on a strictly smaller angular circle. -/
theorem angularTaylor_uniform_in_degree (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) {s ε : ℝ} (hs : 0 < s) (_hs1 : s ≤ 1) (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ N, e ≤ N → ∀ w : ℂ, ‖w‖ = s →
      ‖(angularPolynomial e N (fun j => diagonalCoefficients (p j)) ρ).eval w / w^(N-e) -
        (coordinatePolynomial e (diagonalCoefficients (p e))).eval (w^2)‖ < ε :=
  angularTaylor_uniform_at_radius p hp e hs hε

end MixedLoewner.Analytic
