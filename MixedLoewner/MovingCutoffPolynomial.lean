import MixedLoewner.TerminalWaveAllRanks
import MixedLoewner.RamifiedF1Cap
import MixedLoewner.PolynomialDrift
import MixedLoewner.OrderedPolynomialSites

/-! The polynomial in (M4) of the all-order manuscript. At a tie one
polynomial contains both the residual-input and old-companion contributions.
Its derivative is the sum required by the signed drift step. Its value at a
child is the coefficient used in the analytic recentering theorem (M6). -/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology BigOperators
open scoped Polynomial
namespace MixedLoewner.RamifiedTrace
open Characteristic

/-- The possibly inactive coefficient multiplying the derivative of the
genuine input at the chosen cutoff. -/
def cutoffInputScale {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) : ℝ :=
  correctedRankCoefficient k e δ h n v w hv hw 1 0

theorem cutoffInputScale_nonneg {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) :
    0≤cutoffInputScale k e δ h n v w hv hw := by
  unfold cutoffInputScale correctedRankCoefficient
  dsimp only
  simp only [ite_self,add_zero,mul_one]
  split
  · exact (inputMultiplier_pos _ _ _ _ _ _ _).le
  · exact le_rfl

theorem cutoffInputScale_pos_iff {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) :
    0<cutoffInputScale k e δ h n v w hv hw ↔ h+(k.val+1)*δ≤n := by
  unfold cutoffInputScale correctedRankCoefficient
  dsimp only
  simp only [ite_self,add_zero,mul_one]
  split <;> rename_i he
  · simp [he,inputMultiplier_pos]
  · simp [he]

/-- The entire next comparison, retaining both terms at equality of weights. -/
def movingCutoffPolynomial {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q : ℝ[X]) : ℝ[X] :=
  C (cutoffInputScale k e δ h n v w hv hw) * (derivative^[d-1-k.val]) F +
    (if n≤h+(k.val+1)*δ then (derivative^[k.val]) Q else 0)

/-- The first possible drift after differentiating the comparison. -/
def movingCutoffDrift (k δ h n : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  if n≤h+(k+1)*δ then (derivative^[k+1]) Q else 0

theorem movingCutoffPolynomial_eval {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q : ℝ[X]) (a : ℝ) :
    (movingCutoffPolynomial k e δ h n v w hv hw F Q).eval a =
      correctedRankCoefficient k e δ h n v w hv hw
        (iteratedDeriv (d-1-k.val) F.eval a) (iteratedDeriv k.val Q.eval a) := by
  simp only [movingCutoffPolynomial,cutoffInputScale,correctedRankCoefficient,
    eval_add,eval_mul,eval_C,Crossings.iterated_polynomial_eval]
  split_ifs <;> simp

/-- If the last true primitive equals a positive multiple of the fitted
input derivative, (M4) supplies its nonnegative multiple plus the actual
old-companion drift in one polynomial identity. -/
theorem movingCutoffPolynomial_derivative {d : ℕ} (k : Fin d) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q A : ℝ[X]) (s : ℝ) (hs : 0<s)
    (fit : A=C s * (derivative^[d-k.val]) F) :
    let α := cutoffInputScale k e δ h n v w hv hw / s
    0≤α ∧ (movingCutoffPolynomial k e δ h n v w hv hw F Q).derivative =
      C α*A+movingCutoffDrift k.val δ h n Q := by
  dsimp only
  refine ⟨div_nonneg (cutoffInputScale_nonneg ..) hs.le,?_⟩
  rw [fit, ←mul_assoc,←C_mul, div_mul_cancel₀ _ hs.ne']
  simp only [movingCutoffPolynomial,movingCutoffDrift,derivative_add,derivative_C_mul,
    show d-k.val=(d-1-k.val)+1 by have := k.isLt; omega,Function.iterate_succ_apply']
  split <;> simp_all

theorem movingCutoffDrift_degree_le (k δ h n : ℕ) (Q : ℝ[X]) :
    (movingCutoffDrift k δ h n Q).natDegree ≤ Q.natDegree-(k+1) := by
  unfold movingCutoffDrift
  split
  · exact natDegree_iterate_derivative _ _
  · simp

private theorem iterate_derivative_leading_sign (Q : ℝ[X]) (j : ℕ) (hj : j≤Q.natDegree) :
    ((derivative^[j]) Q).natDegree=Q.natDegree-j ∧
    (0<((derivative^[j]) Q).leadingCoeff ↔ 0<Q.leadingCoeff) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hd,hs⟩ := ih (by omega)
    have pos : 0<((derivative^[j]) Q).natDegree := by omega
    have castpos : (0:ℝ)<((derivative^[j]) Q).natDegree := by exact_mod_cast pos
    obtain ⟨deg,lc⟩ := PolynomialSites.derivative_degree_lc pos
    rw [Function.iterate_succ_apply',deg,lc,hd] at *
    exact ⟨by omega,(mul_pos_iff_of_pos_right castpos).trans hs⟩

/-- A nonzero drift reaching the largest possible degree has exactly the
issuer's sign whenever the old companion has that sign at its maximal degree. -/
theorem movingCutoffDrift_full_sign (k δ h n L : ℕ) (Q : ℝ[X]) (s : Bool)
    (deg : Q.natDegree≤L) (sign : Q.natDegree=L → decide (0<Q.leadingCoeff)=s)
    (nonzero : movingCutoffDrift k δ h n Q≠0)
    (full : (movingCutoffDrift k δ h n Q).natDegree=L-(k+1)) :
    decide (0<(movingCutoffDrift k δ h n Q).leadingCoeff)=s := by
  by_cases active : n≤h+(k+1)*δ
  · simp only [movingCutoffDrift,if_pos active] at *
    have inside : k+1≤Q.natDegree := by
      by_contra! lt
      exact nonzero (iterate_derivative_eq_zero lt)
    obtain ⟨hd,hs⟩ := iterate_derivative_leading_sign Q (k+1) inside
    by_cases hpos : 0<Q.leadingCoeff
    · simpa only [decide_eq_true (hs.mpr hpos),decide_eq_true hpos] using sign (by omega)
    · simpa only [decide_eq_false (fun h => hpos (hs.mp h)),decide_eq_false hpos] using sign (by omega)
  · simp [movingCutoffDrift,active] at nonzero

/-- The measured comparison polynomial issues its actual numerical value at a
child site, simultaneously fixing the sign at full rank on every strictly
finer scale and for every lower cutoff of the descendant's matched kernel. -/
theorem movingCutoffPolynomial_child_transfer {d e δ h n s : ℕ} (L : Fin d) (hs : s≤L.val) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b path : ℝ→ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (f q : ℝ[X]) (face : ∀ x, G (0,x)=f.eval x) (oldFace : ∀ x, Q (0,x)=q.eval x) :
    let B := shiftedHeight b path δ
    let c := (movingCutoffPolynomial L e δ h n v w hv hw f q).eval a
    c≠0 → ∃ ψ W : Fin d→ℝ→ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v ψ) (centerPoint e B t)=0) ∧
      (∀ j<s, ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w ψ j e B t=0) ∧
      ∀ η, δ<η → ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤L.val ∧
        (P.natDegree=L.val → P.leadingCoeff=c/(L.val.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A := by
  dsimp only
  rw [movingCutoffPolynomial_eval]
  rw [←show (fun x=> G (0,x))=f.eval from funext face,
      ←show (fun x=> Q (0,x))=q.eval from funext oldFace]
  exact corrected_terminal_companion_at_cutoff L hs he hδ v w hv hw hb hp pa hU zero φ V hV shape hG hQ input prev

end MixedLoewner.RamifiedTrace
