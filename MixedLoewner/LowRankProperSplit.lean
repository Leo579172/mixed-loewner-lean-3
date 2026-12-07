import MixedLoewner.MeasuredPrimitiveSteps
import MixedLoewner.LowRankMovingPolynomial

/-! # The retained cutoff induction on a measured separating chart

The chart supplies fitted input and companion polynomials, their smaller-child
assignments, and preservation of the fit under absorption. The signed
inequalities and termination at arbitrary assigned rank are consequences. -/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Drift PolynomialSites RamifiedTrace

variable {d : ℕ} {D : MeasuredChart} {Y : ℂ → ℝ} {t : ℝ} {L : ℕ} {w : Bool}
variable {W : MeasuredChart → ℕ → Bool → Prop}

/-- All data here are at one cutoff of (M4). The analytic part has to supply
profiles, witness transport, and the updated fit when a pure comparison occurs. -/
structure RetainedFittedComparison (R : ℕ) (D : MeasuredChart) (W : MeasuredChart → ℕ → Bool → Prop)
    (Ready : ℕ → ℝ[X] → (ℝ → SiteKind) → Prop) (L : ℕ) (w : Bool)
    (v μ : Fin d → ℝ) (hv : Function.Injective v) (hμ : ∀ i, 0<μ i)
    (k : Fin d) (A : ℝ[X]) (kind : ℝ → SiteKind) where
  e : ℕ
  δ : ℕ
  h : ℕ
  n : ℕ
  F : ℝ[X]
  Q : ℝ[X]
  s : ℝ
  scalePositive : 0<s
  previous : A=Polynomial.C s * (derivative^[d-k.val]) F
  degree : Q.natDegree≤L
  topSign : Q.natDegree=L → posSign Q.leadingCoeff=w
  retained : k.val≤R
  angularActive : cutoffInputScale_lowRank R k retained e δ h n v μ hv hμ=0 →
    (derivative^[k.val]) Q ≠ 0
  exitAt : let B := movingCutoffPolynomial_lowRank R k retained e δ h n v μ hv hμ F Q
    B≠0 → ∀ a, kind a=.common → B.rootMultiplicity a=0 → k.val<(D.child a).oddCount →
      W (D.child a) k.val (posSign (unitValue B a))
  childAt : let B := movingCutoffPolynomial_lowRank R k retained e δ h n v μ hv hμ F Q
    let driftPoly := movingCutoffDrift k.val δ h n Q
    driftPoly≠0 → ∀ a, kind a=.common → 0<B.rootMultiplicity a →
      driftPoly.rootMultiplicity a<A.rootMultiplicity a → k.val+driftPoly.rootMultiplicity a+1<(D.child a).oddCount →
      W (D.child a) (k.val+driftPoly.rootMultiplicity a+1) (posSign (unitValue driftPoly a))
  absorb : let B := movingCutoffPolynomial_lowRank R k retained e δ h n v μ hv hμ F Q
    0<cutoffInputScale_lowRank R k retained e δ h n v μ hv hμ → movingCutoffDrift k.val δ h n Q=0 →
      Ready (k.val+1) B (fun a => nextKind (kind a) (B.rootMultiplicity a))

/-- Finish (1) on a proper split. `choose` requests only the analytic data for
the current fit. Positive primitive steps strictly decrease the remaining
number of cutoffs. -/
theorem proper_split_from_retained_comparisons (R : ℕ)
    (Ready : ℕ → ℝ[X] → (ℝ → SiteKind) → Prop)
    {v μ : Fin d → ℝ} (hv : Function.Injective v) (hμ : ∀ i, 0<μ i)
    (unit : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (grants : D.ChildGrants W Y t L) (rank : 0<L) (dim : L≤d)
    (terminal : ∀ A kind, Ready L A kind → ∀ a, kind a=.common →
      L<(D.child a).oddCount → W (D.child a) L w)
    (choose : ∀ (k : Fin d) (A : ℝ[X]) (kind : ℝ → SiteKind),
      0<k.val → k.val<L → Ready k.val A kind →
      Nonempty (RetainedFittedComparison R D W Ready L w v μ hv hμ k A kind))
    {G : ℝ[X]} {c : ℝ} (positive : 0<c) (prim : G.derivative=Polynomial.C c*D.face)
    (first : D.measure Y t=1+∑ a ∈ G.roots.toFinset, ((D.child a).measure Y t-1))
    (start : Ready 1 G (firstKind G)) : D.SliceCap Y t L w := by
  have close (N : ℕ) : ∀ k A kind, N=L-k → 0<k → k≤L → Ready k A kind →
      PrimitiveRow D Y t k A kind → D.SliceCap Y t L w := by
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro k A kind rem hk hL ready row
      by_cases endRank : k=L
      · subst k
        exact row.stop unit grants hk le_rfl (fun _ => rfl) (terminal A kind ready)
      have earlier : k<L := by omega
      let r : Fin d := ⟨k,by omega⟩
      obtain ⟨z⟩ := choose r A kind hk earlier ready
      let B := movingCutoffPolynomial_lowRank R r z.retained z.e z.δ z.h z.n v μ hv hμ z.F z.Q
      let driftPoly := movingCutoffDrift k z.δ z.h z.n z.Q
      let β := cutoffInputScale_lowRank R r z.retained z.e z.δ z.h z.n v μ hv hμ
      obtain ⟨nn,der⟩ := movingCutoffPolynomial_lowRank_derivative R r z.retained z.e z.δ z.h z.n v μ hv hμ
        z.F z.Q A z.s z.scalePositive z.previous
      change B.derivative=Polynomial.C (β/z.s)*A+driftPoly at der
      by_cases drift : driftPoly=0
      · rw [drift,add_zero] at der
        by_cases pure : 0<β
        · have nz : B≠0 := fun he => mul_ne_zero (C_ne_zero.mpr (div_pos pure z.scalePositive).ne') row.nonzero (by simpa [he] using der.symm)
          have next := row.pure unit grants hk hL (div_pos pure z.scalePositive) der (z.exitAt nz)
          exact ih (L-(k+1)) (by omega) (k+1) B _ rfl (by omega) (by omega)
            (z.absorb pure drift) next
        · have zero : β=0 := le_antisymm (le_of_not_gt pure) (cutoffInputScale_lowRank_nonneg ..)
          have eqder : B.derivative=0 := by simpa [zero] using der
          have constB := eq_C_of_derivative_eq_zero eqder
          have active : z.n ≤ z.h+(k+1)*z.δ := by
            by_contra! h
            exact pure ((cutoffInputScale_lowRank_pos_iff ..).mpr h.le)
          have eqB : B=(derivative^[k]) z.Q := by
            change Polynomial.C β*_+(if z.n≤z.h+(k+1)*z.δ then _ else _)=_
            simp [zero,active,r]
          have bn : B≠0 := eqB ▸ z.angularActive zero
          have cz : B.coeff 0≠0 := fun ha => bn (by simpa [ha] using constB)
          apply row.stop unit grants hk hL (s:=posSign (B.coeff 0)) (by omega)
          intro a common many
          have root : B.rootMultiplicity a=0 :=
            rootMultiplicity_eq_zero (by rw [constB]; simpa [IsRoot] using cz)
          have hs : unitValue B a = B.coeff 0 := by
            simp only [unitValue,reduced,root,pow_zero,divByMonic_one]
            conv_lhs => rw [constB]
            simp
          exact hs ▸ z.exitAt bn a common root many
      · have dg : driftPoly.natDegree ≤ z.Q.natDegree-(k+1) := movingCutoffDrift_degree_le .. 
        have budget : k+driftPoly.natDegree+1≤L := by have := z.degree; omega
        exact row.drift unit grants hk drift nn der budget
          (fun h => movingCutoffDrift_full_sign k z.δ z.h z.n L z.Q w z.degree z.topSign drift (by change driftPoly.natDegree = L-(k+1); omega))
          z.exitAt (z.childAt drift)
  exact close (L-1) 1 G (firstKind G) rfl (by decide) rank start (PrimitiveRow.first positive prim first)

end MixedLoewner.PuiseuxSheets.MeasuredChart
