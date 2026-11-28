import MixedLoewner.MeasuredCutoffUniqueness
import MixedLoewner.ManuscriptCutoffModes
import MixedLoewner.MovingCutoffPolynomial
import MixedLoewner.CutoffReadingDomain

/-! # Absorption when an adjacent physical rank is absent

Equal positive wave germs give the same nonzero polynomial at both cutoffs.
The later cutoff has a nonzero derivative of order k+1, so a vanishing drift
forces the old companion term to be strictly above the active input weight.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

theorem CutoffFit.absorb_silent_rank {d L L' : ℕ} {sg sg' : Bool} {v w : Fin d→ℝ} {U : ℂ→ℝ}
    {D : MeasuredChart} (r : Fin d) (T : CutoffFit v w U D r.val L sg)
    (T' : CutoffFit v w U D (r.val+1) L' sg') (hL' : L'<d) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e, D.b i=0) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (equal : ∀ i, T.waves i =ᶠ[𝓝[>] 0] T'.waves i)
    (h n N : ℕ) (F : ℝ[X]) (G : ℝ×ℝ→ℝ)
    (input : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=F.eval a ∧
      Carries D.B D.P.e D.p N a (U-kernel v T.waves) G)
    (drift : movingCutoffDrift r.val (D.p-D.P.e) h n T.polynomial=0) :
    (h+(r.val+1)*(D.p-D.P.e)<n) ∧
      movingCutoffPolynomial r D.P.e (D.p-D.P.e) h n v w hv hw F T.polynomial =
        C (cutoffInputScale r D.P.e (D.p-D.P.e) h n v w hv hw) * (derivative^[d-1-r.val]) F ∧
      ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=F.eval a ∧
        Carries D.B D.P.e D.p N a (U-kernel v T'.waves) G := by
  obtain ⟨_,eq'⟩ := T'.identify_face depth tan equal T.nonzero T.measured
  have nz := (T'.normalized_domain hv hL' depth tan).2.2.1
  have late : ¬ n≤h+(r.val+1)*(D.p-D.P.e) := by
    intro active
    simp only [movingCutoffDrift,if_pos active,eq'] at drift
    exact nz drift
  refine ⟨Nat.lt_of_not_ge late,by simp [movingCutoffPolynomial,late],?_⟩
  intro a
  refine ⟨(input a).1,(input a).2.1,?_⟩
  have same := fine_chart_wave_germ D.P.positive depth v w
    (centerTail_analytic D.b (D.P.e+1) D.p) T.waves T'.waves equal a
  rw [← realCenter_tangent_factor D.b depth tan] at same
  filter_upwards [(input a).2.2,same] with p read eh pos
  change U _ - kernel v T'.waves _ = _
  exact (congrArg (fun u : ℝ => U (polyChart D.B D.P.e D.p p) - u) (eh pos).1.symm).trans (read pos)

end MixedLoewner.PuiseuxSheets.MeasuredChart
