import MixedLoewner.FirstWeightComparison
import MixedLoewner.RankOneWaves
import MixedLoewner.TerminalWaveAllRanks
import MixedLoewner.PrimitiveAbsorption

/-! # Keeping the primitive from F1–F2 through the first comparison

The primitive's constant is fixed by the angular kernel on the same chart.
The polynomial and its physical weight are chosen before the small slice
radius.  The second comparison differentiates this particular primitive. -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites
variable (D : MeasuredChart)

/-- Equation F1, including the tied constant from the leading kernel. -/
def firstPaperPrimitive (α : ℝ) (Q : ℝ[X]) (n m : ℕ) : ℝ[X] :=
  C α * zeroPrimitive D.face + if n=m then Q else 0

/-- The physical initial row F2 has the explicitly normalized primitive.
The same polynomial works for every sufficiently small slice. -/
theorem measured_first_primitive {Y₀ Y₁ : ℂ→ℝ} {U V : ℝ×ℝ→ℝ} {n m : ℕ}
    (raw : D.Fits Y₀ U n) (ker : D.Fits Y₁ V m) (Q : ℝ[X]) {α : ℝ} (positive : 0<α)
    (hu : ∀ v : ℝ, AnalyticAt ℝ U (0,v) ∧ U (0,v)=α*(zeroPrimitive D.face).eval v)
    (hv : ∀ v : ℝ, AnalyticAt ℝ V (0,v) ∧ V (0,v)=Q.eval v)
    (later : n≤m) (tie : n=m → Q.natDegree=0) :
    let G := D.firstPaperPrimitive α Q n m
    G.derivative=C α*D.face ∧ G.eval 0=(if n=m then Q.eval 0 else 0) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      D.measure (fun x=>Y₀ x+Y₁ x) t=1+∑ a ∈ G.roots.toFinset,(D.P.childMeasure D.b D.p (fun x=>Y₀ x+Y₁ x) t a-1) := by
  let G := D.firstPaperPrimitive α Q n m
  have der : G.derivative=C α*D.face := by
    by_cases h : n=m
    · simp [G,firstPaperPrimitive,h,derivative_zeroPrimitive,derivative_of_natDegree_zero (tie h)]
    · simp [G,firstPaperPrimitive,h,derivative_zeroPrimitive]
  have hz : G.eval 0=(if n=m then Q.eval 0 else 0) := by by_cases h : n=m <;> simp [G,firstPaperPrimitive,h,zeroPrimitive_zero]
  let Z (x : ℝ×ℝ) := U x+x.1^(m-n)*V x
  have fit : D.Fits (fun x=>Y₀ x+Y₁ x) Z n := by
    intro a
    filter_upwards [raw a,ker a] with x h₀ h₁ ht hr
    rw [h₀ ht hr,h₁ ht hr]
    simp only [Z,mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le later]
  have boundary (a : ℝ) : AnalyticAt ℝ Z (0,a) ∧ Z (0,a)=G.eval a := by
    refine ⟨(hu a).1.add ((analyticAt_fst.pow _).mul (hv a).1),?_⟩
    by_cases h : n=m
    · simp [Z,G,firstPaperPrimitive,h,(hu a).2,(hv a).2]
    · have hn : m-n≠0 := (Nat.sub_pos_of_lt (lt_of_le_of_ne later h)).ne'
      simp [Z,G,firstPaperPrimitive,h,hn,(hu a).2]
  exact ⟨der,hz,D.primitive_measured fit boundary positive der⟩

/-- If no kernel companion occurs at any weight the same physical formula
uses the antiderivative whose constant is zero. -/
theorem measured_first_primitive_without_kernel {Y : ℂ→ℝ} {U : ℝ×ℝ→ℝ} {n : ℕ}
    (raw : D.Fits Y U n) {α : ℝ} (positive : 0<α)
    (hu : ∀ v : ℝ, AnalyticAt ℝ U (0,v) ∧ U (0,v)=α*(zeroPrimitive D.face).eval v) :
    let G:= C α*zeroPrimitive D.face
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1) := by
  apply D.primitive_measured raw _ positive (by simp [derivative_zeroPrimitive])
  intro a
  simpa only [eval_mul,eval_C] using hu a

end MixedLoewner.PuiseuxSheets.MeasuredChart
