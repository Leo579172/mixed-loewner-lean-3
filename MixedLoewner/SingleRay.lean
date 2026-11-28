import MixedLoewner.EventualRay
import MixedLoewner.SheetWindows

/-! # Single-factor ray recursion with no positive-rank comparisons -/
noncomputable section
open Filter Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open PolynomialSites Crossings

private def noAssignments : ChartAssembly.Comparisons where
  assigned := fun _ _ _ => False
  charts := fun _ _ _ _ h _ => h.elim

/-- A single factor uses only rank zero. Its finitely many terminating
sites on each face may have different radii of validity. -/
theorem single_ray_of_zero_exits (A : GermPair) (x : A.Node) (β : ℂ) {c : ℝ} (hc : A.cs = [c])
    (hi : Analytic.IsolatedZero (Analytic.mixed [β] (Analytic.asComplex (realInput A.input))))
    (g : ℝ → ℝ → ℂ)
    (exit : ∀ (y : A.Node) (a : ℝ), 0 < (faceLevel y.g A.cs.length 0).rootMultiplicity a →
      (faceLevel y.g A.cs.length 1).rootMultiplicity a = 0 →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.charge (A.Q.system.sliceWeight t (g t)) a =
        ChartAssembly.alternating ((faceLevel y.g A.cs.length 0).rootMultiplicity a)
          (posSign (unitValue (faceLevel y.g A.cs.length 0) a))
          (posSign ((faceLevel y.g A.cs.length 1).eval a))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (g t) z ≤
      1-(x.inputCount:ℤ) := by
  have hl : A.cs.length=1 := by simp [hc]
  have terms (y : A.Node) : ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals noAssignments y.g A.cs.length
      (y.charge (A.Q.system.sliceWeight t (g t))) := by
    let r := faceLevel y.g A.cs.length 0
    let s := faceLevel y.g A.cs.length 1
    have one (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < r.rootMultiplicity a →
        s.rootMultiplicity a = 0 → y.charge (A.Q.system.sliceWeight t (g t)) a =
        ChartAssembly.alternating (r.rootMultiplicity a) (posSign (unitValue r a)) (posSign (s.eval a)) := by
      by_cases h1 : 0 < r.rootMultiplicity a
      · by_cases h2 : s.rootMultiplicity a = 0
        · exact (exit y a h1 h2).mono fun t ht _ _ => ht
        · exact Eventually.of_forall fun _ _ h => (h2 h).elim
      · exact Eventually.of_forall fun _ h _ => (h1 h).elim
    filter_upwards [(Filter.eventually_all_finset r.roots.toFinset).mpr (fun a _ => one a)] with t ht
    constructor
    · intro a h1 h2
      have ha : a ∈ r.roots.toFinset := by
        change 0 < r.rootMultiplicity a at h1
        simpa [← Multiset.count_pos,Polynomial.count_roots] using h1
      exact ⟨_,rfl,ht a ha h1 h2⟩
    · intro i hi hid
      omega
  simpa [hl] using eventually_physical_ray_bound A x [β] (by simp [hl]) hi g noAssignments terms

end MixedLoewner.PuiseuxSheets
