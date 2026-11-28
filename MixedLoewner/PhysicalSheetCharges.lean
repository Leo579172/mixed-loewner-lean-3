import MixedLoewner.PhysicalMultiplicity
import MixedLoewner.PhysicalCrossings

/-! # Signed charges on actual slice points and on Puiseux sheets

A multiple real germ contributes its physical crossing charge once. All
sheets of that germ stay in the same prefix child, so this convention
simultaneously gives the correct charges in every real chart.
-/
noncomputable section
open Filter Complex Polynomial Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.GoodSlice (S : System f n) (t : ℝ) : Prop :=
  (∀ i j : Fin S.sheets.length, S.sheets.get i (t:ℂ) = S.sheets.get j (t:ℂ) ↔ S.coefficients i = S.coefficients j) ∧
  ∀ i, (S.sheets.get i (t:ℂ)).im = 0 ↔ S.realSheet i

theorem System.good_slices (S : System f n) : ∀ᶠ t : ℝ in 𝓝[>] 0, S.GoodSlice t := by
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (ne_of_gt (show 0<r from hr))
  obtain ⟨label,hl⟩ := S.fixed_real_labels
  have hsign (i : Fin S.sheets.length) : label i = 0 ↔ S.realSheet i := by
    constructor
    · intro hz
      exact hl.mono fun t h => sign_eq_zero_iff.mp ((h i).trans hz)
    · intro hr
      obtain ⟨_,he,hr'⟩ := (hl.and hr).exists
      exact (he i).symm.trans (sign_eq_zero_iff.mpr hr')
  filter_upwards [ht.eventually S.separate_simultaneously,hl] with t h1 h2
  exact ⟨h1,fun i => by rw [← sign_eq_zero_iff,h2 i,hsign]⟩

def System.representative (S : System f n) (i : Fin S.sheets.length) :=
  (S.identicalSheets i).min' ⟨i,by simp [System.identicalSheets]⟩

theorem System.rep_series (S : System f n) (i : Fin S.sheets.length) :
    S.coefficients (S.representative i) = S.coefficients i := by
  have h : S.representative i ∈ S.identicalSheets i := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem System.rep_congr (S : System f n) {i j : Fin S.sheets.length}
    (h : S.coefficients i = S.coefficients j) : S.representative i = S.representative j := by
  unfold System.representative
  have hh : S.identicalSheets i = S.identicalSheets j := by simp [System.identicalSheets,h]
  simp [hh]

def System.sliceSites (S : System f n) (b : ℕ → ℂ) (p : ℕ) (t : ℝ) : Finset ℝ :=
  (S.realPacket b p).image fun i => (S.sheets.get i (t:ℂ)).re

def System.sliceWeight (S : System f n) (t : ℝ) (g : ℝ → ℂ) (i : Fin S.sheets.length) : ℤ :=
  if S.representative i = i then Crossings.crossingCharge g (S.sheets.get i (t:ℂ)).re else 0

theorem System.physical_sum (S : System f n) {t : ℝ} (ht : S.GoodSlice t) (b : ℕ → ℂ) (p : ℕ)
    (g : ℝ → ℂ) :
    ∑ i ∈ S.realPacket b p, S.sliceWeight t g i =
      ∑ y ∈ S.sliceSites b p t, Crossings.crossingCharge g y := by
  let R := S.realPacket b p
  let V (i : Fin S.sheets.length) := (S.sheets.get i (t:ℂ)).re
  let k := Crossings.crossingCharge g
  let reps := R.filter fun i => S.representative i = i
  have reals {i : Fin S.sheets.length} (hi : i ∈ R) : S.realSheet i := (mem_filter.mp hi).2
  have repmem {i : Fin S.sheets.length} (hi : i ∈ R) : S.representative i ∈ reps := by
    have he := S.rep_series i
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨(S.mem_packet _ _ _).mpr ?_,(S.realSheet_iff _).mpr ?_⟩,S.rep_congr he⟩
    · intro j hj
      exact (congrFun he j).trans ((S.mem_packet _ _ _).mp (mem_filter.mp hi).1 j hj)
    · intro j
      rw [congrFun he j]
      exact S.real_coeff i (reals hi) j
  have hs : reps.image V = R.image V := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (filter_subset _ _)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨S.representative i,repmem hi,congrArg Complex.re ((ht.1 _ _).mpr (S.rep_series i))⟩
  have hinj : Set.InjOn V reps := by
    intro i hi j hj he
    have hre := Complex.ext he (((ht.2 i).mpr (reals (mem_filter.mp hi).1)).trans
      ((ht.2 j).mpr (reals (mem_filter.mp hj).1)).symm)
    exact (mem_filter.mp hi).2.symm.trans ((S.rep_congr ((ht.1 i j).mp hre)).trans (mem_filter.mp hj).2)
  change ∑ i ∈ R, (if S.representative i = i then k (V i) else 0) = ∑ y ∈ R.image V, k y
  rw [← Finset.sum_filter,← hs,Finset.sum_image hinj]

/-- The isolated-input ray bound with the sum taken directly over the
distinct real projected values of an actual small slice. -/
theorem physical_ray_bound (A : GermPair) (x : A.Node) (bs : List ℂ) (horder : bs.length = A.cs.length)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    {t : ℝ} (ht : A.Q.system.GoodSlice t) (g : ℝ → ℂ) (c : ChartAssembly.Comparisons)
    (terms : ∀ y : A.Node, PolynomialSites.FaceTerminals c y.g A.cs.length (y.charge (A.Q.system.sliceWeight t g))) :
    ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, Crossings.crossingCharge g z ≤ (A.cs.length:ℤ) - x.inputCount := by
  rw [← A.Q.system.physical_sum ht x.bc x.p g]
  exact isolated_geometric_packet_bound A x bs horder hi _ c terms

end MixedLoewner.PuiseuxSheets
