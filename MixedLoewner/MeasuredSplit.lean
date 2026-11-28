import MixedLoewner.MeasuredF1
import MixedLoewner.MeasuredSheetPacket

/-! # Physical nonprimitive exits enter the signed induction directly -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites

variable (D : MeasuredChart) {Y : ℂ → ℝ} {Z : ℝ×ℝ → ℝ} {k L : ℕ} {w : Bool}

theorem unit_charges (Y : ℂ → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)) := by
  filter_upwards [D.P.slice_orders D.realGerm] with t ht
  intro i hi
  obtain ⟨ho,he⟩ := charge_of_real_order (D.field Y t) _ _ (ht i hi)
  constructor
  · rintro ⟨_,hr,hm⟩
    simpa only [System.sliceWeight,hr,if_true] using ho hm
  · intro hh
    by_cases hrep : D.P.system.representative i = i
    · have hm : ¬Odd (D.P.system.identicalSheets i).card := fun ho => hh ⟨hi,hrep,ho⟩
      simpa only [System.sliceWeight,hrep,if_true] using he hm
    · simp [System.sliceWeight,hrep]

/-- The right exterior is canonically specified by the projected face.
The cardinality and numerical parity are proved from actual sheet zeros. -/
def packet (t : ℝ) (Y : ℂ → ℝ) (h : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t))) :=
  D.P.system.measuredPacket h D.bc D.p (posSign D.face.leadingCoeff)

private theorem split_of_degree {Q : ℝ[X]} (assigned : SignedInduction.Assigned)
    (hs : Q.natDegree=L → posSign Q.leadingCoeff=w) (hd : Q.natDegree≤L) {t : ℝ} {h}
    (he : D.measure Y t ≤ (Q.natDegree:ℤ)+1)
    (hep : D.measure Y t = (Q.natDegree:ℤ)+1 → 0<D.face.leadingCoeff*Q.leadingCoeff) :
    SignedInduction.Split assigned (D.packet t Y h) L w := by
  apply SignedInduction.Split.measured Q.natDegree (posSign Q.leadingCoeff) hd hs he
  intro eqn
  change posSign D.face.leadingCoeff = posSign Q.leadingCoeff
  rcases mul_pos_iff.mp (hep eqn) with hz|hz
  · simp [posSign,hz.1,hz.2]
  · simp [posSign,not_lt_of_gt hz.1,not_lt_of_gt hz.2]

theorem dominant_split (assigned : SignedInduction.Assigned) (fit : D.Fits Y Z k)
    (iso : ∀ᶠ u : ℂ in 𝓝 0, u≠0 → realInput D.F u=0 → Y u≠0)
    (Q : ℝ[X]) (hQ : Q≠0) (hz : ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧ Z (0,v)=Q.eval v)
    (hd : Q.natDegree≤L) (hs : Q.natDegree=L → posSign Q.leadingCoeff=w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ h, SignedInduction.Split assigned (D.packet t Y h) L w := by
  filter_upwards [D.unit_charges Y,D.dominant_measured fit iso Q hQ hz] with t hu ht
  exact ⟨hu,D.split_of_degree assigned hs hd ht.1 ht.2⟩

theorem tied_split (assigned : SignedInduction.Assigned) (fit : D.Fits Y Z k)
    (iso : ∀ᶠ u : ℂ in 𝓝 0, u≠0 → realInput D.F u=0 → Y u≠0)
    {Q J : ℝ[X]} (hQ : 0<Q.natDegree) {a : ℝ} (ha : 0<a) (hJ : J.derivative=D.face)
    (hz : ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧ Z (0,v)=a*J.eval v+Q.eval v)
    (hd : Q.natDegree≤L) (hs : Q.natDegree=L → posSign Q.leadingCoeff=w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ h, SignedInduction.Split assigned (D.packet t Y h) L w := by
  filter_upwards [D.unit_charges Y,D.tied_measured fit iso hQ ha hJ hz] with t hu ht
  exact ⟨hu,D.split_of_degree assigned hs hd ht.1 ht.2⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
