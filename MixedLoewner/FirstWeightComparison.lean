import MixedLoewner.MeasuredSplit
import MixedLoewner.SpatialPrimitive
import MixedLoewner.GlobalRawShear

/-! # First-weight alternative for the genuine degree and primitive stops -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites

variable (D : MeasuredChart) {Y₀ Y₁ : ℂ → ℝ} {U V : ℝ×ℝ → ℝ} {n m : ℕ}

/-- A verified alternative in the true sheet system. The primitive option
includes the exact first row for the higher induction. -/
def FirstAlternative (assigned : SignedInduction.Assigned) (L : ℕ) (w : Bool) (Y : ℂ → ℝ)
    (t : ℝ) := (∃ h, SignedInduction.Split assigned (D.packet t Y h) L w) ∨
  ∃ (G : ℝ[X]) (α : ℝ), 0<α ∧ G.derivative=C α*D.face ∧
    D.measure Y t = 1+∑ a ∈ G.roots.toFinset, (D.P.childMeasure D.b D.p Y t a-1)

theorem primitive_measured {Y : ℂ→ℝ} {Z : ℝ×ℝ→ℝ} {k : ℕ} (fit : D.Fits Y Z k)
    {G : ℝ[X]} (hz : ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧ Z (0,v)=G.eval v)
    {α : ℝ} (ha : 0<α) (hder : G.derivative=C α*D.face) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a ∈ G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1) := by
  exact D.P.primitive_sum D.b D.realGerm (by have := D.positive; omega) D.tangent D.face D.face_ne D.face_map
    D.H D.K D.profile Y G Z k ha hder (fun v => ⟨(hz v).1,(hz v).2,fit v⟩)

private theorem fits_sum (u : D.Fits Y₀ U n) (v : D.Fits Y₁ V m) (s : ℕ) (sn : s≤n) (sm : s≤m) :
    D.Fits (fun x => Y₀ x+Y₁ x) (fun z => z.1^(n-s)*U z+z.1^(m-s)*V z) s := by
  intro a
  filter_upwards [u a,v a] with z hu hv ht hzero
  rw [hu ht hzero,hv ht hzero,mul_add,←mul_assoc,←pow_add,←mul_assoc,←pow_add]
  simp only [Nat.add_sub_of_le sn,Nat.add_sub_of_le sm]

/-- Compare the actual fitted contribution and actual kernel contribution.
Strict kernel dominance and a nonconstant tie use the analytic charge bound.
Strict primitive dominance and a constant tie give the exact primitive row. -/
theorem first_weight_comparison (assigned : SignedInduction.Assigned) (L : ℕ) (w : Bool)
    (raw : D.Fits Y₀ U n) (ker : D.Fits Y₁ V m) (Q : ℝ[X]) (hq : Q≠0)
    {a : ℝ} (ha : 0<a)
    (hu : ∀ v : ℝ, AnalyticAt ℝ U (0,v) ∧ U (0,v)=a*(zeroPrimitive D.face).eval v)
    (hv : ∀ v : ℝ, AnalyticAt ℝ V (0,v) ∧ V (0,v)=Q.eval v)
    (hd : Q.natDegree≤L) (hs : Q.natDegree=L → posSign Q.leadingCoeff=w)
    (iso : ∀ᶠ x : ℂ in 𝓝 0, x≠0 → realInput D.F x=0 → Y₀ x+Y₁ x≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.FirstAlternative assigned L w (fun x => Y₀ x+Y₁ x) t := by
  let s := min n m
  let Z (z : ℝ×ℝ) := z.1^(n-s)*U z + z.1^(m-s)*V z
  have fit := D.fits_sum raw ker s (min_le_left _ _) (min_le_right _ _)
  have az (v : ℝ) : AnalyticAt ℝ Z (0,v) :=
    ((analyticAt_fst.pow _).mul (hu v).1).add ((analyticAt_fst.pow _).mul (hv v).1)
  rcases lt_trichotomy m n with hk|hk|hk
  · have z0 (v : ℝ) : Z (0,v)=Q.eval v := by
      simp [Z,s,min_eq_right hk.le,zero_pow (Nat.sub_ne_zero_of_lt hk),(hv v).2]
    exact (D.dominant_split assigned fit iso Q hq (fun v => ⟨az v,z0 v⟩) hd hs).mono fun _ h => .inl h
  · subst m
    have z0 (v : ℝ) : Z (0,v)=a*(zeroPrimitive D.face).eval v+Q.eval v := by
      simp [Z,s,(hu v).2,(hv v).2]
    by_cases hp : 0<Q.natDegree
    · exact (D.tied_split assigned fit iso hp ha (derivative_zeroPrimitive _) (fun v => ⟨az v,z0 v⟩) hd hs).mono
        fun _ h => .inl h
    · have hdQ := derivative_of_natDegree_zero (Nat.eq_zero_of_not_pos hp)
      let G : ℝ[X] := C a*zeroPrimitive D.face+Q
      have gd : G.derivative=C a*D.face := by simp [G,derivative_C_mul,derivative_zeroPrimitive,hdQ]
      have bdy (v : ℝ) : Z (0,v)=G.eval v := by simpa [G] using z0 v
      exact (D.primitive_measured fit (fun v => ⟨az v,bdy v⟩) ha gd).mono fun _ h => .inr ⟨G,a,ha,gd,h⟩
  · let G : ℝ[X] := C a*zeroPrimitive D.face
    have gd : G.derivative=C a*D.face := by simp [G,derivative_C_mul,derivative_zeroPrimitive]
    have z0 (v : ℝ) : Z (0,v)=G.eval v := by
      simp [G,Z,s,min_eq_left hk.le,zero_pow (Nat.sub_ne_zero_of_lt hk),(hu v).2]
    exact (D.primitive_measured fit (fun v => ⟨az v,z0 v⟩) ha gd).mono fun _ h => .inr ⟨G,a,ha,gd,h⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
