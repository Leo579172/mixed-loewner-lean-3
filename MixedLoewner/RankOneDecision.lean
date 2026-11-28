import MixedLoewner.FirstWeightComparison
import MixedLoewner.MeasuredContactTree
import MixedLoewner.PolynomialExterior

/-! # Fixed first-weight alternatives at rank one

The primitive polynomial is selected before the slice radius. Its finite set
of roots is therefore fixed when the child estimates are combined.
-/
noncomputable section
open Complex Polynomial Filter Finset Set
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites

def oddCount (D : MeasuredChart) := (D.P.system.oddPacket D.bc D.p).card

def rankOneCap (D : MeasuredChart) (w : Bool) :=
  Drift.signedCap D.oddCount 1 (posSign D.face.leadingCoeff) w

def RankOneDecision (D : MeasuredChart) (Y : ℂ → ℝ) (w : Bool) : Prop :=
  (∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t ≤ D.rankOneCap w) ∨
    ∃ G : ℝ[X], G.derivative=D.face ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1)

private theorem cap_of_degree {D : MeasuredChart} {Y : ℂ→ℝ} {Q : ℝ[X]} {w : Bool} {t : ℝ}
    (hu : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (hdeg : Q.natDegree≤1) (hq : Q.natDegree=1→posSign Q.leadingCoeff=w)
    (h : D.measure Y t ≤ (Q.natDegree:ℤ)+1) (hs : D.measure Y t = (Q.natDegree:ℤ)+1 →
      0<D.face.leadingCoeff*Q.leadingCoeff) : D.measure Y t ≤ D.rankOneCap w := by
  let p := D.packet t Y hu
  by_cases hle : D.measure Y t≤1
  · exact SignedInduction.cap_of_charge_le p 1 w hle
  · have hd : Q.natDegree=1 := by omega
    have he : D.measure Y t=(Q.natDegree:ℤ)+1 := by omega
    have same : posSign D.face.leadingCoeff=w := by
      rw [←hq hd]
      rcases mul_pos_iff.mp (hs he) with h|h
      · simp [posSign,h.1,h.2]
      · simp [posSign,not_lt_of_gt h.1,not_lt_of_gt h.2]
    have parity : D.measure Y t%2=(D.oddCount:ℤ)%2 := p.parity
    have hp : (D.oddCount+1)%2=1 := by omega
    simp [rankOneCap,Drift.signedCap,Drift.productJump,hp,same]
    omega

theorem rankOneDecision_of_profiles (D : MeasuredChart) (Y YK : ℂ→ℝ) (w : Bool)
    {U V : ℝ×ℝ → ℝ} {n m : ℕ} (raw : D.Fits (fun x => Y x-YK x) U n)
    (ker : D.Fits YK V m) {Q : ℝ[X]} (hq : Q≠0)
    {a : ℝ} (ha : 0<a)
    (hu : ∀ v : ℝ, AnalyticAt ℝ U (0,v) ∧ U (0,v)=a*(zeroPrimitive D.face).eval v)
    (hv : ∀ v : ℝ, AnalyticAt ℝ V (0,v) ∧ V (0,v)=Q.eval v)
    (hd : Q.natDegree≤1) (hs : Q.natDegree=1 → posSign Q.leadingCoeff=w)
    (iso : ∀ᶠ x : ℂ in 𝓝 0, x≠0 → realInput D.F x=0 → Y x≠0) :
    D.RankOneDecision Y w := by
  let s := min n m
  let Z (z : ℝ×ℝ) := z.1^(n-s)*U z+z.1^(m-s)*V z
  have fit : D.Fits Y Z s := by
    intro v
    filter_upwards [raw v,ker v] with z h₁ h₂ hp hzero
    have h := congrArg (· + YK (D.chart z)) (h₁ hp hzero)
    dsimp only at h
    rw [sub_add_cancel,h₂ hp hzero] at h
    rw [h]
    change _=z.1^s*(z.1^(n-s)*U z+z.1^(m-s)*V z)
    rw [mul_add,←mul_assoc,←pow_add,←mul_assoc,←pow_add,Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
  have hZ (v : ℝ) : AnalyticAt ℝ Z (0,v) :=
    ((analyticAt_fst.pow _).mul (hu v).1).add ((analyticAt_fst.pow _).mul (hv v).1)
  rcases lt_trichotomy m n with hlt|heq|hlt
  · left
    have h0 (v : ℝ) : Z (0,v)=Q.eval v := by simp [Z,s,min_eq_right hlt.le,zero_pow (Nat.sub_ne_zero_of_lt hlt),(hv v).2]
    filter_upwards [D.dominant_measured fit iso Q hq (fun v => ⟨hZ v,h0 v⟩),D.unit_charges Y] with t ht hum
    exact cap_of_degree hum hd hs ht.1 ht.2
  · subst m
    have e (v : ℝ) : Z (0,v)=a*(zeroPrimitive D.face).eval v+Q.eval v := by simp [Z,s,(hu v).2,(hv v).2]
    by_cases hn : 0<Q.natDegree
    · left
      filter_upwards [D.tied_measured fit iso hn ha (derivative_zeroPrimitive _)
        (fun v => ⟨hZ v,e v⟩),D.unit_charges Y] with t ht hum
      exact cap_of_degree hum hd hs ht.1 ht.2
    · let G := zeroPrimitive D.face + C a⁻¹ * Q
      have gder : G.derivative=D.face := by
        simp [G,derivative_zeroPrimitive,derivative_C_mul,derivative_of_natDegree_zero (Nat.eq_zero_of_not_pos hn)]
      let A := C a*G
      have fitA (v : ℝ) : Z (0,v)=A.eval v := by
        rw [e]; simp [A,G,mul_add,←mul_assoc,ha.ne']
      have idA := D.primitive_measured fit (fun v => ⟨hZ v,fitA v⟩) ha
        (show A.derivative=C a*D.face by simp only [A,derivative_C_mul,gder])
      have gne : G≠0 := fun h => D.face_ne (gder ▸ (by simp [h]))
      have roots : A.roots=G.roots := by simp [A,roots_mul (mul_ne_zero (C_ne_zero.mpr ha.ne') gne)]
      exact .inr ⟨G,gder,by simpa only [roots] using idA⟩
  · let G := zeroPrimitive D.face
    let A := C a*G
    have gder := derivative_zeroPrimitive D.face
    have fitA (v : ℝ) : Z (0,v)=A.eval v := by
      simp [A,G,Z,s,min_eq_left hlt.le,zero_pow (Nat.sub_ne_zero_of_lt hlt),(hu v).2]
    have idA := D.primitive_measured fit (fun v => ⟨hZ v,fitA v⟩) ha
      (show A.derivative=C a*D.face by simp only [A,derivative_C_mul,G,gder])
    have gne : G≠0 := fun h => D.face_ne (by change G.derivative=D.face at gder; simpa [h] using gder.symm)
    have roots : A.roots=G.roots := by simp [A,roots_mul (mul_ne_zero (C_ne_zero.mpr ha.ne') gne)]
    exact .inr ⟨G,gder,by simpa only [roots] using idA⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
