import MixedLoewner.BoundaryLeadingSigns

/-! # The local terms of the homogeneous boundary winding formula -/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Crossings
open MixedLoewner.Analytic MixedLoewner.HomogeneousBoundary

def ScalarJet.mul {h j x} (a : ScalarJet h x) (b : ScalarJet j x) :
    ScalarJet (fun t => h t * j t) x where
  order := a.order+b.order
  unit := fun t => a.unit t * b.unit t
  regular := a.regular.mul b.regular
  nonzero := mul_ne_zero a.nonzero b.nonzero
  expansion := by
    filter_upwards [a.expansion,b.expansion] with t ha hb
    rw [ha,hb,pow_add]; ring

def ScalarJet.congr {h j x} (a : ScalarJet h x) (eq : h = j) : ScalarJet j x where
  order := a.order
  unit := a.unit
  regular := a.regular
  nonzero := a.nonzero
  expansion := eq ▸ a.expansion

def BoundaryRemoval.realFactor {f} (R : BoundaryRemoval f) (t : ℝ) : ℝ :=
  ∏ x ∈ R.zeros, (t-x)^analyticMultiplicity f x

open scoped Classical in
def BoundaryRemoval.factorOrder {f} (R : BoundaryRemoval f) (x : ℝ) :=
  if x ∈ R.zeros then analyticMultiplicity f (x:ℂ) else 0

def BoundaryRemoval.factorJet {f} (R : BoundaryRemoval f) (x : ℝ) :
    ScalarJet R.realFactor x where
  order := R.factorOrder x
  unit t := ∏ y ∈ R.zeros.erase x, (t-y)^analyticMultiplicity f y
  regular := by fun_prop
  nonzero := Finset.prod_ne_zero_iff.mpr (fun _ h => pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp h).1.symm))
  expansion := by
    apply Eventually.of_forall
    intro t
    classical
    by_cases h : x ∈ R.zeros
    · simp only [BoundaryRemoval.factorOrder,if_pos h,BoundaryRemoval.realFactor]
      exact (Finset.mul_prod_erase R.zeros _ h).symm
    · simp [BoundaryRemoval.factorOrder,h,BoundaryRemoval.realFactor,Finset.erase_eq_of_not_mem h]

theorem BoundaryRemoval.factor_re_im {f} (R : BoundaryRemoval f) (t : ℝ) :
    (f (t:ℂ)).re = R.realFactor t * (R.unit (t:ℂ)).re ∧
    (f (t:ℂ)).im = R.realFactor t * (R.unit (t:ℂ)).im := by
  have hc : (∏ x ∈ R.zeros, ((t:ℂ)-(x:ℂ))^analyticMultiplicity f x) = (R.realFactor t:ℂ) := by
    unfold BoundaryRemoval.realFactor
    push_cast; rfl
  rw [R.factor,hc,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨rfl,rfl⟩

/-- One local term in (I2), written with the real component as projection.
The sign in the product is independent of the sign of the removed factor. -/
theorem BoundaryRemoval.local_bottomTerm {f} (R : BoundaryRemoval f) {x : ℝ}
    (hx : x ∈ Icc 0 (2*π))
    (a : ScalarJet (fun t : ℝ => (R.unit (t:ℂ)).re) x)
    (b : ScalarJet (fun t : ℝ => (R.unit (t:ℂ)).im) x)
    (A : ScalarJet (fun t : ℝ => (f (t:ℂ)).re) x)
    (B : ScalarJet (fun t : ℝ => (f (t:ℂ)).im) x) :
    bottomTerm B.order A.order (A.unit x * B.unit x) =
      -(R.factorOrder x:ℤ) - (if (R.unit (x:ℂ)).re = 0 then
        crossingCharge (fun t : ℝ => R.unit (t:ℂ)) x else 0) := by
  let c := R.factorJet x
  have realEq : (fun t : ℝ => R.realFactor t * (R.unit (t:ℂ)).re) = (fun t : ℝ => (f (t:ℂ)).re) :=
    funext fun t => (R.factor_re_im t).1.symm
  have imagEq : (fun t : ℝ => R.realFactor t * (R.unit (t:ℂ)).im) = (fun t : ℝ => (f (t:ℂ)).im) :=
    funext fun t => (R.factor_re_im t).2.symm
  obtain ⟨ao,al⟩ := ((c.mul a).congr realEq).same A
  obtain ⟨bo,bl⟩ := ((c.mul b).congr imagEq).same B
  change R.factorOrder x + a.order = A.order at ao
  change R.factorOrder x + b.order = B.order at bo
  change c.unit x * a.unit x = A.unit x at al
  change c.unit x * b.unit x = B.unit x at bl
  have sg : 0 < A.unit x * B.unit x ↔ 0 < a.unit x * b.unit x := by
    rw [←al,←bl,show c.unit x * a.unit x * (c.unit x * b.unit x) = (c.unit x)^2 * (a.unit x * b.unit x) by ring]
    exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero c.nonzero)
  by_cases er : (R.unit (x:ℂ)).re = 0
  · have ei : (R.unit (x:ℂ)).im ≠ 0 := by
      intro ee
      exact R.nonzero x hx (Complex.ext (by simpa using er) (by simpa using ee))
    have bz := b.order_zero.mpr ei
    have ar : 0 < a.order := Nat.pos_of_ne_zero (fun h => (a.order_zero.mp h) er)
    have bval : (R.unit (x:ℂ)).im = b.unit x := by simpa [bz] using b.expansion.self_of_nhds
    have parity : (B.order + A.order)%2 = a.order%2 := by omega
    have jj := crossingCharge_of_jet (g:=fun t : ℝ => R.unit (t:ℂ)) a ei
    rw [if_pos er,jj,bval]
    simp only [bottomTerm,if_pos (show B.order < A.order by omega),jump,parity,zero_add,sg,
      min_eq_left (show B.order ≤ A.order by omega)]
    have bb : B.order = R.factorOrder x := by omega
    rw [bb]
    ring
  · have az := a.order_zero.mpr er
    have aa : A.order = R.factorOrder x := by omega
    have ba : A.order ≤ B.order := by omega
    rw [bottomTerm,if_neg (not_lt_of_ge ba),min_eq_right ba,if_neg er,aa]
    simp

end MixedLoewner.Crossings
