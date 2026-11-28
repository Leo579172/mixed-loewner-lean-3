import MixedLoewner.PolynomialJumpSum
import MixedLoewner.MeasuredF1

/-! # All exterior sums in the signed packet induction from actual polynomials -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.PolynomialSites
open Drift

private theorem right_ext {P : ℝ[X]} (hp : P≠0) :
    ∀ᶠ v : ℝ in atTop, posSign (P.eval v)=posSign P.leadingCoeff := by
  filter_upwards [PuiseuxSheets.eventually_eval_leading hp] with v hv
  rcases mul_pos_iff.mp hv with hz|hz
  · simp [posSign,hz.1,hz.2]
  · simp [posSign,not_lt_of_gt hz.1,not_lt_of_gt hz.2]

private theorem left_ext {P : ℝ[X]} (hp : P≠0) :
    ∀ᶠ v : ℝ in atBot, posSign (P.eval v) =
      if P.natDegree%2=1 then !posSign P.leadingCoeff else posSign P.leadingCoeff := by
  let M := P.comp (-X)
  have hm : M≠0 := fun h => hp (by
    have he := congrArg (fun A : ℝ[X] => A.comp (-X)) h
    simpa [M,comp_assoc] using he)
  have hr := (tendsto_neg_atBot_atTop (G:=ℝ)).eventually (right_ext hm)
  have hl : M.leadingCoeff = P.leadingCoeff * (-1:ℝ)^P.natDegree := by
    simp [M,leadingCoeff_comp (by simp : (-X:ℝ[X]).natDegree≠0)]
  filter_upwards [hr] with v hv
  have h : posSign (P.eval v) = posSign (P.leadingCoeff * (-1:ℝ)^P.natDegree) := by
    simpa [hl,M,eval_comp] using hv
  rw [h]
  by_cases ho : P.natDegree%2=1
  · rw [if_pos ho,(Nat.odd_iff.mpr ho).neg_one_pow]
    rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with h|h <;> simp [posSign,h,not_lt_of_gt]
  · rw [if_neg ho,(Nat.even_iff.mpr (by omega : P.natDegree%2=0)).neg_one_pow,mul_one]

/-- Includes any chosen finite union of root supports, including roots from
other rows of the chain. -/
theorem faceJump_sum_on {P Q : ℝ[X]} (hp : P≠0) (hq : Q≠0) (S : Finset ℝ)
    (cover : P.roots.toFinset ∪ Q.roots.toFinset ⊆ S) :
    ∑ a ∈ S, faceJump P Q a = productJump P.natDegree Q.natDegree
      (posSign P.leadingCoeff) (posSign Q.leadingCoeff) := by
  classical
  let W := P*Q
  have hn : W≠0 := mul_ne_zero hp hq
  have hl := left_ext hn
  have hr := right_ext hn
  simp only [W,eval_mul,leadingCoeff_mul,natDegree_mul hp hq] at hl hr
  have hsum := faceJump_sum hp hq hl hr
  have trim := sum_subset cover (f := faceJump P Q) (fun a _ ha => by
    have hn : P.eval a ≠ 0 ∧ Q.eval a ≠ 0 := by simpa [mem_roots hp,mem_roots hq,IsRoot] using ha
    rw [faceJump_eq_productJump hp hq a,rootMultiplicity_eq_zero hn.1,rootMultiplicity_eq_zero hn.2]
    rfl)
  rw [← trim,hsum]
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with pp|pp <;>
    rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq) with qq|qq <;>
    by_cases hn : (P.natDegree+Q.natDegree)%2=1 <;>
    simp [productJump,Ray.jump,Ray.positive,posSign,hn,pp,qq,mul_pos_iff,not_lt_of_gt]

theorem sum_rootMultiplicity_le (S : Finset ℝ) (P : ℝ[X]) :
    ∑ a ∈ S, P.rootMultiplicity a ≤ P.natDegree := by
  classical
  calc
    _ ≤ ∑ a ∈ S ∪ P.roots.toFinset, P.roots.count a := by
      simp only [count_roots]
      exact sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun a ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' P

private theorem primitive_degree_sign {A C : ℝ[X]} (_hA : A≠0)
    (hder : C.derivative.natDegree=A.natDegree)
    (hn : C.derivative≠0) (hs : posSign C.derivative.leadingCoeff=posSign A.leadingCoeff) :
    C.natDegree=A.natDegree+1 ∧ posSign C.leadingCoeff=posSign A.leadingCoeff := by
  have hd : 0<C.natDegree := Nat.pos_of_ne_zero fun h => hn (derivative_of_natDegree_zero h)
  obtain ⟨dc,coef⟩ := derivative_degree_lc hd
  have pos : 0 < (C.natDegree:ℝ) := by exact_mod_cast hd
  rw [coef] at hs
  exact ⟨by omega,by simpa [posSign,mul_pos_iff_of_pos_right pos] using hs⟩

/-- Algebra behind the cancellation of the two exterior jumps in (3). The
final right-side sign is the sign of the leading coefficient of the drift. -/
theorem drift_exterior {A C R : ℝ[X]} {α : ℝ} (hA : A≠0) (hR : R≠0)
    (hd : C.derivative=Polynomial.C α*A+R) (caseSplit : α=0 ∨ 0<α ∧ R.natDegree<A.natDegree)
    (S : Finset ℝ) (covA : A.roots.toFinset ∪ C.roots.toFinset ⊆ S)
    (covR : C.roots.toFinset ∪ R.roots.toFinset ⊆ S) :
    (∑ a ∈ S,faceJump A C a) + (∑ a ∈ S,faceJump C R a) =
      1 + productJump A.natDegree (R.natDegree+1) (posSign A.leadingCoeff) (posSign R.leadingCoeff) := by
  rcases caseSplit with hz|⟨ha,hlt⟩
  · subst α
    simp only [map_zero,zero_mul,zero_add] at hd
    have hn := hd ▸ hR
    have hC : C≠0 := fun h => hn (by simp [h])
    obtain ⟨dg,sg⟩ := primitive_degree_sign hR (congrArg natDegree hd) hn (by rw [hd])
    rw [faceJump_sum_on hA hC _ covA,faceJump_sum_on hC hR _ covR,dg,sg,primitive_jump,add_comm]
  · have ha' : (Polynomial.C α*A).natDegree=A.natDegree := natDegree_C_mul_of_mul_ne_zero (mul_ne_zero ha.ne' (leadingCoeff_ne_zero.mpr hA))
    have hh : R.natDegree < (Polynomial.C α*A).natDegree := ha' ▸ hlt
    have deg : C.derivative.natDegree=A.natDegree := by rw [hd,natDegree_add_eq_left_of_natDegree_lt hh,ha']
    have coef : C.derivative.leadingCoeff=α*A.leadingCoeff := by
      rw [hd,leadingCoeff_add_of_degree_lt' (degree_lt_degree hh),leadingCoeff_mul,leadingCoeff_C]
    have hn : C.derivative≠0 := leadingCoeff_ne_zero.mp (coef ▸ mul_ne_zero ha.ne' (leadingCoeff_ne_zero.mpr hA))
    have hC : C≠0 := fun h => hn (by simp [h])
    obtain ⟨dg,sg⟩ := primitive_degree_sign hA deg hn (by rw [coef]; simp [posSign,ha])
    rw [faceJump_sum_on hA hC _ covA,faceJump_sum_on hC hR _ covR,dg,sg,primitive_jump_right]
    simp only [productJump,show A.natDegree+1+R.natDegree=A.natDegree+(R.natDegree+1) by omega]

end MixedLoewner.PolynomialSites
