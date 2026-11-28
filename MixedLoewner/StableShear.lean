import MixedLoewner.CharacteristicSymbol
import MixedLoewner.HomogeneousFactorization

/-! A fixed real shear of the two components of a monic stable polynomial
is again represented by a monic stable polynomial of the same degree. It
gives a regular real chart also at zeros of the original real component. -/
noncomputable section
open Complex Polynomial Finset
open scoped ComplexConjugate BigOperators
namespace MixedLoewner.Characteristic

private def complexProduct {d : ℕ} (α : Fin d → ℂ) : ℂ[X] := ∏ i, (X+C (α i))

private theorem complexProduct_monic {d : ℕ} (α : Fin d → ℂ) : (complexProduct α).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_add_C (α i))

private theorem complexProduct_degree {d : ℕ} (α : Fin d → ℂ) : (complexProduct α).degree = d := by
  rw [complexProduct,degree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp [degree_X_add_C]

private theorem complexProduct_eval {d : ℕ} (α : Fin d → ℂ) (z : ℂ) :
    (complexProduct α).eval z = ∏ i, (z+α i) := by simp [complexProduct,eval_prod]

private theorem upper_dominance {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im)
    (z : ℂ) (hz : 0 ≤ z.im) :
    ‖(complexProduct (fun i => conj (α i))).eval z‖ ≤ ‖(complexProduct α).eval z‖ ∧
    (complexProduct α).eval z ≠ 0 := by
  simp only [complexProduct_eval,Complex.norm_prod]
  constructor
  · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    have h : ‖z+conj (α i)‖^2 ≤ ‖z + α i‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,conj_re,conj_im]
      nlinarith [mul_nonneg hz (ha i).le]
    exact le_of_sq_le_sq h (norm_nonneg _)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _ he
    have hi := congrArg Complex.im he
    simp only [add_im,zero_im] at hi
    linarith [ha i]

theorem stable_symbol_ne_zero {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    symbol α t ≠ 0 := by
  simpa only [complexProduct_eval,symbol] using (upper_dominance α ha (t:ℂ) (by simp)).2

/-- The shear (Y,X) ↦ (Y+X,X), in the convention X=−Im A, is monic and
stable. Its actual factors may change. The list of new factors is independent
of the evaluation point and of the degree of the input form. -/
theorem exists_sheared_stable_symbol {d : ℕ} (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) :
    ∃ l : List ℂ, l.length = d ∧ (∀ i, 0 < (l.get i).im) ∧ ∀ t : ℝ,
      (symbol l.get t).re = (symbol α t).re - (symbol α t).im ∧
      (symbol l.get t).im = (symbol α t).im := by
  let A := complexProduct α
  let B := complexProduct (fun i => conj (α i))
  let e := I / (2:ℂ)
  let P := A+C e*(A-B)
  have hdif : (A-B).degree < A.degree := degree_sub_lt
    ((complexProduct_degree α).trans (complexProduct_degree _).symm)
    (complexProduct_monic α).ne_zero ((complexProduct_monic α).trans (complexProduct_monic _).symm)
  have hs : (C e*(A-B)).degree < A.degree :=
    (show (C e*(A-B)).degree ≤ (A-B).degree by simpa [smul_eq_C_mul] using degree_smul_le e (A-B)).trans_lt hdif
  have hm : P.Monic := (complexProduct_monic α).add_of_left hs
  have hdeg : P.natDegree = d := by
    have hh : P.degree = d := (degree_add_eq_left_of_degree_lt hs).trans (complexProduct_degree α)
    exact natDegree_eq_of_degree_eq_some hh
  have stable (z : ℂ) (hz : 0 ≤ z.im) : P.eval z ≠ 0 := by
    obtain ⟨hn,hnz⟩ := upper_dominance α ha z hz
    change ‖B.eval z‖ ≤ ‖A.eval z‖ at hn
    have he : ‖e‖ < ‖1+e‖ := by
      have hh : ‖e‖^2 < ‖1+e‖^2 := by norm_num [e,Complex.sq_norm,Complex.normSq_apply,Complex.div_re,Complex.div_im]
      nlinarith [norm_nonneg e,norm_nonneg (1+e)]
    have hh := (mul_le_mul_of_nonneg_left hn (norm_nonneg e)).trans_lt
      (mul_lt_mul_of_pos_right he (norm_pos_iff.mpr hnz))
    intro h
    simp only [P,eval_add,eval_mul,eval_C,eval_sub] at h
    have h' : e*B.eval z = (1+e)*A.eval z := by linear_combination -h
    exact hh.ne (by simpa only [norm_mul] using congrArg norm h')
  let roots := P.roots.toList
  let l := roots.map Neg.neg
  have hlen : l.length = d := by
    calc
      _ = P.roots.card := by simp [l,roots]
      _ = P.natDegree := by simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
      _ = d := hdeg
  have eval (x : ℝ) : symbol l.get x = P.eval (x:ℂ) := by
    have p := Polynomial.eval_eq_prod_roots_sub_of_monic_of_splits_id hm (IsAlgClosed.splits P) (x:ℂ)
    conv_rhs at p => rw [← Multiset.coe_toList P.roots]
    change P.eval (x:ℂ) = (roots.map fun a => (x:ℂ)-a).prod at p
    rw [p,symbol,←List.prod_ofFn]
    have lift : List.ofFn (fun i => (x:ℂ)+l.get i) = l.map (fun w => (x:ℂ)+w) := by
      simpa [Function.comp_def,List.ofFn_get] using (List.map_ofFn l.get (fun w => (x:ℂ)+w)).symm
    rw [lift]
    simp [l,Function.comp_def,sub_eq_add_neg]
  refine ⟨l,hlen,?_,fun x => ?_⟩
  · intro i
    obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.get_mem l i)
    have hp : P.eval w = 0 := (Polynomial.mem_roots hm.ne_zero).mp (Multiset.mem_toList.mp hw)
    have hi : w.im < 0 := lt_of_not_ge (fun hw' => stable w hw' hp)
    change -w = l.get i at he
    rw [←he,Complex.neg_im]; exact neg_pos.mpr hi
  · have hA : A.eval (x:ℂ) = symbol α x := complexProduct_eval _ _
    have hB : B.eval (x:ℂ) = conj (symbol α x) := by simp [B,complexProduct_eval,symbol,map_prod]
    rw [eval]
    simp only [P,eval_add,eval_mul,eval_C,eval_sub,hA,hB]
    constructor <;> simp [e,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

end MixedLoewner.Characteristic
