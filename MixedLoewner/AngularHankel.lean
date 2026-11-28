import MixedLoewner.CharacteristicSymbol
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Strict positivity of the real Taylor determinants in the appendix.
The ratio is taken in the phase (Y,X)=(Re symbol,−Im symbol) at any point
where the real part does not vanish. -/
noncomputable section
open Polynomial Filter Matrix
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

def poleSum {d : ℕ} (c w : Fin d → ℝ) (t : ℝ) := ∑ i, w i / (c i-t)

private theorem poleDerivs {d : ℕ} (c w : Fin d → ℝ) (n : ℕ) :
    ∀ t : ℝ, (∀ i, t ≠ c i) →
    iteratedDeriv n (poleSum c w) t =
      ∑ i, w i * n.factorial * ((c i-t)⁻¹)^(n+1) := by
  induction n with
  | zero => intro t _; simp [poleSum,div_eq_mul_inv]
  | succ n ih =>
    intro t ht
    have hood : ∀ᶠ x in 𝓝 t, ∀ i, x ≠ c i :=
      eventually_all.mpr (fun i => eventually_ne_nhds (ht i))
    have eq := hood.mono fun x hx => ih x hx
    rw [iteratedDeriv_succ, EventuallyEq.deriv_eq eq]
    have hd (i : Fin d) : HasDerivAt (fun x : ℝ => w i * n.factorial * ((c i-x)⁻¹)^(n+1))
        (w i * (n+1).factorial * ((c i-t)⁻¹)^(n+2)) t := by
      have hbase := ((hasDerivAt_const t (c i)).sub (hasDerivAt_id t)).inv (sub_ne_zero.mpr (ht i).symm)
      convert ((hbase.pow (n+1)).const_mul (w i * n.factorial)) using 1
      simp [Nat.factorial_succ,pow_add, _root_.mul_inv_rev,div_eq_mul_inv]
      ring
    exact (HasDerivAt.sum (u:=Finset.univ) (fun i _ => hd i)).deriv

def taylorHankel (h : ℝ → ℝ) (t : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => iteratedDeriv (i.val+j.val+1) h t / (i.val+j.val+1).factorial

theorem pole_hankel_pos {d k : ℕ} (hk : k ≤ d) (c w : Fin d → ℝ)
    (hc : Function.Injective c) (hw : ∀ i, 0 < w i) (t : ℝ) (ht : ∀ i, t ≠ c i) :
    (taylorHankel (poleSum c w) t k).PosDef := by
  classical
  let z (i : Fin d) := (c i-t)⁻¹
  let A : Matrix (Fin d) (Fin k) ℝ := fun i j => (z i)^j.val
  let v (i : Fin d) := w i * (z i)^2
  have zi : Function.Injective z := fun i j h => hc (sub_left_injective (inv_injective h))
  have vz (i : Fin d) : 0 < v i :=
    mul_pos (hw i) (sq_pos_of_ne_zero (inv_ne_zero (sub_ne_zero.mpr (ht i).symm)))
  have heq : taylorHankel (poleSum c w) t k = Aᴴ * diagonal v * A := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [taylorHankel,poleDerivs c w _ t ht,Finset.sum_div, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, star_trivial, A,v,z]
    apply Finset.sum_congr rfl
    intro a _
    have hfac : (((i.val+j.val+1).factorial:ℕ):ℝ) ≠ 0 := by positivity
    apply (div_eq_iff hfac).mpr
    simp only [pow_add,pow_one]
    ring
  have inj : Function.Injective A.mulVec := by
    intro x y h
    by_cases h0 : k = 0
    · subst k; funext i; exact i.elim0
    let F := Polynomial.ofFn k (x-y)
    have hvan (i : Fin d) : F.eval (z i) = 0 := by
      have hxy := congrFun h i
      simp only [Matrix.mulVec,dotProduct,A] at hxy
      simp only [F, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finset_sum,Polynomial.eval_monomial,
        Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      simpa only [mul_comm] using hxy
    have hF : F = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F zi hvan
      (by simpa only [Fintype.card_fin,F] using (Polynomial.ofFn_natDegree_lt (by omega : 1≤k) (x-y)).trans_le hk)
    funext j
    have h1 := congrArg (fun p : ℝ[X] => p.coeff j.val) hF
    apply sub_eq_zero.mp
    simpa [F,j.isLt] using h1
  rw [heq]
  exact (Matrix.PosDef.diagonal vz).conjTranspose_mul_mul_same inj

theorem CharacteristicData.ratio_eq_poleSum {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (t : ℝ) (ht : ∀ i, t ≠ data.c i) :
    -((symbolParts (List.ofFn α)).2.eval t) / ((symbolParts (List.ofFn α)).1.eval t) =
      poleSum data.c (fun i => data.scale * data.w i) t := by
  rw [data.real_eq,data.imag_eq,eval_finset_sum,Finset.sum_neg_distrib.symm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i),eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  have hn := Lagrange.eval_nodal_not_at_node (s:=Finset.univ.erase i) (fun a _ => ht a)
  field_simp [hn,sub_ne_zero.mpr (ht i),sub_ne_zero.mpr (ht i).symm]
  ring

/-- Every Taylor Hankel determinant of the symbol ratio through order d
is positive in this phase chart. -/
theorem CharacteristicData.ratio_hankel_det_pos {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (k : ℕ) (hk : k ≤ d) (t : ℝ) (ht : ∀ i, t ≠ data.c i) :
    0 < (taylorHankel (fun x => -((symbolParts (List.ofFn α)).2.eval x) /
      ((symbolParts (List.ofFn α)).1.eval x)) t k).det := by
  have hood : ∀ᶠ x in 𝓝 t, ∀ i, x ≠ data.c i :=
    eventually_all.mpr (fun i => eventually_ne_nhds (ht i))
  have eq := hood.mono (fun x hx => data.ratio_eq_poleSum x hx)
  have heq : taylorHankel (fun x => -((symbolParts (List.ofFn α)).2.eval x) /
      ((symbolParts (List.ofFn α)).1.eval x)) t k =
      taylorHankel (poleSum data.c (fun i => data.scale*data.w i)) t k := by
    ext i j
    exact congrArg (· / _) (Filter.EventuallyEq.iteratedDeriv_eq _ eq)
  rw [heq]
  exact (pole_hankel_pos hk data.c _ data.injective (fun i => mul_pos data.scale_pos (data.positive i)) t ht).det_pos

end MixedLoewner.Characteristic
