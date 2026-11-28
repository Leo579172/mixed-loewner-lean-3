import MixedLoewner.AngularMonicPair
import MixedLoewner.AngularGlobalChain
import MixedLoewner.SlopeMinorQuotient
import MixedLoewner.StableShear

/-! The monic slope operators of every monic stable symbol have a strictly
positive differential remainder chain at every real slope, including the
zeros of its real part. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open TaylorToeplitz AngularSubresultant Characteristic

def realSymbol {d : ℕ} (α : Fin d → ℂ) : ℝ[X] := (symbolParts (List.ofFn α)).1
def companionSymbol {d : ℕ} (α : Fin d → ℂ) : ℝ[X] := -(symbolParts (List.ofFn α)).2

private theorem Yval {d : ℕ} (α : Fin d → ℂ) (t : ℝ) : (realSymbol α).eval t=(symbol α t).re :=
  (symbol_parts_eval α t).1
private theorem Xval {d : ℕ} (α : Fin d → ℂ) (t : ℝ) : (companionSymbol α).eval t= -(symbol α t).im := by
  rw [companionSymbol,eval_neg,(symbol_parts_eval α t).2]

private theorem analyticPoly (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=x)).fun_mul (analyticAt_id.pow n)

private theorem slope_regular (n : ℕ) (P : ℝ[X]) (t : ℝ) : RegularAt (slopeRow n P.eval) t := by
  intro i
  have he : slopeRow n P.eval i = fun t => ((-1:ℝ)^i*n.ascFactorial i)*(hasseDeriv i P).eval t :=
    funext fun _ => by simp only [slopeRow,polynomial_jet]
  rw [he]; exact analyticAt_const.fun_mul (analyticPoly _ _)

private theorem slope_add (n : ℕ) (P Q : ℝ[X]) :
    slopeRow n (P+Q).eval = slopeRow n P.eval + slopeRow n Q.eval := by
  funext i t
  change _ * jet (P+Q).eval t i = _ * jet P.eval t i + _ * jet Q.eval t i
  rw [polynomial_jet (P+Q),polynomial_jet P,polynomial_jet Q]
  simp [eval_add,mul_add]

private theorem delta_shear (n k : ℕ) (P Q : ℝ[X]) (t : ℝ) :
    delta k (slopeRow n (P+Q).eval) (slopeRow n Q.eval) t = delta k (slopeRow n P.eval) (slopeRow n Q.eval) t := by
  rw [slope_add]
  simpa [scale,Pi.add_def] using delta_change k 1 1 0 1 (slopeRow n P.eval) (slopeRow n Q.eval) t
    analyticAt_const analyticAt_const analyticAt_const analyticAt_const (slope_regular _ _ _) (slope_regular _ _ _)

private theorem sign_regular {d : ℕ} {α : Fin d → ℂ} (D : CharacteristicData α)
    (n k : ℕ) (hn : k≤n) (hd : k≤d) (t : ℝ) (hy : (realSymbol α).eval t≠0) :
    0 < (-1:ℝ)^(k+k.choose 2) * delta k (slopeRow n (realSymbol α).eval) (slopeRow n (companionSymbol α).eval) t := by
  have ht (i : Fin d) : t ≠ D.c i := by
    rintro rfl
    exact hy (by rw [realSymbol,D.real_eq,Lagrange.eval_nodal_at_node (Finset.mem_univ i)])
  obtain ⟨hh,he⟩ := slope_delta_signed D n k hn hd t ht
  change _ = _ at he
  simp only [realSymbol,companionSymbol,eval_neg]
  rw [he,←mul_assoc,←mul_pow]
  norm_num only [neg_mul_neg,one_mul,one_pow]
  have hpos : 0 < ((symbolParts (List.ofFn α)).1.eval t)^(k+k) := by
    rw [pow_add,←sq]; exact sq_pos_of_ne_zero (pow_ne_zero _ hy)
  exact mul_pos (mul_pos (factorialWeight_pos _ _) hpos) hh

/-- Signed nonvanishing of every raw minor at all real slopes, without any
exclusion at characteristic nodes. -/
theorem slope_delta_signed_all {d : ℕ} (hd : 0 < d) (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im)
    (n k : ℕ) (hkn : k≤n) (hkd : k≤d) (t : ℝ) :
    0 < (-1:ℝ)^(k+k.choose 2) * delta k (slopeRow n (realSymbol α).eval) (slopeRow n (companionSymbol α).eval) t := by
  by_cases hy : (realSymbol α).eval t = 0
  · obtain ⟨l,hl,hα,hE⟩ := exists_sheared_stable_symbol α ha
    obtain ⟨D⟩ := stable_characteristic_data (show 0<l.length by omega) l.get hα
    have hY : realSymbol l.get = realSymbol α + companionSymbol α := by
      apply Polynomial.funext
      intro x
      rw [eval_add,Yval,Yval,Xval,(hE x).1]; ring
    have hX : companionSymbol l.get = companionSymbol α := by
      apply Polynomial.funext
      intro x
      rw [Xval,Xval,(hE x).2]
    have hnz : (realSymbol l.get).eval t≠0 := by
      rw [hY,eval_add,hy,zero_add,Xval,neg_ne_zero]
      intro hi
      exact stable_symbol_ne_zero α ha t (Complex.ext (by simpa [Yval] using hy) (by simpa using hi))
    have h := sign_regular D n k hkn (by omega) t hnz
    rwa [hY,hX,delta_shear] at h
  · obtain ⟨D⟩ := stable_characteristic_data hd α ha
    exact sign_regular D n k hkn hkd t hy

private theorem delta_one' (p q : Row) (t : ℝ) : delta 1 p q t = p 0 t*q 1 t - p 1 t*q 0 t := by
  rw [delta,← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm,Matrix.det_fin_two]
  rfl

private theorem raw_zero (n : ℕ) (Y : ℝ → ℝ) (t : ℝ) : slopeRow n Y 0 t = Y t := by simp [slopeRow,jet]
private theorem raw_one (n : ℕ) (Y : ℝ → ℝ) (t : ℝ) : slopeRow n Y 1 t = -(n:ℝ)*deriv Y t := by
  simp [slopeRow,jet,Nat.ascFactorial_succ]

theorem stable_wronskian_pos {d : ℕ} (hd : 0 < d) (α : Fin d → ℂ) (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    0 < wronskian (realSymbol α).eval (companionSymbol α).eval t := by
  have hs := slope_delta_signed_all hd α ha 1 1 (by decide) (by omega) t
  rw [delta_one'] at hs
  simp only [raw_zero,raw_one,Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.add_zero,pow_one,
    Nat.cast_one,neg_one_mul] at hs
  unfold wronskian; linarith

/-- Principal order-d and complementary order-(d−1) rows, with their formal
leading coefficients normalized to one. -/
def principalRow {d : ℕ} (n : ℕ) (α : Fin d → ℂ) : Row :=
  let Y := (realSymbol α).eval
  let X := (companionSymbol α).eval
  monicP Y X (slopeRow n Y) (slopeRow n X)

def complementaryRow {d : ℕ} (n : ℕ) (α : Fin d → ℂ) : Row :=
  let Y := (realSymbol α).eval
  let X := (companionSymbol α).eval
  fun j => monicQ n Y X (slopeRow n Y) (slopeRow n X) (j+1)

private theorem bounded_slope (n : ℕ) (A : ℝ[X]) {d : ℕ} (h : A.natDegree ≤ d) : Bounded (slopeRow n A.eval) d := by
  intro j hj
  funext z
  simp [slopeRow,polynomial_jet,hasseDeriv_eq_zero_of_lt_natDegree A j (by omega)]

/-- The exact data needed for monic differential division, with the formal
orders and germ regularity of both physical operators recorded separately. -/
structure ChainRowData (m : ℕ) (P Q : Row) (t : ℝ) : Prop where
  headP : P 0 = 1
  headQ : Q 0 = 1
  regularP : RegularAt P t
  regularQ : RegularAt Q t
  boundP : Bounded P (m+1)
  boundQ : Bounded Q m
  signs : ∀ k, 0 < k → k ≤ m+1 → 0 < (-1:ℝ)^(k*(k-1)/2) * delta k P (delay Q) t

theorem stable_chain_rows {m : ℕ} (n : ℕ) (hn : m+1 ≤ n) (α : Fin (m+1) → ℂ)
    (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    ChainRowData m (principalRow n α) (complementaryRow n α) t := by
  let Y := (realSymbol α).eval
  let X := (companionSymbol α).eval
  let p := slopeRow n Y
  let q := slopeRow n X
  let P := monicP Y X p q
  let Q := monicQ n Y X p q
  have hn' : 0<n := by omega
  have hW (t : ℝ) : 0 < wronskian Y X t := stable_wronskian_pos (by omega) α ha t
  have hbase (t : ℝ) : P 0 t = 1 ∧ Q 0 t = 0 ∧ Q 1 t=1 :=
    monic_pair_leading n Y X p q t hn' (hW t) (raw_zero _ _ _) (raw_zero _ _ _) (raw_one _ _ _) (raw_one _ _ _)
  have hY : AnalyticAt ℝ Y t := analyticPoly _ _
  have hX : AnalyticAt ℝ X t := analyticPoly _ _
  have hp : RegularAt p t := slope_regular _ _ _
  have hq : RegularAt q t := slope_regular _ _ _
  have hw : AnalyticAt ℝ (wronskian Y X) t := (hY.fun_mul hX.deriv).fun_sub (hX.fun_mul hY.deriv)
  have hv : AnalyticAt ℝ (principalNorm Y X) t := (hY.pow 2).fun_add (hX.pow 2)
  have hnorm : principalNorm Y X t ≠ 0 := by
    dsimp [principalNorm]; intro h
    have h0 : Y t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    have h1 : X t=0 := by nlinarith [sq_nonneg (X t),sq_nonneg (Y t)]
    have := hW t; simp [wronskian,h0,h1] at this
  have hden : (n:ℝ)*wronskian Y X t ≠ 0 := mul_ne_zero (by positivity) (hW t).ne'
  have hP (i : ℕ) : AnalyticAt ℝ (P i) t :=
    ((hY.div hv hnorm).fun_mul (hp i)).fun_add ((hX.div hv hnorm).fun_mul (hq i))
  have hQ (i : ℕ) : AnalyticAt ℝ (Q i) t :=
    ((hX.div (analyticAt_const.mul hw) hden).fun_mul (hp i)).fun_add
      ((hY.neg.div (analyticAt_const.mul hw) hden).fun_mul (hq i))
  have degs := symbol_parts_degrees (List.ofFn α)
  simp only [List.length_ofFn] at degs
  have bp : Bounded p (m+1) := bounded_slope n _ (natDegree_le_iff_degree_le.mpr degs.2.1.le)
  have bq : Bounded q (m+1) := bounded_slope n _ (natDegree_le_iff_degree_le.mpr
    (degree_neg_le_of_le degs.2.2.le))
  have pad : delay (complementaryRow n α) = Q := by
    funext j x; cases j with
    | zero => exact (hbase x).2.1.symm
    | succ j => rfl
  refine ⟨(funext fun x => (hbase x).1), (funext fun x => (hbase x).2.2), hP, (fun i => hQ (i+1)), ?_, ?_, ?_⟩
  · intro j hj
    funext x; change P j x = 0; simp [P,monicP,scale,bp j hj,bq j hj]
  · intro j hj
    funext x
    change Q (j+1) x = 0
    simp [Q,monicQ,scale,bp (j+1) (by omega),bq (j+1) (by omega)]
  · intro k _ hk
    rw [pad]
    apply monic_pair_sign k n Y X p q t hY hX hp hq hn' (hW t)
    have hs := slope_delta_signed_all (by omega) α ha n k (by omega) hk t
    simpa only [pow_add,Nat.choose_two_right] using hs

/-- One globally analytic positive chain works simultaneously for every real
affine slope, including all real characteristics of the original symbol. -/
theorem stable_global_positive_chain {m : ℕ} (n : ℕ) (hn : m+1 ≤ n) (α : Fin (m+1) → ℂ)
    (ha : ∀ i, 0 < (α i).im) : GlobalPositiveChain m (principalRow n α) (complementaryRow n α) := by
  let h := stable_chain_rows n hn α ha
  exact global_positive_chain m _ _ (h 0).headP (h 0).headQ (fun x => (h x).regularP)
    (fun x => (h x).regularQ) (h 0).boundP (h 0).boundQ (fun t => (h t).signs)

/-- The local specialization of the global chain. -/
theorem stable_positive_chain {m : ℕ} (n : ℕ) (hn : m+1 ≤ n) (α : Fin (m+1) → ℂ)
    (ha : ∀ i, 0 < (α i).im) (t : ℝ) : PositiveChain t m (principalRow n α) (complementaryRow n α) :=
  (stable_global_positive_chain n hn α ha).atPoint t

end MixedLoewner.SlopeOperator
