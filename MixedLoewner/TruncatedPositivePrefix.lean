import MixedLoewner.SlopeAllSigns
import MixedLoewner.GlobalPolarChain

/-! # A genuinely truncated positive differential chain

This construction uses signs only through the retained minor rank. The
terminal row has the stated differential order; it is not asserted
to be the identity. This supplies the algebraic chain prefix needed in
Sections 10 and 13 of the updated paper. The terminal-kernel Chebyshev and
weighted Rolle theorems are separate, and are not assumed or claimed here.
-/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.AngularSubresultant

inductive GlobalPositivePrefix (terminalOrder : ℕ) : ℕ → Row → Row → Prop
  | terminal {p q : Row}
      (hp0 : p 0 = 1) (hq0 : q 0 = 1)
      (hp : ∀ t, RegularAt p t) (hq : ∀ t, RegularAt q t)
      (bp : Bounded p (terminalOrder+1)) (bq : Bounded q terminalOrder) :
      GlobalPositivePrefix terminalOrder 0 p q
  | step {n : ℕ} {p q s : Row} {a r : ℝ → ℝ}
      (hs0 : s 0=1) (hs : ∀ t, RegularAt s t) (bounded : Bounded s (terminalOrder+n))
      (ha : ∀ t, AnalyticAt ℝ a t) (hr : ∀ t, AnalyticAt ℝ r t) (positive : ∀ t, 0<r t)
      (equation : p = prolong q + delay (scale a q) - delay (delay (scale r s)))
      (tail : GlobalPositivePrefix terminalOrder n q s) : GlobalPositivePrefix terminalOrder (n+1) p q

theorem global_positive_prefix (terminalOrder n : ℕ) (p q : Row) (hp0 : p 0=1) (hq0 : q 0=1)
    (hp : ∀ t, RegularAt p t) (hq : ∀ t, RegularAt q t)
    (bp : Bounded p (terminalOrder+n+1)) (bq : Bounded q (terminalOrder+n))
    (sign : ∀ t k, 0 < k → k ≤ n+1 → 0 < (-1:ℝ)^(k*(k-1)/2) * delta k p (delay q) t) :
    GlobalPositivePrefix terminalOrder n p q := by
  induction n generalizing p q with
  | zero =>
    exact GlobalPositivePrefix.terminal hp0 hq0 hp hq (by simpa using bp) (by simpa using bq)
  | succ n ih =>
    let u := raw p q
    let s := normalize u
    let r (x : ℝ) := -(u 0 x)
    let a := quotient p q
    have hu (t : ℝ) : RegularAt u t := regular_raw (hp t) (hq t)
    have hr (t : ℝ) : 0<r t := by
      have h := sign t 2 (by decide) (by omega)
      rw [delta_two p q hp0 hq0] at h
      norm_num at h
      exact neg_pos.mpr h
    have hz (t : ℝ) : u 0 t ≠ 0 := ne_of_lt (neg_pos.mp (hr t))
    have hs (t : ℝ) : RegularAt s t := regular_normalize (hu t) (hz t)
    have hs0 : s 0=1 := rfl
    have bp' : Bounded p ((terminalOrder+n)+2) := by
      convert bp using 1
    have bq' : Bounded q ((terminalOrder+n)+1) := by
      convert bq using 1
    have bs : Bounded s (terminalOrder+n) := bounded_normalized_raw bp' bq' 
    refine GlobalPositivePrefix.step hs0 hs bs (fun t => regular_quotient (hp t) (hq t))
      (fun t => (hu t 0).neg) hr ?_ ?_
    · have hn (j : ℕ) (x : ℝ) : u j x = -(scale r s j x) := by
        simpa [r,s,scale] using (scale_normalize (hu x) (hz x) j).self_of_nhds
      have hd := division p q hp0 hq0
      funext j x
      match j with
      | 0 => simpa [delay] using congrFun (congrFun hd 0) x
      | 1 => simpa [delay,a] using congrFun (congrFun hd 1) x
      | j+2 =>
        have h := congrFun (congrFun hd (j+2)) x
        change p (j+2) x = prolong q (j+2) x + scale a q (j+1) x + u j x at h
        change _ = prolong q (j+2) x + scale a q (j+1) x - scale r s j x
        rw [hn] at h; exact h
    · apply ih q s hq0 hs0 hq hs bq' bs
      intro t k hk hkn
      have h := sign t (k+1) (by omega) (by omega)
      have signNext : (-1:ℝ)^((k+1)*((k+1)-1)/2)=(-1:ℝ)^k*(-1:ℝ)^(k*(k-1)/2) := by
        rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ' k 1,Nat.choose_one_right,pow_add]
      rw [signNext,delta_recursion k p q t hp0 hq0 (hp t) (hq t) (hz t)] at h
      have e : (-1:ℝ)^k * (-1)^(k*(k-1)/2) * (u 0 t^k * delta k q (delay s) t) =
          r t ^ k * ((-1)^(k*(k-1)/2) * delta k q (delay s) t) := by
        rw [show r t = (-1)*u 0 t by simp [r],mul_pow]; ring
      rw [e] at h
      exact pos_of_mul_pos_right h (pow_pos (hr t) k).le


end MixedLoewner.AngularSubresultant

namespace MixedLoewner.SlopeOperator
open Polynomial Matrix Filter
open scoped Topology BigOperators
open TaylorToeplitz AngularSubresultant Characteristic
-- Reuse the polynomial regularity and leading-row calculations proved
-- privately in SlopeAllSigns; these remain ordinary checked source dependencies.
open private analyticPoly slope_regular raw_zero raw_one bounded_slope from MixedLoewner.SlopeAllSigns

structure PrefixChainRowData (m N : ℕ) (P Q : Row) (t : ℝ) : Prop where
  headP : P 0 = 1
  headQ : Q 0 = 1
  regularP : RegularAt P t
  regularQ : RegularAt Q t
  boundP : Bounded P (m+1)
  boundQ : Bounded Q m
  signs : ∀ k, 0 < k → k ≤ m+1 → k ≤ N → 0 < (-1:ℝ)^(k*(k-1)/2) * delta k P (delay Q) t

theorem stable_prefix_chain_rows {m : ℕ} (n : ℕ) (hn : 0 < n) (α : Fin (m+1) → ℂ)
    (ha : ∀ i, 0 < (α i).im) (t : ℝ) :
    PrefixChainRowData m n (principalRow n α) (complementaryRow n α) t := by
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
  · intro k _ hk hkn
    rw [pad]
    apply monic_pair_sign k n Y X p q t hY hX hp hq hn' (hW t)
    have hs := slope_delta_signed_all (by omega) α ha n k hkn hk t
    simpa only [pow_add,Nat.choose_two_right] using hs


/-- The stable affine pair has precisely the available positive prefix in
low degree: retain minors through N, ending in differential order d-N.
This does not assert that the next raw remainder vanishes. -/
theorem stable_truncated_positive_chain {m : ℕ} (N : ℕ) (hN : 0 < N)
    (hNm : N ≤ m+1) (α : Fin (m+1) → ℂ) (ha : ∀ i, 0 < (α i).im) :
    GlobalPositivePrefix (m+1-N) (N-1) (principalRow N α) (complementaryRow N α) := by
  let h := stable_prefix_chain_rows N hN α ha
  apply global_positive_prefix _ _ _ _ (h 0).headP (h 0).headQ
    (fun t => (h t).regularP) (fun t => (h t).regularQ)
  · convert (h 0).boundP using 1
    omega
  · convert (h 0).boundQ using 1
    omega
  · intro t k hk hkn
    exact (h t).signs k hk (by omega) (by omega)

end MixedLoewner.SlopeOperator

namespace MixedLoewner.SlopeOperator
open Complex Matrix Polynomial Filter
open scoped Topology BigOperators
open AngularSubresultant Characteristic Analytic
-- Reuse the positive kappa and row-scaling calculations in GlobalPolarChain.
open private kappa_regular delta_scale_right delta_one' from MixedLoewner.GlobalPolarChain

theorem polar_delta_prefix_sign (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ)
    (c : ℝ) (k : ℕ) (hk : 0<k) (hkd : k≤(b::bs).length) (hkn : k≤m+1) :
    let R := normalizedPolarRows (b::bs) m
    0 < (-1:ℝ)^(k*(k-1)/2)*delta k R.1 R.2 c := by
  let d := (b::bs).length
  let M := m+d
  let R := normalizedPolarRows (b::bs) m
  let α := physicalShifts (rotateFactors (angle c) (b::bs))
  let n := m+1
  let p := principalRow n α
  let q := complementaryRow n α
  let K := kappa n α
  let τ := fun x : ℝ => Real.tan (x-c)
  let γ := fun x : ℝ => Real.cos (x-c)^M
  let a := fun x : ℝ => speed (x-c)^d * γ x
  let h (j : Fin k ⊕ Fin k) := d+k-1-(finSumFinEquiv j).val
  let f (j : Fin k ⊕ Fin k) (u : ℝ) := u^(h j)/(h j).factorial
  have hd : (rotateFactors (angle c) bs).length=bs.length := by simp [rotateFactors]
  have hr := rotateFactors_admissible (angle c) (angle_norm c) _ hb
  have hα (i : Fin ((rotateFactors (angle c) bs).length+1)) : 0 < (α i).im := shift_pos (hr _ (List.get_mem _ _))
  have hn : 0 < n := by dsimp [n]; omega
  have D := stable_prefix_chain_rows n hn α hα 0
  have kR := kappa_regular (show 0 < (rotateFactors (angle c) (b::bs)).length by simp [rotateFactors]) n (by dsimp [n];omega) α hα 0
  have rb := normalizedPolar_regular (b::bs) hb m c
  have bb := normalizedPolar_bounded (b::bs) m
  have hγ : AnalyticAt ℝ γ c := (Real.contDiff_cos.contDiffAt.analyticAt.comp (analyticAt_id.fun_sub analyticAt_const)).pow _
  have hcos : Real.cos (c-c) ≠ 0 := by simp
  have hτ : AnalyticAt ℝ τ c := by
    dsimp [τ]; simp only [Real.tan_eq_sin_div_cos]
    exact (Real.contDiff_sin.contDiffAt.analyticAt.comp (analyticAt_id.fun_sub analyticAt_const)).fun_div
      (Real.contDiff_cos.contDiffAt.analyticAt.comp (analyticAt_id.fun_sub analyticAt_const)) hcos
  have hsp : AnalyticAt ℝ (fun x : ℝ => speed (x-c)) c := analyticAt_const.div
    ((Real.contDiff_cos.contDiffAt.analyticAt.comp (analyticAt_id.fun_sub analyticAt_const)).pow 2) (pow_ne_zero _ hcos)
  have ha : AnalyticAt ℝ a c := (hsp.pow d).fun_mul hγ
  have hjet (j : Fin k ⊕ Fin k) (i : ℕ) : iteratedDeriv i (f j) (τ c)=if i=h j then 1 else 0 := by
    simpa only [f,τ,sub_self,Real.tan_zero,sub_zero] using shiftedMonomial_derivatives 0 (h j) i
  have he (j : Fin k ⊕ Fin k) := angularTest_action b bs hb m c (h j) (by
    have hM : d = bs.length+1 := rfl
    change d+k-1-(finSumFinEquiv j).val ≤ m+d; omega)
  have hq_b : Bounded (delay q) d := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact D.boundQ _ (by simp only [List.length_map]; dsimp [d] at hj; omega)
  have hkp : RegularAt p (τ c) := by simpa [τ] using D.regularP
  have hkq : RegularAt (delay q) (τ c) := by simpa [τ] using (regular_delay D.regularQ)
  have hK : AnalyticAt ℝ K (τ c) := by simpa [τ] using kR.1
  have sig := delta_centered_gauge d k hkd R.1 R.2 p (scale K (delay q)) c γ a a τ hγ ha ha hτ
    (by simp [γ]) (by simp [a,speed,γ]) (by simp [a,speed,γ]) (by
      change deriv (fun y => Real.tan (y-c)) c=1
      rw [deriv_comp_sub_const,(Real.hasDerivAt_tan hcos).deriv]; simp) hkp (fun i => hK.fun_mul (hkq i)) rb.1 rb.2
    (by simpa [d,hd] using D.boundP) (fun j hj => funext fun x => by simp [scale,hq_b j hj]) bb.1 bb.2 f
    (fun j => (analyticAt_id.pow (h j)).div analyticAt_const (by positivity)) hjet (fun j => (he j).1) (fun j => (he j).2)
  change 0 < _ * delta k R.1 R.2 c
  rw [sig,delta_scale_right k p (delay q) K (τ c) hkp hkq hK]
  have hh := D.signs k hk (by simpa [d,hd] using hkd) hkn
  change 0 < _ * delta k p (delay q) 0 at hh
  rw [show τ c=0 by simp [τ]]
  simpa only [mul_left_comm] using mul_pos (pow_pos kR.2 k) hh

theorem angularKappa_pos_all_degrees (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (c : ℝ) :
    0 < angularKappa (b::bs) m c := by
  have hs := polar_delta_prefix_sign b bs hb m c 1 (by decide) (by simp) (by omega)
  have hhead := normalizedPolar_head (b::bs) hb m
  simp only [delta_one',hhead.1,hhead.2,Pi.one_apply,Pi.zero_apply,one_mul,mul_zero,sub_zero] at hs
  simpa [angularKappa] using hs

/-- Monicity, analyticity, finite order and all minor signs for the two
intrinsic coefficient rows at every angle, up to the retained minor rank. -/
theorem physical_angular_prefix_rows (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (c : ℝ) :
    PrefixChainRowData bs.length (m+1) (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) c := by
  let l := b::bs
  let R := normalizedPolarRows l m
  let K := angularKappa l m
  let Q := angularCompanion l m
  have hk (t : ℝ) : 0 < K t := angularKappa_pos_all_degrees b bs hb m t
  have hh := normalizedPolar_head l hb m
  have hr := normalizedPolar_regular l hb m c
  have hbnd := normalizedPolar_bounded l m
  have pad : delay Q = scale (fun t => (K t)⁻¹) R.2 := by
    funext j t
    cases j with
    | zero => change 0 = _ * (normalizedPolarRows l m).2 0 t; rw [hh.2]; simp
    | succ j => exact div_eq_inv_mul _ _
  refine ⟨hh.1,funext (fun t => div_self (hk t).ne'),hr.1,fun j => (hr.2 (j+1)).div (hr.2 1) (hk c).ne',
    hbnd.1,fun j hj => funext fun t => ?_,fun k h0 h1 hkn => ?_⟩
  · change _ / _ = 0
    change (normalizedPolarRows l m).2 (j+1) t / _ = 0
    rw [hbnd.2 (j+1) (by change bs.length+1 < j+1; omega),Pi.zero_apply,zero_div]
  · change 0 < _*delta k R.1 (delay Q) c
    rw [pad,delta_scale_right k R.1 R.2 (fun t => (K t)⁻¹) c hr.1 hr.2 ((hr.2 1).inv (hk c).ne')]
    have hpos := polar_delta_prefix_sign b bs hb m c k h0 h1 hkn
    simpa only [mul_left_comm] using mul_pos (pow_pos (inv_pos.mpr (hk c)) k) hpos


/-- The physical angular operator has the positive prefix available in
low effective degrees. Here `m = n-d`, so the retained minor count is
`N = m+1` and the terminal differential order is `d-N`.
No assertion about a terminal common right factor or its zeros is made. -/
theorem physical_truncated_global_angular_chain (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : m < (b::bs).length) :
    GlobalPositivePrefix ((b::bs).length-(m+1)) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) := by
  let h := physical_angular_prefix_rows b bs hb m
  apply global_positive_prefix _ _ _ _ (h 0).headP (h 0).headQ
    (fun t => (h t).regularP) (fun t => (h t).regularQ)
  · convert (h 0).boundP using 1
    simp only [List.length_cons] at hm ⊢
    omega
  · convert (h 0).boundQ using 1
    simp only [List.length_cons] at hm ⊢
    omega
  · intro t k hk hkn
    exact (h t).signs k hk (by simpa only [List.length_cons] using (hkn.trans (Nat.succ_le_of_lt hm))) hkn

end MixedLoewner.SlopeOperator
