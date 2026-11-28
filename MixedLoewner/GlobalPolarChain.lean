import MixedLoewner.AngularTestInput

/-! Global periodic angular coefficient data and an everywhere positive
monic differential remainder chain for the physical mixed operator. Centered
affine charts prove the signs even where any fixed affine coordinate breaks. -/
noncomputable section
open Complex Matrix Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Characteristic Analytic

private theorem kappa_regular {d : ℕ} (hd : 0<d) (n : ℕ) (hn : 0<n) (α : Fin d → ℂ)
    (ha : ∀ i, 0<(α i).im) (t : ℝ) : AnalyticAt ℝ (kappa n α) t ∧ 0<kappa n α t := by
  let Y := (realSymbol α).eval
  let X := (companionSymbol α).eval
  have reg (P : ℝ[X]) : AnalyticAt ℝ P.eval t := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
    | monomial j a => simpa only [eval_monomial] using (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=t)).fun_mul (analyticAt_id.pow j)
  have y : AnalyticAt ℝ Y t := reg _
  have x : AnalyticAt ℝ X t := reg _
  have w : 0 < wronskian Y X t := stable_wronskian_pos hd α ha t
  have pos : 0 < principalNorm Y X t := by
    by_contra! h
    change Y t^2+X t^2≤0 at h
    have y' : Y t=0 := by nlinarith [sq_nonneg (X t)]
    have x' : X t=0 := by nlinarith [sq_nonneg (Y t)]
    simp [wronskian,y',x'] at w
  refine ⟨(analyticAt_const.mul ((y.mul x.deriv).sub (x.mul y.deriv))).div
    ((y.pow 2).add (x.pow 2)) pos.ne', div_pos (mul_pos (Nat.cast_pos.mpr hn) w) pos⟩

private theorem delta_scale_right (k : ℕ) (P Q : Row) (a : ℝ → ℝ) (x : ℝ) (hp : RegularAt P x)
    (hq : RegularAt Q x) (ha : AnalyticAt ℝ a x) : delta k P (scale a Q) x = a x^k * delta k P Q x := by
  simpa [scale,Pi.add_def] using delta_change k 1 0 0 a P Q x analyticAt_const analyticAt_const analyticAt_const ha hp hq

/-- The intrinsic angular pair before the strictly positive normalization of
its second row. Its subresultants have the required signs everywhere. -/
theorem polar_delta_sign (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ)
    (hm : bs.length≤m) (c : ℝ) (k : ℕ) (hk : 0<k) (hkd : k≤(b::bs).length) :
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
  have hn : (rotateFactors (angle c) bs).length+1 ≤ n := by dsimp [n]; omega
  have D := stable_chain_rows n hn α hα 0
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
    | succ j => exact D.boundQ _ (by dsimp [d] at hj; simp [List.length_cons] at hj; omega)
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
  have hh := D.signs k hk (by simpa [d,hd] using hkd)
  change 0 < _ * delta k p (delay q) 0 at hh
  rw [show τ c=0 by simp [τ]]
  simpa only [mul_left_comm] using mul_pos (pow_pos kR.2 k) hh

private theorem delta_one' (p q : Row) (t : ℝ) : delta 1 p q t = p 0 t*q 1 t - p 1 t*q 0 t := by
  rw [delta,← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm,Matrix.det_fin_two];rfl

/-- The positive coefficient of the first nonzero imaginary row. -/
def angularKappa (bs : List ℂ) (m : ℕ) := (normalizedPolarRows bs m).2 1

def angularCompanion (bs : List ℂ) (m : ℕ) : Row := fun j t =>
  (normalizedPolarRows bs m).2 (j+1) t / angularKappa bs m t

theorem angularKappa_pos (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : bs.length≤m) (c : ℝ) :
    0 < angularKappa (b::bs) m c := by
  have hs := polar_delta_sign b bs hb m hm c 1 (by decide) (by simp)
  have hhead := normalizedPolar_head (b::bs) hb m
  simp only [delta_one',hhead.1,hhead.2,Pi.one_apply,Pi.zero_apply,one_mul,mul_zero,sub_zero] at hs
  simpa [angularKappa] using hs

/-- Monicity, analyticity, finite order and all minor signs for the two
intrinsic coefficient rows at every angle. -/
theorem physical_angular_rows (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : bs.length≤m) (c : ℝ) :
    ChainRowData bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) c := by
  let l := b::bs
  let R := normalizedPolarRows l m
  let K := angularKappa l m
  let Q := angularCompanion l m
  have hk (t : ℝ) : 0 < K t := angularKappa_pos b bs hb m hm t
  have hh := normalizedPolar_head l hb m
  have hr := normalizedPolar_regular l hb m c
  have hbnd := normalizedPolar_bounded l m
  have pad : delay Q = scale (fun t => (K t)⁻¹) R.2 := by
    funext j t
    cases j with
    | zero => change 0 = _ * (normalizedPolarRows l m).2 0 t; rw [hh.2]; simp
    | succ j => exact div_eq_inv_mul _ _
  refine ⟨hh.1,funext (fun t => div_self (hk t).ne'),hr.1,fun j => (hr.2 (j+1)).div (hr.2 1) (hk c).ne',
    hbnd.1,fun j hj => funext fun t => ?_,fun k h0 h1 => ?_⟩
  · change _ / _ = 0
    change (normalizedPolarRows l m).2 (j+1) t / _ = 0
    rw [hbnd.2 (j+1) (by change bs.length+1 < j+1; omega),Pi.zero_apply,zero_div]
  · change 0 < _*delta k R.1 (delay Q) c
    rw [pad,delta_scale_right k R.1 R.2 (fun t => (K t)⁻¹) c hr.1 hr.2 ((hr.2 1).inv (hk c).ne')]
    have hpos := polar_delta_sign b bs hb m hm c k h0 h1
    simpa only [mul_left_comm] using mul_pos (pow_pos (inv_pos.mpr (hk c)) k) hpos

/-- A single chain of globally analytic remainder coefficients with all
remainders positive, valid across every angular coordinate seam. -/
theorem physical_global_angular_chain (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ) (hm : bs.length≤m) :
    GlobalPositiveChain bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) := by
  let h := physical_angular_rows b bs hb m hm
  exact global_positive_chain _ _ _ (h 0).headP (h 0).headQ (fun t => (h t).regularP)
    (fun t => (h t).regularQ) (h 0).boundP (h 0).boundQ (fun t => (h t).signs)

theorem physical_angular_rows_periodic (bs : List ℂ) (m : ℕ) :
    (∀ j, Function.Periodic ((normalizedPolarRows bs m).1 j) (2*Real.pi)) ∧
    (∀ j, Function.Periodic ((angularCompanion bs m) j) (2*Real.pi)) ∧
    Function.Periodic (angularKappa bs m) (2*Real.pi) := by
  obtain ⟨hp,hq⟩ := normalizedPolar_periodic bs m
  exact ⟨hp,fun j => (hq (j+1)).div (hq 1),hq 1⟩

end MixedLoewner.SlopeOperator
