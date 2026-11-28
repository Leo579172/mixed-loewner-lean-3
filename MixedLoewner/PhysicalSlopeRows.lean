import MixedLoewner.SlopeAllSigns
import MixedLoewner.SlopeSymbolGeometry
import MixedLoewner.AngularChainEvaluation

/-! # The real slope chain acts on the physical mixed operator

The constant phase and modulus of the principal slope polynomial cancel
in its normalized coefficients. Their two real components are exactly the
principal row and the positively weighted complementary row of the stable
symbol, including every characteristic node. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.SlopeOperator
open Characteristic TaylorToeplitz AngularSubresultant

def physicalShifts (bs : List ℂ) (i : Fin bs.length) := shift (bs.get i)
def phaseConstant (bs : List ℂ) := (bs.map (fun b => -ax b)).prod

theorem phaseConstant_ne (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) : phaseConstant bs≠0 := by
  induction bs with
  | nil => simp [phaseConstant]
  | cons b bs ih =>
    have hx : ax b≠0 := by
      apply div_ne_zero _ (by norm_num)
      intro he
      have H : b= -1 := by linear_combination he
      have hh := hb b (by simp); simp [H] at hh
    exact mul_ne_zero (neg_ne_zero.mpr hx) (ih (fun j hj => hb j (by simp [hj])))

private theorem embedded_eval (P : ℝ[X]) (t : ℝ) : (P.map ofRealHom).eval (t:ℂ)=P.eval t :=
  (eval_map ofRealHom _).trans (Polynomial.eval₂_hom _ _)

theorem physical_slope_split (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) :
    let α := physicalShifts bs
    slopeSymbol bs = C (phaseConstant bs) *
      ((realSymbol α).map ofRealHom - C I*(companionSymbol α).map ofRealHom) := by
  let α := physicalShifts bs
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  change (slopeSymbol bs).eval (t:ℂ)=_
  rw [slopeSymbol_split bs hb]
  have hprod : (bs.map (fun b => (t:ℂ)+shift b)).prod=symbol α t := by
    have he : bs.map (fun b => (t:ℂ)+shift b)=List.ofFn (fun i => (t:ℂ)+α i) := by
      calc
        _ = (List.ofFn bs.get).map (fun b => (t:ℂ)+shift b) := congrArg (List.map _) (List.ofFn_get bs).symm
        _ = _ := by rw [List.map_ofFn]; rfl
    rw [he,List.prod_ofFn,symbol]
  simp only [eval_mul,eval_C,eval_sub,embedded_eval,eval_list_prod,List.map_map,Function.comp_def,eval_add,eval_X]
  rw [hprod]
  change phaseConstant bs * symbol α t=phaseConstant bs *_
  congr 1
  simp only [realSymbol,companionSymbol,eval_neg,(symbol_parts_eval α t).1,(symbol_parts_eval α t).2,
    Complex.ofReal_neg,mul_neg,sub_neg_eq_add]
  change symbol α t = ↑((symbolParts (List.ofFn α)).1.eval t) + I*↑((symbolParts (List.ofFn α)).2.eval t)
  rw [(symbol_parts_eval α t).1,(symbol_parts_eval α t).2,mul_comm I,Complex.re_add_im]

private theorem hasse_embedded (j : ℕ) (Y : ℝ[X]) :
    hasseDeriv j (Y.map ofRealHom)=(hasseDeriv j Y).map ofRealHom := by
  ext k; simp [hasseDeriv_coeff,coeff_map]

private theorem hasse_Cmul (j : ℕ) (c : ℂ) (A : ℂ[X]) :
    hasseDeriv j (C c*A)=C c*hasseDeriv j A := by rw [←smul_eq_C_mul,map_smul,smul_eq_C_mul]

/-- The positive angular coefficient of the imaginary row on a slope chart. -/
def kappa {d : ℕ} (n : ℕ) (α : Fin d → ℂ) (t : ℝ) :=
  n*wronskian (realSymbol α).eval (companionSymbol α).eval t/
    principalNorm (realSymbol α).eval (companionSymbol α).eval t

theorem physical_normalizedRow (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (hd : 0<bs.length)
    (n : ℕ) (hn : 0<n) (j : ℕ) (t : ℝ) :
    let α := physicalShifts bs
    normalizedRow (slopeSymbol bs) n j t =
      (principalRow n α j t:ℂ) + I * (kappa n α t : ℝ) *
        (delay (complementaryRow n α) j t:ℂ) := by
  let α := physicalShifts bs
  let Y := realSymbol α
  let X := companionSymbol α
  let p := slopeRow n Y.eval
  let q := slopeRow n X.eval
  have ha (i : Fin bs.length) : 0<(α i).im := shift_pos (hb _ (List.get_mem _ _))
  let W := wronskian Y.eval X.eval t
  let N := principalNorm Y.eval X.eval t
  have hW : 0<W := stable_wronskian_pos hd α ha t
  have hN : 0<N := by
    change 0<Y.eval t^2+X.eval t^2
    by_contra! H
    have h₀ : Y.eval t=0 := by nlinarith [sq_nonneg (X.eval t)]
    have h₁ : X.eval t=0 := by nlinarith [sq_nonneg (Y.eval t)]
    change 0<Y.eval t*deriv X.eval t-X.eval t*deriv Y.eval t at hW
    simp [h₀,h₁] at hW
  have hdn : (n:ℝ)*W≠0 := (mul_pos (Nat.cast_pos.mpr hn) hW).ne'
  have hphase := phaseConstant_ne bs hb
  have hrow : (delay (complementaryRow n α) j t)=monicQ n Y.eval X.eval p q j t := by
    cases j with
    | zero => dsimp [delay,monicQ,scale,p,q,slopeRow]; simp [jet]; ring
    | succ j => rfl
  change normalizedRow (slopeSymbol bs) n j t = _ + _ * _ * (delay (complementaryRow n α) j t:ℂ)
  rw [hrow]
  have hY := slopeRow_polynomial n j Y t
  have hX := slopeRow_polynomial n j X t
  change (p j t:ℂ)=_ at hY
  change (q j t:ℂ)=_ at hX
  have he : normalizedRow (slopeSymbol bs) n j t =
      ((p j t:ℂ)-I*(q j t:ℂ))/(((Y.eval t:ℝ):ℂ)-I*((X.eval t:ℝ):ℂ)) := by
    rw [normalizedRow,physical_slope_split bs hb,hasse_Cmul,map_sub,hasse_Cmul]
    simp only [eval_mul,eval_C,eval_sub,hasse_embedded,embedded_eval]
    change _*(phaseConstant bs*(_-I*_))/(phaseConstant bs*(((Y.eval t:ℝ):ℂ)-I*((X.eval t:ℝ):ℂ)))=_
    rw [hY,hX,mul_left_comm, mul_div_mul_left _ _ hphase]
    ring
  rw [he]
  change ((p j t:ℂ)-I*(q j t:ℂ))/(((Y.eval t:ℝ):ℂ)-I*((X.eval t:ℝ):ℂ)) =
    ((Y.eval t/N*p j t + X.eval t/N*q j t:ℝ):ℂ)+I*(n*W/N:ℝ)*
    ((X.eval t/(n*W)*p j t + (-Y.eval t)/(n*W)*q j t:ℝ):ℂ)
  apply Complex.ext <;> simp only [Complex.div_re,Complex.div_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,zero_mul,one_mul,
    zero_add,mul_zero,sub_zero,zero_sub,add_zero,Complex.add_re,Complex.add_im,Complex.normSq_apply]
  all_goals simp only [neg_mul_neg,←sq]
  all_goals dsimp only [N,principalNorm] at hN ⊢
  all_goals field_simp [hdn,hN.ne'] <;> ring


/-- The complete normalized complex differential equals the two genuine
real row applications, with their relative positive orientation. -/
theorem physical_slope_action (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (n : ℕ) (hn : 0<n) (F : ℝ[X]) (t : ℝ) :
    let l := b::bs
    let α := physicalShifts l
    let A := slopeSymbol l
    0 < kappa n α t ∧
    (LA l.length n A (F.map ofRealHom)).eval (t:ℂ)/A.eval (t:ℂ) =
      ((applyRow l.length (principalRow n α) F.eval t:ℝ):ℂ) +
      I*(kappa n α t:ℝ)*(applyRow bs.length (complementaryRow n α) F.eval t:ℝ) := by
  let l := b::bs
  let α := physicalShifts l
  let A := slopeSymbol l
  have hd : 0<l.length := by simp [l]
  have hi (j : ℕ) : iteratedDeriv j F.eval t = ((derivative^[j]) F).eval t := by
    have hf : iteratedDeriv j F.eval = ((derivative^[j]) F).eval := by
      induction j with
      | zero => simp
      | succ j ih =>
        funext u; rw [iteratedDeriv_succ,ih,Polynomial.deriv,Function.iterate_succ_apply']
    exact congrFun hf t
  have hκ := (normalizedRow_orientation l hb (List.ne_nil_of_length_pos hd) n hn t).2
  rw [physical_normalizedRow l hb hd n hn] at hκ
  have ha (i : Fin l.length) : 0<(α i).im := shift_pos (hb _ (List.get_mem _ _))
  have hW := stable_wronskian_pos hd α ha t
  have hN : 0 < principalNorm (realSymbol α).eval (companionSymbol α).eval t := by
    dsimp [principalNorm]
    by_contra! H
    have hy : (realSymbol α).eval t=0 := by nlinarith [sq_nonneg ((companionSymbol α).eval t)]
    have hx : (companionSymbol α).eval t=0 := by nlinarith [sq_nonneg ((realSymbol α).eval t)]
    simp [wronskian,hy,hx] at hW
  refine ⟨div_pos (mul_pos (Nat.cast_pos.mpr hn) hW) hN,?_⟩
  let P := principalRow n α
  let Q := complementaryRow n α
  have hpart (j : ℕ) :
      (C (weight n j)*hasseDeriv j A*(derivative^[l.length-j]) (F.map ofRealHom)).eval (t:ℂ) / A.eval (t:ℂ) =
      ↑(P j t * iteratedDeriv (l.length-j) F.eval t) +
      I*(kappa n α t : ℝ)*↑(delay Q j t * iteratedDeriv (l.length-j) F.eval t) := by
    rw [iterate_derivative_map,eval_mul,embedded_eval,eval_mul,eval_C,←hi]
    rw [show ∀ x y z : ℂ, x*y/z=(x/z)*y by intros; ring]
    change normalizedRow A n j t * _ = _
    rw [physical_normalizedRow l hb hd n hn]
    push_cast
    dsimp only [P,Q,α,A]; ring
  change (LA l.length n A (F.map ofRealHom)).eval (t:ℂ)/A.eval (t:ℂ) =
    ((applyRow l.length P F.eval t:ℝ):ℂ)+I*(kappa n α t:ℝ)*(applyRow bs.length Q F.eval t:ℝ)
  rw [show applyRow bs.length Q F.eval=applyRow l.length (delay Q) F.eval from
    (applyRow_delay bs.length Q F.eval).symm]
  simp only [LA,eval_finset_sum,Finset.sum_div,hpart,Finset.sum_add_distrib,←Finset.mul_sum,applyRow,
    Complex.ofReal_sum]

end MixedLoewner.SlopeOperator
