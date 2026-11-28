import MixedLoewner.TerminalCutoffWitness
import MixedLoewner.ManuscriptCutoffModes
import MixedLoewner.PrimitiveAbsorption
import MixedLoewner.MovingCutoffPolynomial

/-! # The actual coefficient of a separately chosen pair of cutoff fits

At the common center, the next cutoff has zero companion derivative at rank r.
The present cutoff and the rank-r difference therefore have the same measured
r-th derivative. Comparing its two powers determines the order inequality
and the coefficient at a tie. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace
open private y_sub y_analytic from MixedLoewner.RankOneWaves
open private normalized_monomial_derivative from MixedLoewner.PrimitiveAbsorption

private theorem match_powers {i j : ℕ} {A B : ℝ → ℝ} (ha : ContinuousAt A 0)
    (hb : ContinuousAt B 0) (ge : i ≤ j)
    (eq : ∀ᶠ t : ℝ in 𝓝[>] 0, t^i*A t=t^j*B t) :
    A 0 = (0:ℝ)^(j-i)*B 0 := by
  have hc : ContinuousAt (fun t : ℝ => t^(j-i)*B t) 0 := (continuousAt_id.pow _).mul hb
  apply tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eq,self_mem_nhdsWithin] with t ht tp
  apply mul_left_cancel₀ (pow_ne_zero i (ne_of_gt (show 0<t from tp)))
  simpa only [← mul_assoc,← pow_add,Nat.add_sub_of_le ge] using ht

private theorem cutoff_powers {i j : ℕ} {A B : ℝ → ℝ} (ha : ContinuousAt A 0)
    (hb : ContinuousAt B 0) (ne : B 0 ≠ 0)
    (eq : ∀ᶠ t : ℝ in 𝓝[>] 0, t^i*A t=t^j*B t) :
    i ≤ j ∧ A 0 = if i=j then B 0 else 0 := by
  have le : i ≤ j := by
    by_contra! h
    have v := match_powers hb ha h.le (eq.mono fun _ v => v.symm)
    exact ne (by simpa only [zero_pow (Nat.sub_ne_zero_of_lt h),zero_mul] using v)
  refine ⟨le,?_⟩
  by_cases h : i=j
  · simpa [h] using match_powers ha hb le eq
  · simpa [h,zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne le h))] using match_powers ha hb le eq

private theorem sub_companion_jet {d : ℕ} (v w : Fin d → ℝ) (φ ψ : Fin d → ℝ → ℝ) {z : ℂ}
    (hφ : AnalyticAt ℝ (kernel v φ) z) (hψ : AnalyticAt ℝ (kernel v ψ) z) (j : ℕ) :
    verticalDerivs j (characteristicY v w (kernel v (fun i x=>φ i x-ψ i x))) z =
      verticalDerivs j (characteristicY v w (kernel v φ)) z - verticalDerivs j (characteristicY v w (kernel v ψ)) z := by
  have kernels : kernel v (fun i x=>φ i x-ψ i x) = kernel v φ-kernel v ψ := by
    funext x
    simp only [kernel,waves,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply]
  rw [kernels]
  have eq : characteristicY v w (kernel v φ-kernel v ψ) =ᶠ[𝓝 z]
      characteristicY v w (kernel v φ)-characteristicY v w (kernel v ψ) :=
    (hφ.eventually_analyticAt.and hψ.eventually_analyticAt).mono fun _ hz => y_sub v w hz.1 hz.2
  exact ((directions_congr_germ eq (List.replicate j I)).self_of_nhds).trans
    (directions_sub_analytic (y_analytic v w hφ) (y_analytic v w hψ) _)

private theorem iterated_eval_zero (Q : ℝ[X]) (r : ℕ) :
    iteratedDeriv r Q.eval 0 = (r.factorial:ℝ)*Q.coeff r := by
  rw [Crossings.iterated_polynomial_eval]
  change (derivative^[r] Q).eval 0=_
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp [Nat.descFactorial_self,nsmul_eq_mul]

theorem CutoffFit.coefficient_from_adjacent {d L : ℕ} {sg : Bool} (D : MeasuredChart)
    (r : Fin d) (ep : D.P.e < D.p) (tan : ∀ j≤D.P.e, D.b j=0)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (U : ℂ → ℝ)
    (F : CutoffFit v w U D r.val L sg) (N : CutoffFit v w U D (r.val+1) L sg)
    (M : PhysicalRankPair r D.P.e (D.P.e*(2*d-1)) v w hv hw D.baseHeight
      (fun i x=>F.waves i x-N.waves i x)) :
    let m := D.P.e*(2*d-1)+M.order-D.P.e*d+(D.p-D.P.e)*r.val
    F.weight ≤ m ∧ F.polynomial.coeff r.val =
      if F.weight=m then M.companionCoeff/(r.val.factorial:ℝ) else 0 := by
  intro m
  let δ := D.p-D.P.e
  have hd : 0 < δ := Nat.sub_pos_of_lt ep
  have ed : D.P.e+δ=D.p := Nat.add_sub_of_le ep.le
  have cen := D.centerHeight_baseHeight tan
  have regular (φ V : Fin d → ℝ → ℝ) (ha : ∀ i, AnalyticAt ℝ (V i) 0)
      (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹)) :
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0<z.1 → AnalyticAt ℝ (kernel v φ) (D.chart z) ∧
        AnalyticAt ℝ (characteristicY v w (kernel v φ)) (D.chart z) := by
    have h := old_chart_regular D.P.positive ep v w D.baseHeight_analytic 0 φ V ha shape
      (U:=fun _ => (0:ℝ)) analyticAt_const
    rw [cen] at h
    exact h.mono fun _ hh ht => ⟨(hh ht).2.1,(hh ht).2.2.2⟩
  have fReg := regular F.waves F.amplitudes F.analytic F.shape
  have nReg := regular N.waves N.amplitudes N.analytic N.shape
  let φ := fun i x=>F.waves i x-N.waves i x
  have shape (i) (x : ℝ) : φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*
      (F.amplitudes i (x^(D.P.e:ℝ)⁻¹)-N.amplitudes i (x^(D.P.e:ℝ)⁻¹)) := by
    simp only [φ,F.shape,N.shape,mul_sub]
  have mReg := regular φ (fun i x => F.amplitudes i x-N.amplitudes i x)
    (fun i => (F.analytic i).sub (N.analytic i)) shape
  let path := fun _ : ℝ => (0:ℝ)
  obtain ⟨A,ha,h₀,read⟩ := carried_descendant_trace (path:=path) analyticAt_const rfl
    (F.measured 0).1 (F.measured 0).2.2 (fReg.mono fun _ h ht => (h ht).2) r.val
  obtain ⟨_,G,rows⟩ := M.charts δ hd
  have mode := (rows 0).2.2.2
  have cG : Carries D.B D.P.e D.p m 0 (characteristicY v w (kernel v φ)) G := by
    simpa only [cen,ed] using mode.2.2
  obtain ⟨Z,hZ,z₀,pairRead⟩ := carried_descendant_trace (path:=path) analyticAt_const rfl
    mode.1 cG (mReg.mono fun _ h ht => (h ht).2) r.val
  have c₀ : Z 0=M.companionCoeff := by
    have eq : (fun x => G (0,x))=(fun x => x^r.val*(M.companionCoeff/(r.val.factorial:ℝ))) :=
      funext fun a => (rows a).2.2.2.2.1
    rw [z₀,eq,normalized_monomial_derivative _ _ le_rfl,if_pos rfl]
  have a₀ : A 0=(r.val.factorial:ℝ)*F.polynomial.coeff r.val := by
    rw [h₀,show (fun x=>F.profile (0,x))=F.polynomial.eval from funext fun a=>(F.measured a).2.1,
      iterated_eval_zero]
  have line : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have eq : ∀ᶠ t : ℝ in 𝓝[>] 0, t^F.weight*A t=t^m*Z t := by
    filter_upwards [read,pairRead,N.companionJets r.val (Nat.lt_succ_self _),line.eventually fReg,
      line.eventually nReg,self_mem_nhdsWithin] with t ha hz hn hf hN tp
    rw [← ha,← hz]
    change _ = _*verticalDerivs r.val (characteristicY v w (kernel v φ)) (D.chart (t,0))
    rw [show verticalDerivs r.val (characteristicY v w (kernel v φ)) (D.chart (t,0)) = _ from
      sub_companion_jet v w F.waves N.waves (hf tp).1 (hN tp).1 r.val,hn,sub_zero]
    rfl
  obtain ⟨le,coef⟩ := cutoff_powers ha.continuousAt hZ.continuousAt (c₀.trans_ne M.companion_ne) eq
  rw [a₀,c₀] at coef
  refine ⟨le,?_⟩
  have ne : (r.val.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r.val
  split_ifs at coef ⊢ with tie
  · exact (eq_div_iff ne).mpr ((mul_comm _ _).trans coef)
  · exact (mul_eq_zero.mp coef).resolve_left ne

/-- In a pure step the actual rank difference is at least as late as the
input. At equality its signed companion coefficient is precisely the
angular constant absorbed by (M4). -/
theorem CutoffFit.absorption_coefficient {d L : ℕ} {sg : Bool} (D : MeasuredChart)
    (r : Fin d) (ep : D.P.e < D.p) (tan : ∀ j≤D.P.e, D.b j=0)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (U : ℂ → ℝ)
    (F : CutoffFit v w U D r.val L sg) (N : CutoffFit v w U D (r.val+1) L sg)
    (M : PhysicalRankPair r D.P.e (D.P.e*(2*d-1)) v w hv hw D.baseHeight
      (fun i x=>F.waves i x-N.waves i x))
    (h n : ℕ) (weight : F.weight=D.P.e*(d-1)+r.val*(D.p-D.P.e)+n)
    (pure : h+(r.val+1)*(D.p-D.P.e)≤n)
    (drift : movingCutoffDrift r.val (D.p-D.P.e) h n F.polynomial=0) :
    h+(r.val+1)*(D.p-D.P.e)≤M.order ∧ ∀ a : ℝ,
      (if M.order=h+(r.val+1)*(D.p-D.P.e) then M.companionCoeff else 0) =
      (if n≤h+(r.val+1)*(D.p-D.P.e) then iteratedDeriv r.val F.polynomial.eval a else 0) := by
  obtain ⟨le,coef⟩ := CutoffFit.coefficient_from_adjacent D r ep tan v w hv hw U F N M
  let δ := D.p-D.P.e
  let m₀ := h+(r.val+1)*δ
  have split : 2*d-1=(d-1)+d := by have := r.isLt; omega
  have val : D.P.e*(2*d-1)+M.order-D.P.e*d+δ*r.val =
      D.P.e*(d-1)+r.val*δ+M.order := by
    have dist : D.P.e*(2*d-1)=D.P.e*(d-1)+D.P.e*d := by rw [split,Nat.mul_add]
    have symm := Nat.mul_comm δ r.val
    omega
  change F.weight ≤ D.P.e*(2*d-1)+M.order-D.P.e*d+δ*r.val at le
  change F.polynomial.coeff r.val = if F.weight=D.P.e*(2*d-1)+M.order-D.P.e*d+δ*r.val
    then M.companionCoeff/(r.val.factorial:ℝ) else 0 at coef
  rw [weight,val] at le coef
  have order : n≤M.order := by dsimp only [δ] at le; omega
  have eq : D.P.e*(d-1)+r.val*(D.p-D.P.e)+n=D.P.e*(d-1)+r.val*δ+M.order ↔ n=M.order := by
    dsimp only [δ]; omega
  rw [if_congr eq rfl rfl] at coef
  refine ⟨pure.trans order,?_⟩
  intro a
  change (if M.order=m₀ then M.companionCoeff else 0)=(if n≤m₀ then _ else 0)
  by_cases hn : n≤m₀
  · have tied : n=m₀ := le_antisymm hn pure
    have zero : ((derivative^[r.val]) F.polynomial).derivative=0 := by
      have gone : (derivative^[r.val+1]) F.polynomial=0 := by
        have tested : n≤h+(r.val+1)*(D.p-D.P.e) := hn
        simpa only [movingCutoffDrift,if_pos tested] using drift
      simpa only [Function.iterate_succ_apply'] using gone
    have const := eq_C_of_derivative_eq_zero zero
    have same : iteratedDeriv r.val F.polynomial.eval a = iteratedDeriv r.val F.polynomial.eval 0 := by
      rw [Crossings.iterated_polynomial_eval]
      change ((derivative^[r.val]) F.polynomial).eval a = ((derivative^[r.val]) F.polynomial).eval 0
      rw [const]
      simp
    rw [if_pos hn,same,iterated_eval_zero,coef,←tied]
    by_cases hm : n=M.order
    · rw [if_pos hm,if_pos hm.symm]
      have fac : (r.val.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r.val
      field_simp
    · rw [if_neg hm,if_neg (Ne.symm hm),mul_zero]
  · rw [if_neg hn,if_neg (show M.order≠m₀ by omega)]

end MixedLoewner.PuiseuxSheets.MeasuredChart
