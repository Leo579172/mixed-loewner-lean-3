import MixedLoewner.TerminalRankField
import MixedLoewner.DescendantRaw

/-! # Signed companion polynomial of the true raw fit on any descendant of a terminating site -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- For a terminating parent derivative, construct the actual descendant raw
kernel, its d zero residual traces, and the companion face of the full kernel.
A surviving rank L gives a nonzero polynomial of degree at most L and fixes
the leading sign at degree L. The same kernel works on all finer scales. -/
theorem terminal_raw_companion_face {d e δ h : ℕ} (L : Fin d) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) {a : ℝ} {b path : ℝ → ℝ}
    (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    {F : ℂ → ℝ} (hF : AnalyticAt ℝ F 0) {G : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (nonzero : iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a ≠ 0) :
    let B := shiftedHeight b path δ
    let k := e*(2*d-1)
    ∃ (ψ W : Fin d → ℝ → ℝ) (c : ℝ), 0<c ∧
      (∀ i, AnalyticAt ℝ (W i) 0 ∧ ∀ x, ψ i x=(x^(e:ℝ)⁻¹)^k*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v ψ) z=0) ∧
      (∀ j<d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (F-kernel v ψ) (centerPoint e B t)=0) ∧
      ∀ η, 0<η → ∃ (n : ℕ) (Q : ℝ[X]) (A : ℝ × ℝ → ℝ), Q≠0 ∧ Q.natDegree≤L.val ∧
        (Q.natDegree=L.val → Q.leadingCoeff=c*iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
          Carries (centerHeight B e) e (e+η) n u (characteristicY v w (kernel v ψ)) A := by
  let B := shiftedHeight b path δ
  let k := e*(2*d-1)
  have hB := shiftedHeight_analytic hb hp δ
  let chart := polyChart (centerHeight b e) e (e+δ)
  have hc : AnalyticAt ℝ chart (0,a) := polyChart_center_analytic hb e _ a
  have h₀ : chart (0,a)=0 := by simp [chart,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : e+δ≠0)]
  have regular : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 → AnalyticAt ℝ F (chart p) :=
    ((h₀ ▸ hc.continuousAt.tendsto).eventually hF.eventually_analyticAt).mono fun _ h _ => h
  have hl := L.isLt
  obtain ⟨B',ψ,W,U,_,eqB,shape,pull,hU,_,fit,read⟩ := terminal_raw_fit_with_waves
    (by omega : 0<d) he hδ v w hv hw hb hp p0 hG input regular
  have eq : B'=B := eqB
  subst B'
  have term (r : Fin d) := rank_of_terminal_rows r he hδ v w hv hw hB hp p0 hG input regular U ψ hU pull
    (fun l hl => read l (by omega))
  obtain ⟨c,sc,mode⟩ := term L
  have hpos : 0 < c/(L.val.factorial:ℝ) := div_pos sc (by exact_mod_cast Nat.factorial_pos L.val)
  refine ⟨ψ,W,c/(L.val.factorial:ℝ),hpos,shape,fit.mono (fun _ hs => hs.1),?_,?_⟩
  · intro j hj
    have reg := old_chart_regular he (Nat.lt_succ_self e) v w hB 0 ψ W
      (fun i => (shape i).1) (fun i => (shape i).2) hF
    let line := fun t : ℝ => (t,(0:ℝ))
    have ht : Tendsto line (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    have center (t : ℝ) : polyChart (centerHeight B e) e (e+1) (line t)=centerPoint e B t := by
      apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,line,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
    filter_upwards [nhdsWithin_le_nhds (ht.eventually reg),fit,self_mem_nhdsWithin] with t reg' exact' hpos
    have hf := (reg' hpos).1
    have hk := (reg' hpos).2.1
    rw [center] at hf hk
    change directions (List.replicate j I) (F-kernel v ψ) (centerPoint e B t)=0
    rw [directions_sub_analytic hf hk]
    exact sub_eq_zero.mpr (exact'.2 ⟨j,hj⟩).symm
  · intro η hη
    let m := fun (r : Fin d) => h+(r.val+1)*δ
    have higher (r : Fin d) (hr : L.val<r.val) : ∃ m' c', k+m L-e*d+η*L.val < k+m'-e*d+η*r.val ∧
          CarriesRank v w ψ r e k m' B c' := by
      obtain ⟨z,_,zr⟩ := term r
      refine ⟨m r,_,?_,zr⟩
      have hm : (L.val+1)*δ ≤ (r.val+1)*δ := Nat.mul_le_mul_right δ (Nat.succ_le_succ hr.le)
      have hs := Nat.mul_lt_mul_of_pos_left hr hη
      dsimp only [m]
      omega
    obtain ⟨n,Q,A,pn,pd,sgn,ha⟩ := actual_rank_face L he (le_rfl : e*(2*d-1)≤k) hη
      v w hv hw hB U ψ hU pull (mul_ne_zero sc.ne' nonzero) mode higher
    refine ⟨n,Q,A,pn,pd,fun dg => (sgn dg).trans (by ring),ha⟩

end
end MixedLoewner.RamifiedTrace
