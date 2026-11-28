import MixedLoewner.TerminalReadings
import MixedLoewner.RankCutoff

/-! # Signed rank from a terminal input site at each strict descendant -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem terminal_exponents {d L r j : ℕ} (shape : L+r+1=d) (hj : j ≤ L) (e δ h : ℕ) :
    e*(2*d-1)-e*j + (h+(r+1)*δ) + (L-j)*((e+δ)-e) =
    (e*(d-1)+h)+(d-j)*(e+δ) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hj
  subst L
  subst d
  have s₁ : 2*(j+u+r+1)-1 = j+(j+2*u+2*r+1) := by omega
  have s₂ : j+u+r+1-1 = j+u+r := by omega
  have s₃ : j+u+r+1-j = u+r+1 := by omega
  rw [s₁,s₂,s₃,Nat.mul_add,Nat.add_sub_cancel_left]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- For the rank-r projection of a fitted kernel whose low physical input
rows agree with the original input on the descendant center, the order and
the sign are determined by the parent angular chart. Here h is the excess of
the parent projection weight over e(d−1), and δ is the excess of its angular
scale over e. The asserted equality holds also when the displayed angular
derivative vanishes, giving the higher-rank upper estimate in that case. -/
theorem terminal_rank_response {d L r e h δ : ℕ} (shape : L+r+1=d)
    (he : 0 < e) (hδ : 0 < δ) (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path : ℝ → ℝ} {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} (hp : AnalyticAt ℝ path 0) (p0 : path 0 = a)
    (hG : AnalyticAt ℝ G (0,a)) (car : Carries b e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (regular : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ F (polyChart b e (e+δ) z))
    (H K : Fin d → ℝ → ℝ) (hH : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0=1)
    (hK : ∀ i, AnalyticAt ℝ (K i) 0)
    (matchInput : ∀ l ≤ L, ∀ᶠ t in 𝓝[>] (0:ℝ), t^(e*(2*d-1)-e*l)*
      inputTrace v l e ((2*d-1:ℕ):ℝ) H K t = verticalDerivs l F (polyChart b e (e+δ) (t,path t)))
    (zero : ∀ l<r, nextOutput v w l e ((2*d-1:ℕ):ℝ) H K =ᶠ[𝓝 0] fun _ => 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      (nextOutput v w r e ((2*d-1:ℕ):ℝ) H K =ᶠ[𝓝 0] fun t => t^(h+(r+1)*δ)*R t) ∧
      ∃ C : ℝ, 0<C ∧ R 0 = C*iteratedDeriv L (fun x => G (0,x)) a := by
  let input := fun j : ℕ => if hj : j ≤ d then
    (terminal_input_readings hp p0 hG car regular j hj).choose else fun _ => (0:ℝ)
  have read (j : ℕ) (hj : j ≤ d) :
      AnalyticAt ℝ (input j) 0 ∧ input j 0 = iteratedDeriv j (fun x => G (0,x)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart b e (e+δ) (t,path t)) =
        t^((e*(d-1)+h)+(d-j)*(e+δ))*input j t := by
    simpa only [input,dif_pos hj] using (terminal_input_readings hp p0 hG car regular j hj).choose_spec
  obtain ⟨R,hR,rec,C,pos,coeff⟩ := fitted_recentered_input shape he (by omega : e < e+δ)
    v w hv hw (h+(r+1)*δ) ((2*d-1:ℕ):ℝ) le_rfl H K hH h₀ hK input
    (fun j hj => (read j (by omega)).1) (by
      intro j
      by_cases hj : j.val ≤ L
      · have lt : j.val < d-r := by omega
        simp only [if_pos hj,row_input _ _ _ _ _ _ lt]
        filter_upwards [matchInput _ hj,(read _ (by omega : j.val ≤ d)).2.2,self_mem_nhdsWithin] with t hm hr ht
        apply mul_left_cancel₀ (pow_ne_zero (e*(2*d-1)-e*j.val) (ne_of_gt ht))
        rw [hm,hr,← mul_assoc,← mul_assoc,← pow_add,← pow_add,terminal_exponents shape hj]
      · have le : d-r ≤ j.val := by omega
        have hr := j.isLt
        have lt : j.val-(d-r) < r := by omega
        simp only [if_neg hj,row_output _ _ _ _ _ _ le]
        simpa only [mul_zero] using (zero _ lt).filter_mono nhdsWithin_le_nhds)
  exact ⟨R,hR,rec,C,pos,coeff.trans (by rw [(read L (by omega)).2.1])⟩

end
end MixedLoewner.RamifiedTrace
