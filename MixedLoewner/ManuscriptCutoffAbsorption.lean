import MixedLoewner.ManuscriptCutoffModes
import MixedLoewner.TerminalWaveAllRanks

/-! # (M4) across two consecutive physical fits

The residual after absorbing rank r is exactly the difference of the fixed
potential and the next cutoff kernel. Its primitive at the new rank agrees
with the old primitive plus the actual measured rank coefficient at a tie.
All previously fitted higher-order input derivatives are retained. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

theorem residual_add_kernel_difference {d : ℕ} (v : Fin d→ℝ) (U : ℂ→ℝ)
    (φ ψ : Fin d→ℝ→ℝ) :
    (U-kernel v φ)+kernel v (fun i x=>φ i x-ψ i x)=U-kernel v ψ := by
  funext z
  simp only [Pi.add_apply,Pi.sub_apply,kernel,waves,mul_sub,Finset.sum_sub_distrib]
  abel

/-- The scale in (M4) is fixed by the fitted input, before testing
whether the current mode weight ties it. -/
def fittedRankMultiplier {d e k : ℕ} (r : Fin d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i) (h δ : ℕ) : ℝ :=
  let m := h+(r.val+1)*δ
  inputMultiplier (L:=d-1-r.val) (r:=r.val) (by have := r.isLt; omega) v w hv hw (((k+m:ℕ):ℝ)/e)
    (by
      apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
      rw [mul_comm]
      exact_mod_cast (hk.trans (Nat.le_add_right k m)))

theorem fittedRankMultiplier_pos {d e k : ℕ} (r : Fin d) (he : 0<e) (hk : e*(2*d-1)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i) (h δ : ℕ) :
    0<fittedRankMultiplier r he hk v w hv hw h δ := by
  unfold fittedRankMultiplier
  exact inputMultiplier_pos _ v w hv hw _ _

/-- This equality uses the actual K_r and K_{r+1}. The physical
companion coefficient exactly supplies the integration constant. -/
theorem PhysicalRankPair.absorb_cutoff {d e k : ℕ} {r : Fin d} (he : 0<e) (hk : e*(2*d-1)≤k)
    {v w : Fin d→ℝ} {hv : Function.Injective v} {hw : ∀ i,0<w i} {B : ℝ→ℝ}
    {φ ψ : Fin d→ℝ→ℝ} (M : PhysicalRankPair r e k v w hv hw B (fun i x=>φ i x-ψ i x))
    {h δ : ℕ} (hδ : 0<δ) (pure : h+(r.val+1)*δ≤M.order)
    (U : ℂ→ℝ) {G : ℝ×ℝ→ℝ}
    (old : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a (U-kernel v φ) G) :
    let L := d-1-r.val
    let α := fittedRankMultiplier r he hk v w hv hw h δ
    ∃ N : ℝ×ℝ→ℝ, ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧
      Carries (centerHeight B e) e (e+δ) (k+h+d*δ) a (U-kernel v ψ) N ∧
      N (0,a)=G (0,a)+(if M.order=h+(r.val+1)*δ then a^L*(M.inputCoeff/(L.factorial:ℝ)) else 0) ∧
      (∀ j, L<j → iteratedDeriv j (fun x=>N (0,x)) a=iteratedDeriv j (fun x=>G (0,x)) a) ∧
      α*iteratedDeriv L (fun x=>N (0,x)) a=α*iteratedDeriv L (fun x=>G (0,x)) a+
        (if M.order=h+(r.val+1)*δ then M.companionCoeff else 0) := by
  dsimp only
  let L := d-1-r.val
  let m₀ := h+(r.val+1)*δ
  let α := fittedRankMultiplier r he hk v w hv hw h δ
  have dim : L+r.val+1=d := by have := r.isLt; dsimp [L]; omega
  obtain ⟨A,_,rows⟩ := M.charts δ hδ
  obtain ⟨N,data⟩ := absorb_primitive_mode dim v (fun i x=>φ i x-ψ i x)
    (U-kernel v φ) G A M.inputCoeff pure old (fun a=>⟨(rows a).1,(rows a).2.1,(rows a).2.2.1⟩)
  refine ⟨N,fun a=>?_⟩
  obtain ⟨an,car,value,jets⟩ := data a
  rw [residual_add_kernel_difference] at car
  refine ⟨an,car,value,fun j hj=>?_,?_⟩
  · have different : j≠L := Nat.ne_of_gt hj
    have n : ¬(M.order=h+(r.val+1)*δ ∧ j=L) := fun t=>different t.2
    simpa only [if_neg n,add_zero] using jets j hj.le
  · have eq := jets L le_rfl
    by_cases tie : M.order=m₀
    · have response : M.companionCoeff=α*M.inputCoeff := by
        have valid : ((2*d-1:ℕ):ℝ)≤((k+M.order:ℕ):ℝ)/e := by
          apply (le_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mpr
          rw [mul_comm]; exact_mod_cast (hk.trans (Nat.le_add_right k M.order))
        have res := M.response valid
        simpa [α,fittedRankMultiplier,m₀,←tie] using res
      change α*iteratedDeriv L (fun x=>N (0,x)) a = α*iteratedDeriv L (fun x=>G (0,x)) a +
        (if M.order=m₀ then M.companionCoeff else 0)
      rw [if_pos tie,eq,if_pos ⟨tie,rfl⟩,mul_add,response]
    · change α*iteratedDeriv L (fun x=>N (0,x)) a = α*iteratedDeriv L (fun x=>G (0,x)) a +
        (if M.order=m₀ then M.companionCoeff else 0)
      rw [if_neg tie,eq,if_neg (fun h=>tie h.1),add_zero,add_zero]

end MixedLoewner.RamifiedTrace
