import MixedLoewner.LowRankPositive

/-! # The tied rank coefficient at the actual normalization -/
noncomputable section
namespace MixedLoewner.RamifiedTrace

def correctedRankCoefficient_lowRank {d : ℕ} (R : ℕ) (r : Fin d) (hrR : r.val≤R)
    (e δ h n : ℕ) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (g q : ℝ) : ℝ :=
  let m := h+(r.val+1)*δ
  let E : ℝ := ((d+R:ℕ):ℝ)+(m:ℝ)/e
  let C := inputMultiplier_lowRank (L:=d-1-r.val) (r:=r.val) (by have := r.isLt; omega) v w hv hw E
    ((Nat.cast_le.mpr (Nat.add_le_add_left hrR d)).trans (by apply le_add_of_nonneg_right; positivity))
  (if m≤n then C*g else 0)+(if n≤m then q else 0)

end MixedLoewner.RamifiedTrace
