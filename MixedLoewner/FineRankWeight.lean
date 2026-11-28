import MixedLoewner.CutoffM5
import MixedLoewner.BelowDomain

/-! # Strict rank separation with saturated radial orders -/
namespace MixedLoewner.RamifiedTrace

/-- Lower bound on the child-chart order of the rank-r monomial. The
subtraction is natural-number subtraction: a target beneath the inversion
domain contributes order zero at the normalized base rather than a negative
series order. -/
def fineRankWeight (h ω δ η r : ℕ) : ℕ :=
  min (h+(r+1)*δ) (ω-r*δ) + η*r

/-- The lower bound from the two physical M5 columns is strictly increasing
at *every* strict child scale. This includes higher ranks whose parent
target is already below the actual inversion domain. -/
theorem fineRankWeight_strict (h ω δ η : ℕ) (hη : δ<η) : StrictMono (fineRankWeight h ω δ η) := by
  apply strictMono_nat_of_lt_succ
  intro r
  unfold fineRankWeight
  have hi : h+(r+1)*δ ≤ h+((r+1)+1)*δ := Nat.add_le_add_left
    (Nat.mul_le_mul_right δ (Nat.le_succ _)) h
  have ho : ω-r*δ ≤ (ω-(r+1)*δ)+δ := by rw [Nat.add_mul,one_mul]; omega
  have slope : η*(r+1) = η*r+η := by ring
  rw [slope]
  omega

/-- At a strict drift exit only the old angular derivative contributes.
The inequality is strict even if the underlying comparison at k was tied. -/
theorem old_rank_before_input (h ω δ k r : ℕ) (hδ : 0<δ) (hkr : k<r)
    (active : ω-k*δ ≤ h+(k+1)*δ) :
    ω-r*δ < h+(r+1)*δ := by
  have hprod := Nat.mul_le_mul_right δ hkr.le
  have hinc := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hkr) hδ
  change (k+1)*δ < (r+1)*δ at hinc
  omega

/-- Actual higher-rank weights exceeding their two-column lower bounds
cannot precede a surviving witness that attains its own bound. -/
theorem higher_actual_weight {h ω δ η L r d k mR mL : ℕ} (hη : δ<η) (hlr : L<r)
    (base : d ≤ k) (witness : mL=min (h+(L+1)*δ) (ω-L*δ))
    (later : min (h+(r+1)*δ) (ω-r*δ) ≤ mR) :
    k+mL-d+η*L < k+mR-d+η*r := by
  have strict := fineRankWeight_strict h ω δ η hη hlr
  unfold fineRankWeight at strict
  omega

end MixedLoewner.RamifiedTrace
