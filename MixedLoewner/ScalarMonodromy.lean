import MixedLoewner.TerminalAngularOrder
import MixedLoewner.PeriodicZeroRotation

/-! # Vanishing multiplicities under common scalar monodromy

Multiplication by a nonzero real scalar preserves the actual local analytic
order. Thus a signed periodic function has periodic zero multiplicities and
periodic truncated zero credits.
-/
noncomputable section
open Set Filter Real
open scoped Topology BigOperators
namespace MixedLoewner.Crossings

/-- Transport the actual local analytic factorization by one signed period. -/
def ScalarJet.monodromy {f : ℝ→ℝ} {t σ T : ℝ} (J : ScalarJet f t)
    (hσ : σ≠0) (hp : ∀x,f (x+T)=σ*f x) : ScalarJet f (t+T) where
  order := J.order
  unit := fun y=>σ*J.unit (y-T)
  regular := analyticAt_const.mul (J.regular.comp_of_eq
    (analyticAt_id.sub analyticAt_const) (by simp))
  nonzero := by simpa using mul_ne_zero hσ J.nonzero
  expansion := by
    have c : Tendsto (fun y : ℝ=>y-T) (𝓝 (t+T)) (𝓝 t) := by
      simpa using (continuous_id.sub (continuous_const (y:=T))).continuousAt (x:=t+T) |>.tendsto
    filter_upwards [c.eventually J.expansion] with y hy
    have e := hp (y-T)
    rw [sub_add_cancel,hy] at e
    rw [e,show y-T-t=y-(t+T) by ring]
    ring

theorem scalar_order_monodromy {f : ℝ→ℝ} {σ T : ℝ}
    (hJ : ∀t,Nonempty (ScalarJet f t)) (hσ : σ≠0)
    (hp : ∀t,f (t+T)=σ*f t) (t : ℝ) :
    (scalarData f (t+T)).1=(scalarData f t).1 := by
  obtain ⟨J⟩ := hJ t
  rw [(J.monodromy hσ hp).data,J.data]
  rfl

end MixedLoewner.Crossings

namespace MixedLoewner.Analytic
open SlopeOperator Crossings

theorem scalar_credit_periodic {f : ℝ→ℝ} {σ T : ℝ}
    (hJ : ∀t,Nonempty (ScalarJet f t)) (hσ : σ≠0)
    (hp : ∀t,f (t+T)=σ*f t) (N : ℕ) :
    Function.Periodic (fun t=>tangentCredit N (scalarData f t).1) T := by
  intro t
  dsimp only
  rw [scalar_order_monodromy hJ hσ hp]

theorem tangentCredit_nonneg_of_order_cap (N m : ℕ) (hm : m≤2*N) :
    0≤tangentCredit N m := by
  unfold tangentCredit
  omega

/-- The cap in Theorem 14.4 gives a positive contribution at every output
zero, and hence nonnegative total output weight for a zero-free input. -/
theorem scalar_credit_pos_of_order_cap {f : ℝ→ℝ} {t : ℝ} (N : ℕ)
    (hJ : Nonempty (ScalarJet f t)) (hz : f t=0)
    (hcap : (scalarData f t).1≤2*N-1) :
    1≤tangentCredit N (scalarData f t).1 := by
  obtain ⟨J⟩ := hJ
  have hn : 0<J.order := by
    by_contra! he
    exact (J.order_zero.mp (Nat.eq_zero_of_le_zero he)) hz
  rw [J.data] at hcap ⊢
  dsimp only at hcap ⊢
  unfold tangentCredit
  omega

end MixedLoewner.Analytic
