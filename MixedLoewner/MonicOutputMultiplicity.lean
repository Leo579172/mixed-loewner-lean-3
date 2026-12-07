import MixedLoewner.TerminalAngularOrder

/-! # Exact multiplicity drop above a monic differential order

When an input vanishes to order at least k, a monic analytic operator of
order k drops its order by exactly k. Prolonged coefficient rows identify
all lower output derivatives and the first nonzero derivative directly.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace MixedLoewner.Crossings
open TaylorToeplitz

theorem ScalarJet.iteratedDeriv_below {f : ℝ→ℝ} {t : ℝ} (J : ScalarJet f t)
    (j : ℕ) (hj : j<J.order) : iteratedDeriv j f t=0 := by
  have e := J.hasOrder_jet.1.1 j hj
  change iteratedDeriv j f t/(j.factorial:ℝ)=0 at e
  exact (div_eq_zero_iff.mp e).resolve_right (by exact_mod_cast Nat.factorial_ne_zero j)

theorem ScalarJet.iteratedDeriv_top {f : ℝ→ℝ} {t : ℝ} (J : ScalarJet f t) :
    iteratedDeriv J.order f t=J.unit t*(J.order.factorial:ℝ) := by
  have e := J.hasOrder_jet.2
  change iteratedDeriv J.order f t/(J.order.factorial:ℝ)=J.unit t at e
  exact (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero J.order)).mp e

theorem ScalarJet.iteratedDeriv_top_ne_zero {f : ℝ→ℝ} {t : ℝ} (J : ScalarJet f t) :
    iteratedDeriv J.order f t≠0 := by
  rw [J.iteratedDeriv_top]
  exact mul_ne_zero J.nonzero (by exact_mod_cast Nat.factorial_ne_zero J.order)

end MixedLoewner.Crossings

namespace MixedLoewner.AngularSubresultant
open Crossings
open private evaluateN from MixedLoewner.AngularMinorGauge

/-- Below the first input jet, every prolonged operator reads only its monic
highest derivative. -/
theorem monic_output_initial_jets {k m : ℕ} {A : Row} {g : ℝ→ℝ} {t : ℝ}
    (hA0 : A 0 t=1) (hA : RegularAt A t) (bA : Bounded A k)
    (hg : AnalyticAt ℝ g t) (hz : ∀j<m,iteratedDeriv j g t=0)
    (j : ℕ) (hj : k+j≤m) :
    iteratedDeriv j (applyRow k A g) t=iteratedDeriv (k+j) g t := by
  rw [(evaluateN j k hA bA hg).self_of_nhds]
  exact applyRow_of_zero_lower_jets (k+j) (prolongN j A) g t
    (by rw [prolongN_leading]; exact hA0) (fun i hi=>hz i (hi.trans_le hj))

/-- The exact finite output germ, including its first nonzero derivative. -/
theorem monic_output_scalarJet {k : ℕ} {A : Row} {g : ℝ→ℝ} {t : ℝ}
    (hA0 : A 0 t=1) (hA : RegularAt A t) (bA : Bounded A k)
    (hg : AnalyticAt ℝ g t) (J : ScalarJet g t) (hk : k≤J.order) :
    ∃ K : ScalarJet (applyRow k A g) t,
      K.order=J.order-k ∧
      iteratedDeriv (J.order-k) (applyRow k A g) t=J.unit t*(J.order.factorial:ℝ) := by
  let out := applyRow k A g
  let r := J.order-k
  have he (j : ℕ) (hj : j≤r) : iteratedDeriv j out t=iteratedDeriv (k+j) g t :=
    monic_output_initial_jets hA0 hA bA hg J.iteratedDeriv_below j (by dsimp [r] at hj; omega)
  have low (j : ℕ) (hj : j<r) : iteratedDeriv j out t=0 := by
    rw [he j hj.le]
    exact J.iteratedDeriv_below _ (by dsimp [r] at hj; omega)
  have top : iteratedDeriv r out t=J.unit t*(J.order.factorial:ℝ) := by
    rw [he r le_rfl,show k+r=J.order by dsimp [r]; omega,J.iteratedDeriv_top]
  have ntop : iteratedDeriv r out t≠0 := by
    rw [top]
    exact mul_ne_zero J.nonzero (by exact_mod_cast Nat.factorial_ne_zero J.order)
  have ha : AnalyticAt ℝ out t := applyRow_regular k hA hg
  have hn : ha.order≠⊤ := by
    intro htop
    have eq : out =ᶠ[𝓝 t] (0 : ℝ→ℝ) := ha.order_eq_top_iff.mp htop
    have ez := eq.iteratedDeriv_eq r
    apply ntop
    simpa only [iteratedDeriv_zero_function,Pi.zero_apply] using ez
  obtain ⟨K⟩ := exists_scalar_jet ha hn
  have ord : K.order=r := by
    apply Nat.le_antisymm
    · apply le_of_not_gt
      intro hh
      exact ntop (K.iteratedDeriv_below r hh)
    · apply le_of_not_gt
      intro hh
      exact K.iteratedDeriv_top_ne_zero (low K.order hh)
  exact ⟨K,ord,top⟩

/-- The intrinsic output order is exactly the input order minus k. -/
theorem monic_output_order {k : ℕ} {A : Row} {g : ℝ→ℝ} {t : ℝ}
    (hA0 : A 0 t=1) (hA : RegularAt A t) (bA : Bounded A k)
    (hg : AnalyticAt ℝ g t) (J : ScalarJet g t) (hk : k≤J.order) :
    (scalarData (applyRow k A g) t).1=J.order-k := by
  obtain ⟨K,hK,_⟩ := monic_output_scalarJet hA0 hA bA hg J hk
  rw [K.data,hK]

/-- The output cap bounds the input multiplicity in the high local model. -/
theorem monic_input_order_cap {k N : ℕ} {A : Row} {g : ℝ→ℝ} {t : ℝ}
    (hA0 : A 0 t=1) (hA : RegularAt A t) (bA : Bounded A k)
    (hg : AnalyticAt ℝ g t) (J : ScalarJet g t) (hk : k≤J.order)
    (hN : 0<N) (cap : (scalarData (applyRow k A g) t).1≤2*N-1) :
    J.order≤k+2*N-1 := by
  rw [monic_output_order hA0 hA bA hg J hk] at cap
  omega

end MixedLoewner.AngularSubresultant
