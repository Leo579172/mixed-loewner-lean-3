import MixedLoewner.TruncatedPositivePrefix
import MixedLoewner.AngularChainEvaluation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Initial jets and the terminal monic operator

The analytic uniqueness part of Proposition 13.2 is proved directly from
prolonged coefficient rows.  No existence theorem for a general ODE is
required: a solution space of dimension at least the order already supplies
all initial jets.  The final lemmas are the coefficient-separation argument
used to prove that the terminal remainder vanishes.
-/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace MixedLoewner.AngularSubresultant

open private regularN boundN evaluateN from MixedLoewner.AngularMinorGauge

@[simp] theorem iteratedDeriv_zero_function (k : ℕ) : iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ, ih]; funext x; exact deriv_const x (0 : ℝ)

/-- Prolongation leaves the leading coefficient unchanged. -/
theorem prolongN_leading (k : ℕ) (p : Row) : prolongN k p 0 = p 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prolongN_succ]; exact ih

/-- At a zero initial jet, a monic row reads exactly the first missing derivative. -/
theorem applyRow_of_zero_lower_jets (d : ℕ) (p : Row) (f : ℝ → ℝ) (t : ℝ)
    (hp : p 0 t = 1) (hf : ∀ j < d, iteratedDeriv j f t = 0) :
    applyRow d p f t = iteratedDeriv d f t := by
  rw [applyRow, Finset.sum_range_succ']
  have hz : (∑ j ∈ range d, p (j+1) t * iteratedDeriv (d-(j+1)) f t) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hf _ (by have := mem_range.mp hj; omega), mul_zero]
  simp only [hz, Nat.sub_zero, hp, one_mul, zero_add]

/-- The monic equation recursively forces every higher jet to vanish. -/
theorem monic_solution_all_jets {d : ℕ} {p : Row} {f : ℝ → ℝ} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d)
    (hf : AnalyticAt ℝ f t) (he : applyRow d p f =ᶠ[𝓝 t] 0)
    (hinit : ∀ j < d, iteratedDeriv j f t = 0) :
    ∀ j, iteratedDeriv j f t = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < d
    · exact hinit j hj
    · have hdj : d + (j-d) = j := by omega
      have hz := he.iteratedDeriv_eq (j-d)
      have hev := (evaluateN (j-d) d hp hb hf).self_of_nhds
      rw [hdj] at hev
      have hrow : applyRow j (prolongN (j-d) p) f t = 0 := by
        rw [←hev, hz]
        simp
      rw [applyRow_of_zero_lower_jets j _ _ _ (by rw [prolongN_leading]; exact hp0)
        (fun i hi => ih i hi)] at hrow
      exact hrow

/-- A monic equation lifts r zero output derivatives to r further zero
input derivatives after the initial jet has been fixed. -/
theorem monic_lift_zero_jets {d r : ℕ} {p : Row} {f : ℝ → ℝ} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d)
    (hf : AnalyticAt ℝ f t)
    (hinit : ∀ j < d, iteratedDeriv j f t = 0)
    (hout : ∀ j < r, iteratedDeriv j (applyRow d p f) t = 0) :
    ∀ j < d+r, iteratedDeriv j f t = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hjd : j < d
    · exact hinit j hjd
    · have hdeg : d+(j-d)=j := by omega
      have hev := (evaluateN (j-d) d hp hb hf).self_of_nhds
      rw [hdeg] at hev
      have hz : applyRow j (prolongN (j-d) p) f t = 0 :=
        hev.symm.trans (hout (j-d) (by omega))
      rwa [applyRow_of_zero_lower_jets j _ _ _ (by rw [prolongN_leading]; exact hp0)
        (fun i hi => ih i hi (by omega))] at hz

/-- Vanishing ordinary derivatives determine the zero analytic germ. -/
theorem analytic_zero_of_all_jets {f : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (hz : ∀ j, iteratedDeriv j f t = 0) :
    f =ᶠ[𝓝 t] 0 := by
  have hs := hf.hasFPowerSeriesAt
  simp only [hz, zero_div] at hs
  have he : FormalMultilinearSeries.ofScalars ℝ (fun _ : ℕ => (0 : ℝ)) = 0 := by
    ext n v; simp [FormalMultilinearSeries.ofScalars]
  rw [he] at hs
  exact hs.eventually_eq_zero

/-- Global analytic uniqueness for a monic equation on the real line. -/
theorem monic_solution_unique {d : ℕ} {p : Row} {f : ℝ → ℝ} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d)
    (hf : ∀ x, AnalyticAt ℝ f x) (he : applyRow d p f = 0)
    (hinit : ∀ j < d, iteratedDeriv j f t = 0) : f = 0 := by
  have germ := analytic_zero_of_all_jets (hf t)
    (monic_solution_all_jets hp0 hp hb (hf t) (Filter.EventuallyEq.of_eq he) hinit)
  have ha : AnalyticOnNhd ℝ f univ := fun x _ => hf x
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t) germ
  exact funext fun x => hz (mem_univ x)

/-- Row evaluation is additive in analytic inputs. -/
theorem applyRow_input_add (d : ℕ) (p : Row) {f g : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t) :
    applyRow d p (f+g) = applyRow d p f + applyRow d p g := by
  funext t
  simp only [applyRow, Pi.add_apply]
  simp_rw [iteratedDeriv_add ((hf t).contDiffAt) ((hg t).contDiffAt), mul_add]
  exact Finset.sum_add_distrib

theorem applyRow_input_sub (d : ℕ) (p : Row) {f g : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t) :
    applyRow d p (f-g) = applyRow d p f - applyRow d p g := by
  funext t
  simp only [applyRow, Pi.sub_apply]
  simp_rw [iteratedDeriv_sub ((hf t).contDiffAt) ((hg t).contDiffAt), mul_sub]
  exact Finset.sum_sub_distrib

theorem applyRow_input_smul (d : ℕ) (p : Row) {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (c : ℝ) :
    applyRow d p (c • f) = c • applyRow d p f := by
  funext t
  simp only [applyRow]
  simp_rw [iteratedDeriv_const_smul ((hf t).contDiffAt) c]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [applyRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The global real analytic kernel of an actual coefficient row. -/
def analyticKernel (d : ℕ) (p : Row) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | (∀ t, AnalyticAt ℝ f t) ∧ applyRow d p f = 0}
  zero_mem' := ⟨fun _ => analyticAt_const, by funext t; simp [applyRow]⟩
  add_mem' := by
    rintro f g ⟨hf, ef⟩ ⟨hg, eg⟩
    exact ⟨fun t => (hf t).add (hg t), by rw [applyRow_input_add d p hf hg, ef, eg, add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, ef⟩
    exact ⟨fun t => (hf t).const_smul, by rw [applyRow_input_smul d p hf c, ef, smul_zero]⟩

/-- The jet contains precisely the derivatives of orders zero through d-1. -/
def kernelJet (d : ℕ) (p : Row) (t : ℝ) : analyticKernel d p →ₗ[ℝ] (Fin d → ℝ) where
  toFun f j := iteratedDeriv j f.val t
  map_add' := by
    intro f g
    funext j
    exact iteratedDeriv_add ((f.property.1 t).contDiffAt) ((g.property.1 t).contDiffAt)
  map_smul' := by
    intro c f
    funext j
    exact iteratedDeriv_const_smul ((f.property.1 t).contDiffAt) c

/-- Uniqueness gives injectivity of the initial-jet map. -/
theorem kernelJet_injective {d : ℕ} {p : Row} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d) :
    Function.Injective (kernelJet d p t) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  exact monic_solution_unique hp0 hp hb f.property.1 f.property.2
    (fun j hj => congrFun hf ⟨j,hj⟩)

/-- A monic order-d analytic equation has at most d independent solutions. -/
theorem analyticKernel_finrank_le {d : ℕ} {p : Row} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d) :
    Module.finrank ℝ (analyticKernel d p) ≤ d := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (kernelJet_injective hp0 hp hb)
  simpa using h

/-- A d-dimensional subspace of solutions supplies all d initial derivatives.
This is the finite-dimensional substitute for ODE existence used in §13.2. -/
theorem kernelJet_surjective_of_finrank {d : ℕ} {p : Row} {t : ℝ}
    (hp0 : p 0 t = 1) (hp : RegularAt p t) (hb : Bounded p d)
    (hd : d ≤ Module.finrank ℝ (analyticKernel d p)) :
    Function.Surjective (kernelJet d p t) := by
  have inj := kernelJet_injective hp0 hp hb
  letI : FiniteDimensional ℝ (analyticKernel d p) :=
    FiniteDimensional.of_injective (kernelJet d p t) inj
  have hr : Module.finrank ℝ (LinearMap.range (kernelJet d p t)) = d := by
    rw [LinearMap.finrank_range_of_inj inj]
    exact le_antisymm (analyticKernel_finrank_le hp0 hp hb) hd
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simpa using hr))

/-- Arbitrary initial jets separate all coefficients of an operator of smaller
order. This is the last step in the proof that the terminal remainder is zero. -/
theorem row_zero_of_kernel_annihilation {d : ℕ} {p q : Row} {t : ℝ}
    (hs : Function.Surjective (kernelJet (d+1) p t))
    (hq : Bounded q d)
    (hz : ∀ f : analyticKernel (d+1) p, applyRow d q f t = 0) :
    ∀ j, q j t = 0 := by
  intro j
  by_cases hj : j ≤ d
  · let i : Fin (d+1) := ⟨d-j, by omega⟩
    obtain ⟨f,hf⟩ := hs (Pi.single i 1)
    have eqj (k : ℕ) (hk : k ∈ range (d+1)) :
        iteratedDeriv (d-k) f.val t = if k=j then 1 else 0 := by
      have hk' := mem_range.mp hk
      have h := congrFun hf (⟨d-k, by omega⟩ : Fin (d+1))
      change iteratedDeriv (d-k) f.val t = _ at h
      rw [h, Pi.single_apply]
      congr 1
      apply propext
      constructor
      · intro hi
        have := congrArg Fin.val hi
        dsimp [i] at this
        omega
      · intro hk
        subst k
        rfl
    have h := hz f
    change (∑ k ∈ range (d+1), q k t * iteratedDeriv (d-k) f.val t) = 0 at h
    have heq : (∑ k ∈ range (d+1), q k t * iteratedDeriv (d-k) f.val t) =
        ∑ k ∈ range (d+1), if k=j then q k t else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [eqj k hk]
      split_ifs <;> simp
    rw [heq] at h
    simpa [Finset.sum_ite_eq', mem_range.mpr (by omega : j < d+1)] using h
  · rw [hq j (by omega)]
    rfl

end MixedLoewner.AngularSubresultant
