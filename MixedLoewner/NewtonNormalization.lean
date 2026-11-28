import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max

/-! Choose the first Newton slope of an arbitrary analytic monic
polynomial with zero lower coefficients at the special fiber. A common
denominator m! makes the entire operation integral. The transformed
coefficients are analytic even at zero, and some lower coefficient
survives there. An identically zero coefficient stays zero. -/
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.NewtonNormalization

theorem normalize (m : ℕ) (a : Fin m → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (hz : ∀ i, a i 0 = 0) (hn : ∃ i, ¬ (a i =ᶠ[𝓝 0] 0)) :
    ∃ E s : ℕ, 0 < E ∧ 0 < s ∧ ∃ b : Fin m → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∃ i, b i 0 ≠ 0) ∧
      (∀ i, a i =ᶠ[𝓝 0] 0 → b i = 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ i : Fin m, a i (t^E) = t^(s*(m-i.val))*b i t := by
  classical
  let E := m.factorial
  have hE : 0 < E := Nat.factorial_pos m
  let n (i : Fin m) := (ha i).order.toNat
  let active := Finset.univ.filter (fun i : Fin m => (ha i).order ≠ ⊤)
  have mem (i : Fin m) : i ∈ active ↔ (ha i).order ≠ ⊤ := by simp [active]
  have hA : active.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,(mem i).mpr (fun h => hi ?_)⟩
    exact (ha i).order_eq_top_iff.mp h
  have parts (i : Fin m) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (i ∈ active → g 0 ≠ 0) ∧ (i ∉ active → g = 0) ∧
      ∀ᶠ t in 𝓝 0, a i t = t^(n i)*g t := by
    by_cases h : i ∈ active
    · obtain ⟨g,hg,h0,hf⟩ := (ha i).order_ne_top_iff.mp ((mem i).mp h)
      exact ⟨g,hg,fun _ => h0,fun hn => (hn h).elim, by simpa [n,smul_eq_mul] using hf⟩
    · have ho : (ha i).order = ⊤ := Classical.byContradiction (fun hn => h ((mem i).mpr hn))
      exact ⟨0,analyticAt_const,fun hh => (h hh).elim,fun _ => rfl,
        by simpa using (ha i).order_eq_top_iff.mp ho⟩
  choose u hu hnon hoff hrep using parts
  let slope (i : Fin m) := n i * (E/(m-i.val))
  obtain ⟨i₀,hi₀,hmin⟩ := active.exists_min_image slope hA
  let s := slope i₀
  have weight (i : Fin m) : slope i * (m-i.val) = E*n i := by
    have hd : m-i.val ∣ E := Nat.dvd_factorial (by omega) (by omega)
    dsimp [slope]; rw [Nat.mul_assoc,Nat.div_mul_cancel hd,Nat.mul_comm]
  have hs : 0 < s := by
    have hn0 : n i₀ ≠ 0 := by
      intro h0
      have hv := (hrep i₀).self_of_nhds
      simp [h0,hz i₀] at hv
      exact hnon i₀ hi₀ hv.symm
    have hpos := Nat.mul_pos hE (Nat.pos_of_ne_zero hn0)
    have heq := weight i₀
    apply Nat.pos_of_ne_zero
    intro hs0
    change slope i₀ = 0 at hs0
    simp [hs0] at heq
    omega
  let b (i : Fin m) (t : ℂ) := t^(E*n i - s*(m-i.val))*u i (t^E)
  have comp0 : (0:ℂ)^E = 0 := zero_pow hE.ne'
  have tend : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,comp0] using (continuousAt_id.pow E : ContinuousAt (fun t : ℂ => t^E) 0).tendsto
  refine ⟨E,s,hE,hs,b,?_,?_,?_,eventually_all.mpr ?_⟩
  · intro i
    have hcomp : AnalyticAt ℂ (u i) ((0:ℂ)^E) := by rw [comp0]; exact hu i
    have compA : AnalyticAt ℂ (fun t : ℂ => t^E) 0 := analyticAt_id.pow E
    exact (analyticAt_id.pow _).mul (hcomp.comp (f := fun t : ℂ => t^E) compA)
  · refine ⟨i₀,?_⟩
    have eq : E*n i₀ - s*(m-i₀.val) = 0 := by dsimp [s]; rw [weight]; omega
    simpa [b,eq,comp0] using hnon i₀ hi₀
  · intro i he
    have hh : i ∉ active := fun h => (mem i).mp h ((ha i).order_eq_top_iff.mpr he)
    funext t
    simp [b,hoff i hh]
  · intro i
    filter_upwards [tend.eventually (hrep i)] with t ht
    rw [ht,←pow_mul]
    by_cases hi : i ∈ active
    · have hw : s*(m-i.val) ≤ E*n i := (Nat.mul_le_mul_right _ (hmin i hi)).trans_eq (weight i)
      dsimp only [b]
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hw]
    · simp [b,hoff i hi]

end MixedLoewner.NewtonNormalization
