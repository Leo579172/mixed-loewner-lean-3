import MixedLoewner.PhysicalModeMonomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Exact sign and degree of a sum of distinct pure rank modes -/
open Complex Filter Set Polynomial MixedLoewner.Characteristic
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Erasing every rank below a cutoff at or below the witness rank cannot change
the sign of a surviving term at the witness degree.  This holds also when
several ranks have the same ramified weight. -/
theorem cutoff_face {I : Finset ℕ} {L low : ℕ} (hL : L ∈ I) (hlow : low ≤ L)
    (W : ℕ → ℕ) (c : ℕ → ℝ) (nonzero : ∀ i ∈ I, c i ≠ 0)
    (later : ∀ i ∈ I, L < i → W L < W i) :
    ∃ m : ℕ, ∃ Q : ℝ[X],
      (∀ i ∈ I, low ≤ i → m ≤ W i) ∧
      (∀ j, Q.coeff j = if j ∈ I ∧ low ≤ j ∧ W j = m then c j else 0) ∧
      (∀ a, Q.eval a = ∑ i ∈ I.filter (fun i => low ≤ i),
        if W i = m then a^i*c i else 0) ∧
      Q ≠ 0 ∧ Q.natDegree ≤ L ∧ (Q.natDegree = L → Q.leadingCoeff = c L) := by
  classical
  let J := I.filter (fun i => low ≤ i)
  have hLJ : L ∈ J := Finset.mem_filter.mpr ⟨hL,hlow⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image J W ⟨_,hLJ⟩
  let S := J.filter (fun j => W j = W i)
  let Q : ℝ[X] := ∑ j ∈ S, monomial j (c j)
  have coeff (j : ℕ) : Q.coeff j = if j ∈ I ∧ low ≤ j ∧ W j = W i then c j else 0 := by
    simp [Q,S,J,finset_sum_coeff,coeff_monomial, Finset.sum_ite_eq',and_assoc]
  have hQ : Q ≠ 0 := by
    intro hz
    have hij := Finset.mem_filter.mp hi
    have := coeff i
    simp [hz,hij.1,hij.2] at this
    exact nonzero i hij.1 this.symm
  refine ⟨W i,Q,fun j hj hlj => hmin _ (Finset.mem_filter.mpr ⟨hj,hlj⟩),coeff,?_,hQ,?_,?_⟩
  · intro a
    change Q.eval a = ∑ j ∈ J, if W j = W i then a^j*c j else 0
    simp only [Q,S,eval_finset_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [eval_monomial,mul_comm]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff,if_neg]
    rintro ⟨hjI,-,heq⟩
    have hlt := later j hjI hj
    have hle := hmin L hLJ
    omega
  · intro deg
    have hn := leadingCoeff_ne_zero.mpr hQ
    change Q.coeff Q.natDegree ≠ 0 at hn
    change Q.coeff Q.natDegree = _
    rw [deg,coeff] at *
    split <;> simp_all

/-- A finite sum of actual companion fields with rank-monomial initial
charts has a single analytic normalized chart. Its boundary polynomial is
nonzero, even at a tie, and retains the sign at the witness degree whenever
the degree attains that witness. -/
theorem physical_cutoff_face {I : Finset ℕ} {L low e q : ℕ} {B : ℝ → ℝ}
    (hL : L ∈ I) (hlow : low ≤ L)
    (W : ℕ → ℕ) (c : ℕ → ℝ) (nonzero : ∀ i ∈ I, c i ≠ 0)
    (later : ∀ i ∈ I, L < i → W L < W i)
    (F : ℕ → ℂ → ℝ) (G : ℕ → ℝ × ℝ → ℝ)
    (modes : ∀ i ∈ I, ∀ a : ℝ, AnalyticAt ℝ (G i) (0,a) ∧ G i (0,a) = a^i*c i ∧
      Carries B e q (W i) a (F i) (G i)) :
    ∃ m : ℕ, ∃ Q : ℝ[X], ∃ A : ℝ × ℝ → ℝ,
      Q ≠ 0 ∧ Q.natDegree ≤ L ∧ (Q.natDegree = L → Q.leadingCoeff = c L) ∧
      ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a) = Q.eval a ∧
        Carries B e q m a (fun z => ∑ i ∈ I.filter (fun i => low ≤ i), F i z) A := by
  classical
  obtain ⟨m,Q,minimal,-,evaluates,ne,deg,top⟩ := cutoff_face hL hlow W c nonzero later
  let J := I.filter (fun i => low ≤ i)
  let A := fun p : ℝ × ℝ => ∑ i ∈ J, p.1^(W i-m) * G i p
  refine ⟨m,Q,A,ne,deg,top,fun a => ⟨?_,?_,?_⟩⟩
  · apply Finset.analyticAt_sum
    intro i hi
    exact (analyticAt_fst.pow _).mul (modes i (Finset.mem_filter.mp hi).1 a).1
  · rw [evaluates]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiI,hl⟩ := Finset.mem_filter.mp hi
    have h := minimal i hiI hl
    simp only [(modes i hiI a).2.1]
    split_ifs with heq
    · simp [heq]
    · simp [zero_pow (show W i-m ≠ 0 by omega)]
  · have together : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), ∀ i ∈ J, 0 < p.1 →
          F i (polyChart B e q p) = p.1^(W i)*G i p := by
      apply (Filter.eventually_all_finset J).mpr
      intro i hi
      exact (modes i (Finset.mem_filter.mp hi).1 a).2.2
    filter_upwards [together] with p hp ht
    change (∑ i ∈ J, F i (polyChart B e q p)) = p.1^m * ∑ i ∈ J, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiI,hl⟩ := Finset.mem_filter.mp hi
    rw [hp i hi ht,← mul_assoc,← pow_add,Nat.add_sub_of_le (minimal i hiI hl)]

end
end MixedLoewner.RamifiedTrace
