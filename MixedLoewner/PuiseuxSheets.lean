import MixedLoewner.NewtonPuiseux
import MixedLoewner.FiniteContacts
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Actual analytic sheets and finite contact trees

The roots of each prepared polynomial slice form exactly the multiset of
values of its Puiseux sheets. The leaves of their coefficient tree are
precisely the sheets that coincide as holomorphic germs. Distinct germs
are separated on every sufficiently small nonzero parameter slice.
-/
noncomputable section
open Polynomial Filter Complex
open scoped Topology ComplexConjugate
namespace MixedLoewner.PuiseuxSheets

structure System (f : ℂ → ℂ[X]) (n : ℕ) where
  ramification : ℕ
  positive : 0 < ramification
  sheets : List (ℂ → ℂ)
  length_eq : sheets.length = n
  expansion : Fin sheets.length → FormalMultilinearSeries ℂ ℂ ℂ
  convergent : ∀ i, HasFPowerSeriesAt (sheets.get i) (expansion i) 0
  factors : ∀ᶠ t in 𝓝 0, f (t^ramification) = RamifiedFactorization.splitPolynomial sheets t

/-- Monicity and the degree need only hold near zero. Polynomial
representatives away from the center may be arbitrary. -/
theorem exists_system {f : ℂ → ℂ[X]} {n : ℕ}
    (hm : ∀ᶠ t in 𝓝 0, (f t).Monic ∧ (f t).natDegree = n)
    (ha : ∀ j, AnalyticAt ℂ (fun t => (f t).coeff j) 0) : Nonempty (System f n) := by
  classical
  let good (t : ℂ) := (f t).Monic ∧ (f t).natDegree = n
  let g (t : ℂ) := if good t then f t else X^n
  have hg : g =ᶠ[𝓝 0] f := hm.mono fun t ht => if_pos ht
  have gmon (t : ℂ) : (g t).Monic := by
    by_cases h : good t
    · simpa [g,h] using h.1
    · simp [g,h,monic_X_pow]
  have gdeg (t : ℂ) : (g t).natDegree = n := by
    by_cases h : good t
    · simpa [g,h] using h.2
    · simp [g,h]
  have gan (j : ℕ) : AnalyticAt ℂ (fun t => (g t).coeff j) 0 :=
    (ha j).congr (hg.symm.mono fun t he => congrArg (fun p : ℂ[X] => p.coeff j) he)
  obtain ⟨E,hE,hs,hlen,hA,hF⟩ := NewtonPuiseux.convergent_puiseux_factorization n g gmon gdeg gan
  have hseries (i : Fin hs.length) : AnalyticAt ℂ (hs.get i) 0 := hA _ (List.get_mem hs i)
  choose p hp using hseries
  have ht : Tendsto (fun t : ℂ => t^E) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hE.ne'] using (continuousAt_id.pow E : ContinuousAt (fun t : ℂ => t^E) 0).tendsto
  refine ⟨⟨E,hE,hs,hlen,p,hp,?_⟩⟩
  filter_upwards [ht.eventually hg,hF] with t ht hf
  exact ht.symm.trans hf

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.coefficients (S : System f n) (i : Fin S.sheets.length) := (S.expansion i).coeff

def System.values (S : System f n) (t : ℂ) : Multiset ℂ := (S.sheets.map fun h => h t : List ℂ)

/-- Every root is present, and a repeated value contributes once per sheet. -/
theorem System.root_multiset (S : System f n) :
    ∀ᶠ t in 𝓝 0, (f (t^S.ramification)).roots = S.values t := by
  filter_upwards [S.factors] with t ht
  rw [ht]
  simpa only [RamifiedFactorization.splitPolynomial,System.values,← Multiset.prod_coe,
    ← Multiset.map_coe,Multiset.map_map,Function.comp_def] using
      (roots_multiset_prod_X_sub_C (S.values t))

theorem System.coefficients_eq_iff_germ (S : System f n) (i j : Fin S.sheets.length) :
    S.coefficients i = S.coefficients j ↔ S.sheets.get i =ᶠ[𝓝 0] S.sheets.get j := by
  constructor
  · intro he
    have he' (m : ℕ) : (S.expansion i).coeff m = (S.expansion j).coeff m := congrFun he m
    filter_upwards [(S.convergent i).eventually_hasSum,(S.convergent j).eventually_hasSum] with t hi hj
    simp only [zero_add,FormalMultilinearSeries.apply_eq_prod_smul_coeff,he'] at hi hj
    exact hi.unique hj
  · intro hg
    exact congrArg FormalMultilinearSeries.coeff
      ((S.convergent i).eq_formalMultilinearSeries_of_eventually (S.convergent j) hg)

/-- The first differing coefficient at each internal vertex is finite.
At a leaf, equality of the entire coefficient sequence is equality of germs. -/
theorem System.contactTree (S : System f n) :
    FiniteContacts.Tree S.coefficients Finset.univ := FiniteContacts.exists_tree _ _

theorem System.separate_simultaneously (S : System f n) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j : Fin S.sheets.length,
      S.sheets.get i t = S.sheets.get j t ↔ S.coefficients i = S.coefficients j := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  rcases (S.convergent i).analyticAt.eventually_eq_or_eventually_ne (S.convergent j).analyticAt with h | h
  · have he := (S.coefficients_eq_iff_germ i j).2 h
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun t ht => ⟨fun _ => he,fun _ => ht⟩
  · have hn : S.coefficients i ≠ S.coefficients j := by
      intro he
      have hab : S.sheets.get i =ᶠ[𝓝[≠] (0:ℂ)] S.sheets.get j :=
        ((S.coefficients_eq_iff_germ i j).1 he).filter_mono nhdsWithin_le_nhds
      obtain ⟨_,hne,heq⟩ := (h.and hab).exists
      exact hne heq
    exact h.mono fun _ ht => iff_of_false ht hn

end MixedLoewner.PuiseuxSheets
