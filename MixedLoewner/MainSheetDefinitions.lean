import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! # Prepared analytic sheets used in the main statements

This file contains only data types, definitions, and the elementary proof fields
needed to build `System.fromSheets`. Every import is from Mathlib. In particular,
Newton--Puiseux existence, sheet uniqueness, and all Loewner inequalities are
proved elsewhere and are not dependencies of these definitions.

A `PreparedGerm` records an actual convergent factorization with a nonvanishing
analytic unit. Repeated sheets remain repeated list entries. `realPacket` selects
those sheets whose values are real on sufficiently small positive parameters.
-/
noncomputable section
open Polynomial Complex Filter Classical
open scoped Topology

namespace MixedLoewner.RamifiedFactorization

/-- Monic polynomial whose factors are the listed analytic sheet values. -/
def splitPolynomial (hs : List (ℂ → ℂ)) (t : ℂ) : ℂ[X] :=
  (hs.map (fun h => X-C (h t))).prod

end MixedLoewner.RamifiedFactorization

namespace MixedLoewner.PuiseuxSheets

structure System (f : ℂ → ℂ[X]) (n : ℕ) where
  ramification : ℕ
  positive : 0 < ramification
  sheets : List (ℂ → ℂ)
  length_eq : sheets.length = n
  expansion : Fin sheets.length → FormalMultilinearSeries ℂ ℂ ℂ
  convergent : ∀ i, HasFPowerSeriesAt (sheets.get i) (expansion i) 0
  factors : ∀ᶠ t in 𝓝 0, f (t^ramification) = RamifiedFactorization.splitPolynomial sheets t

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.coefficients (S : System f n) (i : Fin S.sheets.length) := (S.expansion i).coeff

def System.fromSheets (hs : List (ℂ → ℂ)) (ha : ∀ h ∈ hs, AnalyticAt ℂ h 0) :
    System (RamifiedFactorization.splitPolynomial hs) hs.length where
  ramification := 1
  positive := by decide
  sheets := hs
  length_eq := rfl
  expansion i := (ha (hs.get i) (List.get_mem _ i)).choose
  convergent i := (ha (hs.get i) (List.get_mem _ i)).choose_spec
  factors := Eventually.of_forall fun t => by simp

/-- First unequal Taylor coefficient below p, or p if there is none. -/
def contact (a b : ℕ → ℂ) (p : ℕ) : ℕ :=
  if h : ∃ j, j < p ∧ a j ≠ b j then Nat.find h else p

def System.contactPacket (S : System f n) (b : ℕ → ℂ) (p : ℕ) : Finset (Fin S.sheets.length) :=
  Finset.univ.filter (fun i => contact (S.coefficients i) b p = p)

/-- Reality is a property of the actual sheet values on positive parameters. -/
def System.realSheet (S : System f n) (i : Fin S.sheets.length) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, (S.sheets.get i (r:ℂ)).im = 0

def System.realPacket (S : System f n) (b : ℕ → ℂ) (p : ℕ) :=
  (S.contactPacket b p).filter S.realSheet

structure PreparedGerm (F : ℂ × ℂ → ℂ) where
  e : ℕ
  positive : 0 < e
  roots : List (ℂ → ℂ)
  analytic : ∀ h ∈ roots, AnalyticAt ℂ h 0
  through_origin : ∀ h ∈ roots, h 0 = 0
  unit : ℂ × ℂ → ℂ
  analyticUnit : AnalyticAt ℂ unit (0,0)
  nonzeroUnit : unit (0,0) ≠ 0
  factorization : (fun z : ℂ × ℂ => F (z.1^e,z.2)) =ᶠ[𝓝 (0,0)]
    fun z => unit z * (roots.map (fun h => z.2-h z.1)).prod

def PreparedGerm.system {F} (P : PreparedGerm F) := System.fromSheets P.roots P.analytic

end MixedLoewner.PuiseuxSheets
