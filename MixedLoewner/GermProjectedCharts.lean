import MixedLoewner.RamifiedGermUnit
import MixedLoewner.RamifiedPreparedChart

/-! # Convergent input and derivative charts of a regular bivariate germ

All centers, scales, and lists of derivative directions use the same
ramification, sheets, and unit. These three objects are constructed from
analyticity and regularity of the central fiber alone.
-/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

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

def prepareGerm {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hr : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z) = 0) : PreparedGerm F := Classical.choice (by
  obtain ⟨e,he,hs,ha,u,hu,hu0,hfac⟩ := Analytic.germ_puiseux_unit_factorization hF hr
  exact ⟨⟨e,he,hs,fun h hh => (ha h hh).1,fun h hh => (ha h hh).2,u,hu,hu0,hfac⟩⟩)

def PreparedGerm.system {F} (P : PreparedGerm F) := System.fromSheets P.roots P.analytic

theorem regular_germ_chart {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hr : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z) = 0) (b : ℕ → ℂ) {p : ℕ}
    (hp : 0 < p) (hb : b 0 = 0) (v : ℂ) :
    let P := prepareGerm hF hr
    let S := P.system
    let q := C (P.unit (0,0)) * S.contactFace b p
    q.natDegree = (S.contactPacket b p).card ∧
    AnalyticAt ℂ (S.unitChart P.unit b p) (0,v) ∧
    S.unitChart P.unit b p (0,v) = q.eval v ∧
    ∀ᶠ z in 𝓝 ((0,v) : ℂ × ℂ),
      F (chartMap P.e p b z) = z.1^(S.chartWeight b p) * S.unitChart P.unit b p z := by
  let P := prepareGerm hF hr
  exact ramified_unit_chart P.roots P.analytic P.factorization P.analyticUnit P.nonzeroUnit b hp hb v

theorem regular_germ_projected_chart {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hr : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z) = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : (prepareGerm hF hr).e < p)
    (hb : ∀ j ≤ (prepareGerm hF hr).e, b j = 0) (cs : List ℝ)
    (hc : cs.length ≤ ((prepareGerm hF hr).system.contactPacket (fun j => (b j:ℂ)) p).card)
    (v : ℝ) :
    let P := prepareGerm hF hr
    let S := P.system
    let bc := fun j => (b j:ℂ)
    let k := S.chartWeight bc p - cs.length*p
    ∃ H : ℝ × ℝ → ℝ, AnalyticAt ℝ H (0,v) ∧
      Characteristic.Carries (realCenter b p) P.e p k v
        (Characteristic.directions (cs.map Characteristic.transDirection) (realInput F)) H ∧
      H (0,v) = iteratedDeriv cs.length
        (fun a : ℝ => (P.unit (0,0) * (S.contactFace bc p).eval (a:ℂ)).re) v := by
  let P := prepareGerm hF hr
  exact ramified_projected_profile P.positive hF P.roots P.analytic P.factorization
    P.analyticUnit P.nonzeroUnit b hp hb cs hc v

end MixedLoewner.PuiseuxSheets
