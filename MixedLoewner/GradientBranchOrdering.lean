import MixedLoewner.NewtonBranch
import Mathlib.Data.Finset.Sort

/-! Ordering the simple real roots of a finite analytic family gives
single-valued analytic branches on an interval. -/
noncomputable section
open Set Filter
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

theorem ordered_root_sections {D : Set ℝ} (hD : IsOpen D) (S : ℝ → Finset ℝ) (n : ℕ)
    (card : ∀ r∈D, (S r).card=n)
    (lift : ∀ r∈D, ∀ x∈S r, ∃ g : ℝ → ℝ, g r=x ∧ AnalyticAt ℝ g r ∧
      ∀ᶠ t in 𝓝 r, g t∈S t) :
    ∃ θ : Fin n → ℝ → ℝ, (∀ i, AnalyticOnNhd ℝ (θ i) D) ∧
      ∀ r∈D, StrictMono (fun i => θ i r) ∧ range (fun i => θ i r) = (S r:Set ℝ) := by
  classical
  let θ (i : Fin n) (r : ℝ) := if hr : r∈D then (S r).orderEmbOfFin (card r hr) i else 0
  have profile (r : ℝ) (hr : r∈D) : (fun i => θ i r) = (S r).orderEmbOfFin (card r hr) := by
    funext i; simp [θ,hr]
  refine ⟨θ,?_,fun r hr => ⟨by rw [profile r hr]; exact OrderEmbedding.strictMono _,
    by rw [profile r hr,Finset.range_orderEmbOfFin]⟩⟩
  intro i r hr
  have mem (j : Fin n) : θ j r∈S r := by simp [θ,hr]
  choose ψ he ha hroot using fun j : Fin n => lift r hr (θ j r) (mem j)
  have localOrder (x y : Fin n) : ∀ᶠ v in 𝓝 r, x<y → ψ x v < ψ y v := by
    by_cases h : x<y
    · have H : ψ x r<ψ y r := by rw [he,he,show θ x r=_ from congrFun (profile r hr) x,
        show θ y r=_ from congrFun (profile r hr) y]; exact OrderEmbedding.strictMono _ h
      exact ((ha x).continuousAt.eventually_lt (ha y).continuousAt H).mono (fun _ hh _ => hh)
    · exact Filter.Eventually.of_forall (fun _ h' => False.elim (h h'))
  apply (ha i).congr
  filter_upwards [hD.mem_nhds hr,eventually_all.mpr hroot,
    eventually_all.mpr (fun x => eventually_all.mpr (localOrder x))] with v hv roots or
  have H := Finset.orderEmbOfFin_unique (card v hv) roots (fun x y h => or x y h)
  exact congrFun (H.trans (profile v hv).symm) i

end MixedLoewner.Analytic.Gradient
