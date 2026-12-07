import MixedLoewner.MainStatements
import MixedLoewner.StatementBridge
import MixedLoewner.AllOrderManuscript
import MixedLoewner.AllDegreeFinalReduction
import MixedLoewner.AllDegreeHomogeneousEstimate

/-! # Proofs of the main statements

Theorems A and B hold in every positive operator order and every effective
degree. Theorem B combines the weighted homogeneous estimate of §§13–15 with
the truncated local analytic argument of §§18–23, and is then transferred to
the relational public statement by `theoremB_of_branchNumber`.
-/

namespace MixedLoewner.MainTheorems
open Analytic

/-- Theorem A, in every positive operator order. -/
theorem theoremA : TheoremA := by
  intro d hd U bs hlen hU hb hi
  obtain ⟨k₀, ⟨hk₀, bound⟩, _⟩ := mixed_loewner_index d hd U bs hlen hU hb hi
  refine ⟨⟨k₀, hk₀, fun j hj => localIndex_unique hj hk₀⟩, fun k hk => ?_⟩
  rw [localIndex_unique hk hk₀]
  exact bound

/-- Theorem B with the proof-side `branchNumber`, in every effective degree. -/
theorem theoremB_branchNumber : TheoremBBranchNumber :=
  theoremB_of_homogeneous (fun _p b bs hb e _hepos helow he =>
    homogeneousTangentEstimate_low b bs hb e helow he)

/-- Theorem B, in every effective degree. -/
theorem theoremB : TheoremB := theoremB_of_branchNumber theoremB_branchNumber

/-- The proved high-effective-degree range of Theorem B. -/
theorem theoremB_high_degree : TheoremBHighDegree := analyticBranchBound

end MixedLoewner.MainTheorems
