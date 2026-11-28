# Reading the manuscript alongside Lean

[The manuscript](./mixed-loewner.pdf) states Theorems A and B in §1.5 on page 6. Read their hypotheses in [MainStatements.lean](../MixedLoewner/MainStatements.lean), then open [MainProofs.lean](../MixedLoewner/MainProofs.lean) for the corresponding proofs. In VS Code, press **F12** on a name in a proof to follow it to its defining module.

## The main statements

| Paper | Lean declaration | What to compare |
| --- | --- | --- |
| Theorem A | `MixedLoewner.MainTheorems.theoremA : MixedLoewner.TheoremA` | For every positive order $d$ and every real-valued $U$ real analytic near $0$, if all $\lvert\beta_j\rvert<1$ and $BU$ has an isolated zero at $0$, then $\operatorname{ind}_0(BU)\ge -d$. |
| Theorem B | `MixedLoewner.MainTheorems.theoremB : MixedLoewner.TheoremB` | Under the same hypotheses, if the first surviving homogeneous degree satisfies $n\ge 2d-1$, then $\operatorname{ind}_0(BU)\ge b(U^{\mathrm{eff}})-d$. |
| Remark 1.2, pure power | `MixedLoewner.MainTheorems.pure_analytic` | With all $\beta_j=0$, complex conjugation gives the upper bound $\operatorname{ind}_0(\partial_{\bar z}^{d}U)\le d$ for an isolated zero of this field. |

In Lean, `U : ℂ → ℝ` and `AnalyticAt ℝ U 0` express real analyticity at the origin of the real plane. `HasLocalIndex F k` means that on every sufficiently small positively oriented circle, the field $F$ has winding number $k$. Both proofs give existence and uniqueness of the local index. [MainDefinitions.lean](../MixedLoewner/MainDefinitions.lean)

## The effective input and the count in Theorem B

| Paper | Where to look in Lean |
| --- | --- |
| Lemma 1.1 and Remark 1.3 | `existsUnique_effectiveInput` gives the degree $n$ and input $U^{\mathrm{eff}}$. The term at degree $n$ is the first whose mixed derivative is nonzero. `HasEffectiveInput.analyticAt_and_mixed_eq` proves the tail is analytic and the mixed outputs agree near zero. [EffectiveInputUniqueness.lean](../MixedLoewner/EffectiveInputUniqueness.lean) |
| Proposition 3.5 and Definition 3.6 | The paper counts a repeated real Puiseux sheet with its multiplicity. Lean's `HasRealRayCount` describes the count from a preparation on one oriented ray. `branchNumber` divides the sum of the counts for both orientations of every tangent line by two. [AnalyticBranchDefinitions.lean](../MixedLoewner/AnalyticBranchDefinitions.lean) |
| Independence of the preparation | `axisRealCount_eq_of_sheared_germs` proves equality for two choices of shear and Puiseux preparation. `existsUnique_realRayCount` gives the unique count for each oriented ray of an effective input. `totalRealHalfBranches_eq_of_preparation` identifies the intrinsic total with the sum from any admissible family. [RayBranchUniqueness.lean](../MixedLoewner/RayBranchUniqueness.lean) · [BranchNumberUniqueness.lean](../MixedLoewner/BranchNumberUniqueness.lean) |
| Integrality and the isolated-input case | `branchNumber_eq_nat_of_effectiveInput` proves that the half-total equals a natural number. If the effective input itself has an isolated zero, `branchNumber_eq_zero_of_isolatedZero` gives $b=0$. [BranchNumberParity.lean](../MixedLoewner/BranchNumberParity.lean) · [BranchNumberUniqueness.lean](../MixedLoewner/BranchNumberUniqueness.lean) |

## Selected steps in the proof

| Paper | Lean entry point |
| --- | --- |
| Theorem 8.3 and Proposition 9.8, angular chain and winding estimate | `physical_global_angular_chain` constructs the periodic differential chain for the mixed operator. `singular_physical_winding` uses the chain to bound the winding in terms of orders of real zero directions. [GlobalPolarChain.lean](../MixedLoewner/GlobalPolarChain.lean) · [SingularPhysicalWinding.lean](../MixedLoewner/SingularPhysicalWinding.lean) |
| End of §10, Theorem A in low degrees | `index_bounds_by_effective_degree` bounds the absolute index by $n-d$. Its lower bound implies Theorem A throughout the low-degree range in the paper. [EffectiveDegree.lean](../MixedLoewner/EffectiveDegree.lean) |
| §§14–16, first comparison, transport and signed crossings | `CutoffFit.first_primitive_of_pair` constructs the first comparison. The child-assignment lemmas pass the crossing data to a finer chart, and `measured_all_rank_induction` performs the induction on crossing groups. [PaperCutoffInitialization.lean](../MixedLoewner/PaperCutoffInitialization.lean) · [ManuscriptDriftChild.lean](../MixedLoewner/ManuscriptDriftChild.lean) · [ManuscriptMeasuredInduction.lean](../MixedLoewner/ManuscriptMeasuredInduction.lean) |
| §§17–18, passing from ray contributions to the index | `all_order_branch_index` bounds the weighted sum over opposing rays by $2(k+d)$, where $k$ is the local index. `analyticBranchBound` substitutes the intrinsic count and divides by two. The all-orders proof of A is `mixed_loewner_index`. [AllOrderBranches.lean](../MixedLoewner/AllOrderBranches.lean) · [AnalyticBranchBound.lean](../MixedLoewner/AnalyticBranchBound.lean) · [AllOrderManuscript.lean](../MixedLoewner/AllOrderManuscript.lean) |

The section and proposition numbers above refer to this edition of the paper. Some Lean source comments use numbering from an earlier exposition. For the complete list of Lean theorems and their defining modules, see the [declaration index](../verification/THEOREMS.tsv).
