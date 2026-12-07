# Proof and Lean Formalization of a Conjecture of Loewner for Real Analytic Functions

*Contributed by Ao Shen and Hristo Sendov*

[Paper (PDF)](manuscript/mixed-loewner.pdf) · [Main statements](MixedLoewner/MainStatements.lean) · [Proofs in Lean](MixedLoewner/Proofs.lean) · [Paper-to-Lean proof map](manuscript/PROOF_MAP.md) · [Independent reading guide](docs/READ_STATEMENTS.md)

This repository contains a detailed manuscript and Lean 4 proofs of two index inequalities for mixed elliptic differential operators. **Theorems A and B hold in every positive operator order and every effective degree.** The former restriction $n\ge2d-1$ on Theorem B is no longer needed.


## Main Results

Let $U$ be real valued and real analytic near $0$, let $d\ge1$, and let $\beta_1,\ldots,\beta_d$ be complex constants with $|\beta_j|<1$. Set

$$
B=\prod_{j=1}^{d}(\partial_z+\beta_j\partial_{\bar z}).
$$

**Theorem A.** If $BU$ has an isolated zero at the origin, then

$$
\operatorname{ind}_0(BU)\ge-d.
$$

**Theorem B.** Under the same hypotheses, write $U=\sum_{j\ge0}U_j$, where $U_j$ is a homogeneous polynomial of degree $j$. Let $n$ be the first degree for which $BU_n$ is not identically zero, and set $U^{\mathrm{eff}}=\sum_{j\ge n}U_j$. Then

$$
\operatorname{ind}_0(BU)\ge b(U^{\mathrm{eff}})-d.
$$

Here $2b(U^{\mathrm{eff}})$ is the total multiplicity of the real zero half-branches of $U^{\mathrm{eff}}$ through the origin. An isolated real zero contributes no half-branches. The count is intrinsic, finite and even, so $b$ is a nonnegative integer.

## Background: Loewner's conjecture and Titus's strengthening

Identify the plane with $\mathbb C$, write $z=x+iy$, and use the Wirtinger derivatives

$$
\partial_z=\tfrac12(\partial_x-i\partial_y),\qquad
\partial_{\bar z}=\tfrac12(\partial_x+i\partial_y).
$$

For a complex-valued field $F$ with an isolated zero at the origin, its index $\operatorname{ind}_0F$ is its winding number on a sufficiently small counterclockwise circle. Thus $z^m$ has index $m$, whereas $\bar z^{\,m}$ has index $-m$.

**Loewner's analytic index conjecture** asserts that, for real-valued real analytic $U$ and $d\ge1$,

$$
\operatorname{ind}_0(\partial_{\bar z}^{\,d}U)\le d
$$

whenever the field has an isolated zero. The case $d=1$ concerns gradients. The case $d=2$ supplies the local index estimate used in the classical reduction of the analytic Carathéodory conjecture on umbilic points. That surface-geometric reduction is background, outside the Lean formalization here. See [Titus (1973), introduction](https://doi.org/10.1007/BF02392036) and [Gasull, §6.3, Problem 25](https://arxiv.org/abs/2012.02524).

For real $U$, complex conjugation relates $\partial_z^dU$ and $\partial_{\bar z}^{\,d}U$ and reverses their indices. Loewner's inequality is therefore equivalent to $\operatorname{ind}_0(\partial_z^dU)\ge-d$.

In [§12, Remark 2 of his 1973 paper](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6153-11511_2006_Article_BF02392036.pdf#page=33), **Titus proposed a mixed-operator strengthening**, replacing the pure power by

$$
L=\prod_{j=1}^d(a_j\partial_z+b_j\partial_{\bar z}),
\qquad |a_j|>|b_j|,
$$

and asking for the same lower bound $-d$. Dividing each factor by $a_j$ reduces this to the normalized operator below; a nonzero constant multiple of the output has the same index. Theorem A above prove the real analytic case of this strengthening. The manuscript's Remark 1.3 and Lemma 1.4 explain the orientation convention in Titus's projective-degree formulation. The hypotheses throughout this repository are real analytic.

## Proof in brief

On a shrinking circle, rescale $BU$ so its leading term is $BU_n$ on the unit circle. Zeros of that leading term prevent simply taking winding numbers in the limit. The angular argument principle separates a winding contribution from local corrections near its zero directions.

For $n\ge2d-1$, a complete chain of real differential operators with positive recurrence coefficients gives the homogeneous estimate. In the remaining degrees, the chain stops earlier: a Chebyshev bound for the terminal kernel and a weighted Rolle theorem supply the missing estimate. The local analytic argument follows convergent Puiseux branches, retaining the ranks permitted by the effective degree and controlling residual terms. Summing over both rays of each tangent line yields B, and $b\ge0$ yields A. Lean also retains an independent proof of A. The [proof map](manuscript/PROOF_MAP.md) explains the constructions and implementation differences.

## Discussion of the Lean formalization

**Read the statements independently.** `MainStatements.lean` imports only five project definition modules:

| File | Content |
| --- | --- |
| [MainPrerequisites](MixedLoewner/MainPrerequisites.lean) | Entry point and inventory |
| [MainDefinitions](MixedLoewner/MainDefinitions.lean) | Differential operators, isolated zero, winding, index, effective degree |
| [MainBranchDefinitions](MixedLoewner/MainBranchDefinitions.lean) | Effective input, relational ray counts, finite support and total |
| [MainCoordinateDefinitions](MixedLoewner/MainCoordinateDefinitions.lean) | Rotation, shear and real restriction |
| [MainSheetDefinitions](MixedLoewner/MainSheetDefinitions.lean) | Convergent sheets, tangency, reality and multiplicity |

Together with `MainStatements`, these six files contain every project definition needed to understand A and B. Mathlib supplies the underlying analysis. The other `Main*` files and `AnalyticBranchDefinitions` also stay within a definition-only boundary, but are unnecessary for this minimal reading route. The isolation check compiles the six files with project proof sources and compiled proof artifacts unavailable.

**Follow the proofs.** The endpoints are `MixedLoewner.MainTheorems.theoremA : TheoremA` and `MixedLoewner.MainTheorems.theoremB : TheoremB`, in [Proofs.lean](MixedLoewner/Proofs.lean). Both statements assert a unique local index. B also asserts existence and uniqueness of the effective input and ray counts, and existence of finite tangent support. These are proved conclusions: unavailable counts cannot make the statement vacuous. [StatementBridge](MixedLoewner/StatementBridge.lean) identifies the earlier numerical branch count with the public finite sum. See the [reading guide](docs/READ_STATEMENTS.md).

**Why the count is intrinsic.** The sheet factors are actual analytic functions, with repeated factors counted repeatedly. [RayBranchUniqueness](MixedLoewner/RayBranchUniqueness.lean) compares preparations, [BranchNumberUniqueness](MixedLoewner/BranchNumberUniqueness.lean) identifies the intrinsic total, and [BranchNumberParity](MixedLoewner/BranchNumberParity.lean) proves its evenness. The bridge also proves independence from the chosen finite tangent support.

## AI contributions and formal verification

As disclosed in the manuscript, OpenAI's GPT-6.2 Astra developed the mathematical proof and produced the Lean formalization; Anthropic's Claude Opus 5.5 wrote and organized the manuscript. The statement-layer revisions, verification tooling and repository documentation were prepared with OpenAI Codex assistance.

Readers are encouraged to inspect the mathematical arguments, the precise formal statements, and their correspondence with the paper. Lean checks proofs of the formal statements; the [proof map](manuscript/PROOF_MAP.md) records their relationship to the manuscript, including the analytic-coefficient specialization of an auxiliary relative Rolle theorem. The historical discussion, new Titus equivalence lemma and surface-geometric applications are not additional audited Lean endpoints.

## Build and check

From the directory containing `lakefile.toml`, with Lean's `elan` toolchain manager installed, run:

```sh
lake exe cache get
lake build
lake env lean VerifyMainDefinitions.lean
lake env lean VerifyManuscript.lean
lake env lean VerifyAll.lean
python3 scripts/check_dependencies.py
python3 scripts/check_statement_isolation.py
python3 scripts/test_dependency_checks.py
```

On Windows use `python` instead of `python3`. The Python tools explicitly use UTF-8. The project pins Lean 4.19.0 and Mathlib v4.19.0. 

The verified formalization passed a full Linux build, isolated statement compilation, exact theorem-type checks, and an audit of **5,945 theorem declarations and 7,638 kernel-safe declarations across 558 project modules**. Only `propext`, `Classical.choice` and `Quot.sound` occur as transitive axioms; the audits reject `sorryAx` and new mathematical axioms. This repository update preserves the verified Lean sources unchanged and replaces the manuscript and documentation. [Verification records](verification/VERIFICATION.md) · [Axiom audit](verification/axiom-audit.log)

To rebuild the [paper's TeX source](manuscript/main.tex), use pdfLaTeX, BibTeX and `latexmk`:

```sh
cd manuscript
latexmk -pdf -bibtex -jobname=mixed-loewner main.tex
```

After changing packaged files, return to the repository root and run `python3 scripts/update_checksums.py` (Windows: `python scripts/update_checksums.py`). Checksums identify file contents; the Lean commands above verify proofs.

## References and update instructions

- C. J. Titus, *A proof of a conjecture of Loewner and of the conjecture of Caratheodory on umbilic points*, Acta Mathematica **131** (1973), 43–77. [DOI](https://doi.org/10.1007/BF02392036). The mixed-operator question is in §12, Remark 2.
- A. Gasull, *Some open problems in low dimensional dynamical systems*, §6.3, Problem 25 in the [arXiv version](https://arxiv.org/abs/2012.02524).
- [Full bibliography](manuscript/references.bib) 