# The mixed Loewner inequality for real analytic functions

[Read Theorems A and B](MixedLoewner/MainStatements.lean) · [Open their proofs](MixedLoewner/MainProofs.lean) · [Read the mathematical manuscript](manuscript/mixed-loewner.pdf)

Let $U$ be a real-valued real analytic germ at $0\in\mathbb R^2$. Fix $d\ge 1$ and complex coefficients $|\beta_j|<1$, and set

$$
B=\prod_{j=1}^d(\partial_z+\beta_j\partial_{\bar z}).
$$

**Theorem A.** If $BU$ has an isolated zero at the origin, its local index on a counterclockwise circle satisfies
$\operatorname{ind}_0(BU)\ge -d$. The potential $U$ may have a non-isolated zero set or a nonzero constant term.

**Theorem B.** Under the same hypotheses, write $U=\sum_j U_j$ in homogeneous Taylor terms. Let $n$ be the first degree for which $BU_n$ is nonzero, and put $U^{\mathrm{eff}}=\sum_{j\ge n}U_j$. If $n\ge 2d-1$, then

$$
\operatorname{ind}_0(BU)\ge b(U^{\mathrm{eff}})-d.
$$

Here $2b$ is the total number of real zero half-branches of the effective input, each weighted by its multiplicity. Lemma 1.1 on page 5 defines the effective degree $n$ and the effective input. Section 1.5 on page 6 states Theorems A and B.

## Reading the files

| File | Contents |
| --- | --- |
| [MainStatements.lean](MixedLoewner/MainStatements.lean) | The analytic bounds and their hypotheses, followed by the related pure derivative and polynomial statements. |
| [MainPrerequisites.lean](MixedLoewner/MainPrerequisites.lean) | A guide to the definitions used in the main statements. [MainDefinitions.lean](MixedLoewner/MainDefinitions.lean) defines the Wirtinger derivatives, mixed operator, isolated zero and local index. |
| [MainProofs.lean](MixedLoewner/MainProofs.lean) | The Lean proofs of the named statements. |
| [Proof map](manuscript/PROOF_MAP.md) | Links from steps in the mathematical proof to intermediate Lean results. |

For the pure derivative, conjugation gives $\operatorname{ind}_0(\partial_{\bar z}^d U)\le d$. For a real homogeneous polynomial $P$ of degree $M\ge 2d-1$ with $BP$ nonvanishing on the unit circle, the lower bound is $s(P)-d$, where $s(P)$ counts real projective zero lines with multiplicity.

## Manuscript and publication

The paper is available as a [PDF](manuscript/mixed-loewner.pdf). Its [TeX source](manuscript/main.tex) uses six section files and [references.bib](manuscript/references.bib). To build it with pdfLaTeX and BibTeX, run these commands from the repository root in a terminal with LaTeX and `latexmk` installed.

```sh
cd manuscript
latexmk -pdf -bibtex -jobname=mixed-loewner main.tex
cd ..
```

The [GitHub publishing guide](docs/PUBLISH_ON_GITHUB.md) covers creating the repository, updating the link printed in the paper, verifying a commit and tagging a release.

## Why the branch count is well defined

Choose one oriented tangent ray and rotate it to the positive horizontal axis. Two different transverse shears can describe the same branch by different functions. To compare them, intersect both descriptions with the same physical line $x=a$ for sufficiently small $a>0$. In a narrow cone around the ray they give the same zeros. At each zero, the number of sheets counted with repetition is the order of the same one-variable analytic function in the vertical direction. Summing these orders gives the same ray count for both preparations. [RayBranchUniqueness.lean](MixedLoewner/RayBranchUniqueness.lean)

Lean also proves that the effective degree and input are unique, that the branch number depends only on the germ, and that the two orientations of every tangent line give an even total multiplicity. Consequently the factor of $1/2$ in Theorem B gives an integer. [EffectiveInputUniqueness.lean](MixedLoewner/EffectiveInputUniqueness.lean) · [BranchNumberUniqueness.lean](MixedLoewner/BranchNumberUniqueness.lean) · [BranchNumberParity.lean](MixedLoewner/BranchNumberParity.lean)

## Build and verify

Use the folder containing `lakefile.toml`. The project pins Lean and Mathlib to version 4.19.0. Setup instructions for VS Code are available for [Windows](docs/BUILD_IN_VSCODE.md) and [macOS](docs/BUILD_ON_MAC.md).

```sh
lake exe cache get
lake build
lake env lean VerifyManuscript.lean
lake env lean VerifyAll.lean
```

The first command downloads Mathlib's compiled files. [VerifyManuscript.lean](VerifyManuscript.lean) checks the main declarations and prints their axiom dependencies. [VerifyAll.lean](VerifyAll.lean) checks the transitive dependencies of kernel-safe project declarations against the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`. The [GitHub Actions workflow](.github/workflows/lean.yml) runs the build and both checks on pushes and pull requests.

The [manuscript audit](verification/manuscript-audit.log) records the theorem statements and their axiom dependencies from the release build. The [theorem index](verification/THEOREMS.tsv) lists the declarations by source module.
