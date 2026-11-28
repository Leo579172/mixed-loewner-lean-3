# Proof and Lean Formalization of a Mixed Loewner inequality for real analytic functions

*Contributed by Ao Shen and Hristo Sendov*


[Paper (PDF)](manuscript/mixed-loewner.pdf) · [Main statements in Lean](MixedLoewner/MainStatements.lean) · [Proofs in Lean](MixedLoewner/MainProofs.lean) · [Paper-to-Lean proof map](manuscript/PROOF_MAP.md)

Let $U$ be real valued and real analytic near the origin of the plane. Fix an integer $d\\ge 1$ and complex constants $\\beta\_1,\\ldots,\\beta\_d$ of modulus less than one. Using the Wirtinger derivatives, form the operator

$$
B=\\prod\_{j=1}^{d}(\\partial\_z+\\beta\_j\\partial\_{\\bar z}).
$$

**Theorem A.** Suppose $BU$ has an isolated zero at the origin. Its index, the winding number of $BU$ on a sufficiently small counterclockwise circle, satisfies

$$
\\mathrm{ind}\_0(BU)\\ge -d.
$$

**Theorem B.** Under the same hypotheses, write $U=\\sum\_j U\_j$ in homogeneous Taylor terms. Let $n$ be the first degree for which $BU\_n$ is not identically zero, and let $U^{\\mathrm{eff}}=\\sum\_{j\\ge n}U\_j$. If $n\\ge 2d-1$, then

$$
\\mathrm{ind}\_0(BU)\\ge b(U^{\\mathrm{eff}})-d.
$$

Here $2b(U^{\\mathrm{eff}})$ counts the real half-branches of the zero set of the effective input at the origin, with multiplicity. Removing the lower Taylor terms preserves $BU$ and can change this branch count. See Lemma 1.1 and Remark 1.3 of the [paper](manuscript/mixed-loewner.pdf).

## Proof in brief

On a shrinking circle, rescale $BU$ so that its leading term is $BU\_n$ on the unit circle. If this leading term has zeros there, its winding cannot be read off by taking the limit on the circle. The paper shifts the angular variable a little into the upper half-plane. The argument principle expresses the index as the winding on this displaced contour plus the numbers of nearby zeros on its inner side.

For $n\\ge 2d-1$, a chain of real differential operators with positive recurrence coefficients bounds the displaced winding. Near a tangent line of high multiplicity, the proof follows the Puiseux branches on each ray to the scales at which they separate. A signed crossing estimate supplies the remaining contribution from that ray. Summing over both rays of each tangent line gives Theorem B. The branch number is nonnegative, giving Theorem A in this range. In the remaining degrees, the elementary winding bound $-(n-d)$ already suffices. [Detailed correspondence with Lean](manuscript/PROOF_MAP.md)

For the pure derivative, setting every $\\beta\_j=0$ and conjugating gives $`\mathrm{ind}_0(\partial_{\bar z}^{d}U)\le d`$. The repository also proves refinements for real polynomials. For a homogeneous real polynomial of degree at least $2d-1$ whose mixed derivative is nonzero on the unit circle, the lower bound is the total multiplicity of its real zero lines minus $d$. [Pure and polynomial statements](MixedLoewner/MainStatements.lean)

## Discussion of the Lean formalization

**From the statement to its proof.** The real plane is represented by the complex numbers with real scalars. In Lean, `U : ℂ → ℝ` and `AnalyticAt ℝ U 0` express precisely the local real-analytic hypothesis. A list of $d$ coefficients specifies $B$. The predicate `HasLocalIndex F k` says that every sufficiently small positively oriented circle has winding number $k$. Open `TheoremA` or `TheoremB` for the statement, then `MainTheorems.theoremA` or `MainTheorems.theoremB` for its proof. [Definitions](MixedLoewner/MainDefinitions.lean) · [Statements](MixedLoewner/MainStatements.lean) · [Proofs](MixedLoewner/MainProofs.lean)

**Two ways to follow the argument.** The paper follows a displaced angular contour. Lean also works in the coordinate $w=e^{i\\theta}$, in which an upward displacement of $\\theta$ moves $w$ inside the unit circle. This lets Lean keep track of how many roots near each boundary zero move inward. For Theorem A, the formal proof treats operator orders one and two separately and uses the general crossing estimate in higher orders. For Theorem B, it retains both oriented branch counts until the final sum. [Conservation of root counts](MixedLoewner/PacketConservation.lean) · [Theorem A](MixedLoewner/AllOrderManuscript.lean) · [Theorem B](MixedLoewner/AnalyticBranchBound.lean)

**Why the geometric count is a number.** The choice of coordinates and Puiseux factorization belongs to the proof. Lean proves that two such choices give the same count on a ray by intersecting both with the same transverse line. At each intersection, the number of coincident sheets equals the vanishing order of the same one-variable function. The formalization also proves that the sum over both orientations is even. In particular, the half appearing in Theorem B is a natural number. [Uniqueness on a ray](MixedLoewner/RayBranchUniqueness.lean) · [Intrinsic total](MixedLoewner/BranchNumberUniqueness.lean) · [Parity](MixedLoewner/BranchNumberParity.lean)

## AI contributions and formal verification

OpenAI’s GPT-6.2 Astra developed the mathematical proof and produced the Lean 4 formalization in this repository. Anthropic’s Claude Opus 5.5 wrote and organized the manuscript. Readers are encouraged to check the mathematical arguments independently, inspect the formalized statements, and compare their hypotheses and conclusions with the paper. The proof map is intended to help with this comparison. [Disclosure, p. 3](manuscript/mixed-loewner.pdf#page=3) · [Proof map](manuscript/PROOF_MAP.md)

## Build and check

From the directory containing `lakefile.toml`, with Lean’s `elan` toolchain manager installed, run the following commands. The project pins Lean and Mathlib to version 4.19.0.

```sh
lake exe cache get
lake build
lake env lean VerifyManuscript.lean
lake env lean VerifyAll.lean
```

The first command fetches compiled Mathlib dependencies. The manuscript check prints the main declarations and their axiom dependencies. The full audit checks the transitive dependencies of all project theorems. The recorded run covers 5,044 theorem declarations in 459 project modules and reports `propext`, `Classical.choice`, and `Quot.sound`. [Manuscript check](VerifyManuscript.lean) · [Full audit](VerifyAll.lean) · [Audit output](verification/axiom-audit.log)

To rebuild the paper from its [TeX source](manuscript/main.tex), run these commands from the repository root with pdfLaTeX, BibTeX and `latexmk` installed.

```sh
cd manuscript
latexmk -pdf -bibtex -jobname=mixed-loewner main.tex
```

