# Read Theorems A and B independently of their proofs

Start with `MixedLoewner/MainStatements.lean`. It imports five project definition
modules through `MainPrerequisites.lean`, and no project proof module. The
external mathematical foundation remains Lean 4.19.0 with Mathlib v4.19.0.

| Read | Mathematical content |
| --- | --- |
| `MainStatements.lean` | The two named propositions `TheoremA` and `TheoremB`. |
| `MainDefinitions.lean` | Actual real Fréchet/Wirtinger derivatives, the ordered mixed operator, an isolated zero, the continuous argument-lift definition of winding, the local index, and the first surviving homogeneous Taylor degree. |
| `MainBranchDefinitions.lean` | The effective Taylor tail, real half-branch count relation, finite tangent support, and ordinary finite total. |
| `MainCoordinateDefinitions.lean` | Rotation, transverse shear, real Cartesian restriction, and angle parametrization. |
| `MainSheetDefinitions.lean` | Actual convergent analytic sheet factorizations with a nonvanishing unit, tangency, reality, and multiplicity. |
| `MainPrerequisites.lean` | Imports and inventory of those definitions. |

## What Theorem A says

For every positive order `d`, every real-valued real analytic input `U`, and every
list `bs` of `d` complex coefficients with norm less than one, assume the actual
field `mixed bs (asComplex U)` has an isolated zero at the origin. Then its local
index exists uniquely, and every value satisfying the index definition is at
least `-d`. The index is defined using counterclockwise small circles.

## What Theorem B adds

Under the same hypotheses, the effective degree and effective input exist
uniquely. For every such pair, the local index exists uniquely; there is a unique
function assigning the real half-branch count to every oriented ray; these counts
have finite support on tangent lines; and for every valid index `k`, count
function `r`, and finite support `T`,

`(halfBranchTotal r T : ℚ) / 2 - d ≤ k`.

Here `T` is contained in `(0, π]` and each angle contributes the counts at both
`t` and `t + π`. It may include extra zero-count directions without changing the
sum. A count is witnessed by an actual local factorization into analytic sheets
after ramification and a transverse shear. Repeated sheets remain distinct list
entries and count repeatedly. Tangency requires the coefficients through the
ramification degree to vanish; reality is a property of the sheet values for
small positive real parameters.

Existence and uniqueness are conclusions, not extra user-supplied hypotheses.
Neither a missing effective input nor a missing branch count can make this
statement vacuous. There is no fallback-zero branch number or infinite-support
sum in this public formulation. The capped contact order used to describe
sheet tangency does use a first-index selection; its fallback is explicitly the
cap and does not define a branch count.

## Additional files and proof checking

`AnalyticBranchDefinitions.lean`, `MainBranchPreparationDefinitions.lean`, and
`MainPolynomialDefinitions.lean` remain definition-only compatibility files.
They also import no project proof modules, but are unnecessary for the six-file
reading route above. In particular, the older selected `branchNumber` is kept
for the existing proof development; it is not the number used in the public
statement's syntax.

The theorem proofs are in `Proofs.lean`. `StatementBridge.lean` proves that the
older count and the public finite count agree, proves support independence,
and supplies the public existence and uniqueness conclusions. Neither proof
file has a name beginning with `Main`.

After fetching the pinned Mathlib cache, run:

```sh
python3 scripts/check_statement_isolation.py
```

On Windows, use `python` instead of `python3`. This compiles a temporary copy of
only the six public files, removing all other project sources and compiled
proofs from Lean's search path. It checks the independence of the statements;
`lake build`, `VerifyManuscript.lean`, and `VerifyAll.lean` separately check their
proofs and axiom dependencies. See `verification/VERIFICATION.md` for the actual
recorded results.
