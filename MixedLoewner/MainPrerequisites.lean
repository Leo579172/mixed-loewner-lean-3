import MixedLoewner.AnalyticBranchDefinitions
import MixedLoewner.MainDefinitions
import MixedLoewner.PolynomialBranchDefinitions
import MixedLoewner.MainPolynomialMultiplicity

/-! # Definitions used in the main Loewner theorems

* `MainDefinitions` defines the Wirtinger derivatives, their pure and mixed
  products, an isolated zero, and the local index on counterclockwise circles.
* `AnalyticBranchDefinitions` defines the effective input and the branch number
  b of Theorem B for a real analytic germ.
* `PolynomialBranchDefinitions` defines a polynomial on the real plane, its
  first effective degree, and the real half-branch count of its effective input.
  `BranchCountDefinitions` specifies how a real sheet contributes to that count.
* `MainPolynomialDefinitions` realizes a homogeneous polynomial as the diagonal
  of a real multilinear form and restricts it to the unit circle.
  `MainPolynomialMultiplicity` counts its real zero directions with multiplicity.

Open a name in `MainStatements` with **Go to Definition** to read its Lean definition.
-/
