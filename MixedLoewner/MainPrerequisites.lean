import MixedLoewner.MainDefinitions
import MixedLoewner.MainBranchDefinitions

/-! # Complete project definition dependencies of Theorems A and B

This is the entire public definition entry point. Its project-import closure
consists of exactly these files:

* `MainDefinitions` (imports only Mathlib): Wirtinger derivatives, mixed
  products, isolated zero, small-circle winding, local index, effective degree.
* `MainCoordinateDefinitions` (imports `MainDefinitions`): directional
  derivatives, transverse shear, rotation, Cartesian restriction, `angle`.
* `MainSheetDefinitions` (imports only Mathlib): analytic sheet systems,
  contact packets, real sheets, `PreparedGerm`.
* `MainBranchDefinitions` (imports the three files above): effective input,
  `RealRayCount`, `IsRayCount`, `IsTangentSupport`, `halfBranchTotal`.

No project proof module is imported anywhere in this closure. No branch count
is defined by a fallback value, and the total is an ordinary finite sum.
The capped contact order in `MainSheetDefinitions` uses `Nat.find` only to
locate a first unequal coefficient, with the cap returned when none exists.
-/
