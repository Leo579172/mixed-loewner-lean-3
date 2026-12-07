import MixedLoewner.MainStatements
import Lean

/-! The complete project import closure of the public statements must be
exactly the statement file and the five definition-layer files below. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[
    `MixedLoewner.MainStatements,
    `MixedLoewner.MainPrerequisites,
    `MixedLoewner.MainDefinitions,
    `MixedLoewner.MainBranchDefinitions,
    `MixedLoewner.MainCoordinateDefinitions,
    `MixedLoewner.MainSheetDefinitions]
  let projectModules := env.header.moduleNames.filter (fun m => (`MixedLoewner).isPrefixOf m)
  for mod in projectModules do
    unless allowed.contains mod do
      throwError "Public statement imports a non-public project module: {mod}"
  for mod in allowed do
    unless projectModules.contains mod do
      throwError "Expected definition-layer module was not loaded: {mod}"
  logInfo m!"MainStatements imports exactly {projectModules.size - 1} project definition modules and no proof modules."

#check MixedLoewner.TheoremA
#check MixedLoewner.TheoremB
#check MixedLoewner.Analytic.dz
#check MixedLoewner.Analytic.dbar
#check MixedLoewner.Analytic.mixed
#check MixedLoewner.Analytic.IsolatedZero
#check MixedLoewner.Analytic.circleWinding
#check MixedLoewner.Analytic.HasLocalIndex
#check MixedLoewner.Analytic.EffectiveDegree
#check MixedLoewner.HasEffectiveInput
#check MixedLoewner.RealRayCount
#check MixedLoewner.IsRayCount
#check MixedLoewner.IsTangentSupport
#check MixedLoewner.halfBranchTotal
#check MixedLoewner.PuiseuxSheets.PreparedGerm
