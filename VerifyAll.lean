import MixedLoewner
import Lean.Util.CollectAxioms

/-! Audit every project theorem by its defining module, including private
lemmas and generated theorems. Share the visited set across the dependency
traversal. An unproved placeholder introduces sorryAx and fails the audit. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if ci.isTheorem && (`MixedLoewner).isPrefixOf env.header.moduleNames[idx.toNat]! then
        names := names.push n
  unless names.size > 0 do throwError "No project theorems were imported."
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom dependency: {ax}"
  logInfo m!"Audited {names.size} project theorem declarations and all of their transitive dependencies."
  logInfo m!"Transitive axiom dependencies: {st.axioms}"

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let modules := env.header.moduleNames.filter (fun m => (`MixedLoewner).isPrefixOf m && m != `MixedLoewner)
  let sources ← ("MixedLoewner" : System.FilePath).readDir
  let sourceNames := sources.filterMap fun entry => do
    guard (entry.path.extension == some "lean")
    let stem ← entry.path.fileStem
    return Name.str `MixedLoewner stem
  for mod in sourceNames do
    unless modules.contains mod do throwError "Source module missing from audit: {mod}"
  unless modules.size == sourceNames.size do throwError "Imported and on-disk module counts differ"
  logInfo m!"Imported {modules.size} MixedLoewner content modules."
  -- Include every kernel-safe project declaration, including all generated
  -- safe declarations. The executable compiler also emits unsafe auxiliaries.
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`MixedLoewner).isPrefixOf env.header.moduleNames[idx.toNat]! && !ci.isUnsafe then
        names := names.push n
  unless names.size > 0 do throwError "No project declarations were imported."
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom dependency: {ax}"
  logInfo m!"Audited {names.size} kernel-safe project declarations and all their transitive dependencies."
  logInfo m!"Transitive axiom dependencies for that extended set: {st.axioms}"

