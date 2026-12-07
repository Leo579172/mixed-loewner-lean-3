import MixedLoewner.Proofs
import MixedLoewner.BranchNumberParity
import Lean.Util.CollectAxioms

/-! Print the exact public statements, check that the endpoints have exactly
these types, and FAIL if an endpoint depends on any axiom other than
propext, Classical.choice and Quot.sound. The full project audit is in
VerifyAll.lean. -/

#print MixedLoewner.TheoremA
#print MixedLoewner.TheoremB

#check (MixedLoewner.MainTheorems.theoremA : MixedLoewner.TheoremA)
#check (MixedLoewner.MainTheorems.theoremB : MixedLoewner.TheoremB)

open Lean in
run_cmd do
  let env ← getEnv
  let endpoints : List (Name × Name) := [
    (``MixedLoewner.MainTheorems.theoremA, ``MixedLoewner.TheoremA),
    (``MixedLoewner.MainTheorems.theoremB, ``MixedLoewner.TheoremB)]
  for (thm, stmt) in endpoints do
    let some ci := env.find? thm | throwError "Missing endpoint {thm}"
    unless ci.isTheorem do throwError "{thm} is not a theorem"
    unless ci.type == mkConst stmt do
      throwError "{thm} does not have type {stmt} syntactically: {ci.type}"
    let (_, st) := ((CollectAxioms.collect thm).run env).run {}
    for ax in st.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom dependency of {thm}: {ax}"
    logInfo m!"{thm} : {stmt}; axioms {st.axioms}"

-- Bridge lemmas from the proof-side branch number to the public statement.
#check @MixedLoewner.realRayCount_iff
#check @MixedLoewner.isRayCount_existsUnique
#check @MixedLoewner.exists_tangentSupport
#check @MixedLoewner.branchNumber_eq_halfBranchTotal
#check @MixedLoewner.halfBranchTotal_eq_of_support
#check @MixedLoewner.existsUnique_effectiveInput
#check @MixedLoewner.theoremB_of_branchNumber
