# Verification of the revised self-contained statements

Verified on 2026-12-06 on Linux with Lean 4.19.0 and pinned Mathlib v4.19.0.
These results were regenerated from the revised source; they are not the stale
logs supplied with the unbuilt archive. Windows instructions and explicit UTF-8
handling are included, but the full build was executed on Linux.

```lean
MixedLoewner.MainTheorems.theoremA : MixedLoewner.TheoremA
MixedLoewner.MainTheorems.theoremB : MixedLoewner.TheoremB
```

| Check | Result | Evidence |
| --- | --- | --- |
| Full `lake build` | Passed | [build.log](build.log) |
| Public definition boundary | Exactly five definition modules plus MainStatements; no project proof imports | [definition-audit.log](definition-audit.log) |
| Isolated public compilation | Six public files compiled with other project sources and proof artifacts unavailable | [isolation-audit.log](isolation-audit.log) |
| Exact main types and axioms | Both unrestricted endpoints passed | [manuscript-audit.log](manuscript-audit.log) |
| Project theorem declarations | 5,945 checked | [axiom-audit.log](axiom-audit.log) |
| All kernel-safe project declarations | 7,638 checked across 558 content modules | [axiom-audit.log](axiom-audit.log) |
| Transitive axioms | Only `propext`, `Classical.choice`, `Quot.sound` | [axiom-audit.log](axiom-audit.log) |
| Broader Main*/AnalyticBranchDefinitions boundary | Nine modules; definition-only project closure | [dependency-audit.log](dependency-audit.log) |
| Dependency graph | No project cycles, missing imports, or unused source modules | [dependency-audit.log](dependency-audit.log) |
| External source inventory | 3,768 transitive imports fully resolved | [MAIN_TRANSITIVE_IMPORTS.json](MAIN_TRANSITIVE_IMPORTS.json) |
| Dependency regression tests | All nine passed, including UTF-8 and rejection cases | [dependency-tests.log](dependency-tests.log) |
| Theorem index | 5,945 exact declarations exported | [index.log](index.log), [THEOREMS.tsv](THEOREMS.tsv) |
| Mathlib source | Pinned revision c44e0c8ee63ca166450922a373c7409c5d26b00b; working tree unmodified | [lake-manifest.json](../lake-manifest.json) |

Existing style/linter warnings in the proof development are not proof errors.
The complete build included the revised `StatementBridge` and `Proofs` modules.
No unproved placeholders or new mathematical axioms were introduced.

`VerifyManuscript.lean` requires each endpoint to be a theorem whose type is
syntactically the constant `TheoremA` or `TheoremB`, then rejects nonstandard
transitive axioms. `VerifyAll.lean` checks every retained theorem and kernel-safe
project declaration, including private and generated declarations. Any
`sorryAx` dependency fails these audits.

The source dependency script is a static check, and is not a substitute for
Lean's kernel. The isolation check additionally compiles a fresh copy of only
the six statement files, using the pinned external dependencies while excluding
the project's proof sources and compiled proof directories from Lean's path.
The nine regression tests exercise both accepted UTF-8 input and rejected
cycles, missing imports, forbidden imports/declarations, and unused modules.

See [STATUS.json](STATUS.json) for commands and machine-readable results,
[READ_STATEMENTS.md](../docs/READ_STATEMENTS.md) for the independent reading
route, and [PROOF_MAP.md](../manuscript/PROOF_MAP.md) for manuscript correspondence.
The analytic-coefficient specialization of the auxiliary relative Rolle theorem
does not restrict the public analytic Theorems A or B.

[SOURCE_HASHES.tsv](SOURCE_HASHES.tsv) identifies the checked project Lean files.
[SHA256SUMS](../SHA256SUMS) covers all packaged files other than itself.
The manuscript was subsequently replaced with the newly supplied PDF and TeX sources. Its PDF hash is
`824ff03c640a886537f059a27ac74718295ee2a2ab4d09a1dc551b44c66a6bc4`.
All 563 Lean source files match the original SOURCE_HASHES.tsv exactly, so the successful Lean build and audit records above remain applicable; they have not been relabeled as a new build. The updated A/B statements were compared with MainStatements, and the new TeX sources independently compiled to 77 pages with no unresolved citations or references. See [MANUSCRIPT_UPDATE.json](MANUSCRIPT_UPDATE.json).
