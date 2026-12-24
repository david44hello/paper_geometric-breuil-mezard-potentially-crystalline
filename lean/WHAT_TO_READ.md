# What to read in this Lean 4 package

1. **`README.md`**: top-level verification status, scope boundaries, and how to run `bash scripts/check.sh`.
2. **`BreuilMezard/Defs.lean`**: single canonical library file containing all definitions and typed interfaces used by the 33 compared statements.
3. **`Challenge.lean`**: all 33 target theorem statements (covering all 11 numbered results of version 2 of the paper, plus §1.1, §3.1, §3.3 eq. (7), §5 compact-type independence, and 15 unconditional Mathlib theorems).
4. **`BreuilMezard/Paper/Statements.lean`** and **`BreuilMezard/Proofs/*.lean`**: complete zero-`sorry`, zero-custom-axiom proofs (`WeightsCycles.lean`, `CommAlg.lean`, `LinearAlg.lean`, `GlobalLift.lean`, `AuxLocalization.lean`, `Crystalline.lean`, `UnitaryWeights.lean`, `WeilDeligne.lean`, `ComplexPurity.lean`, `Monodromy.lean`, `NonVacuity.lean`).
5. **`CLAIM_MAP.tsv`**, **`SUPPORT.tsv`**, **`AUDIT_NOTES.md`**, **`comparator.json`**: exact claim-to-declaration map, supporting results, scope boundaries, and `lake comparator` + `nanoda` configuration.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
