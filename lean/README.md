# Geometric Breuil–Mézard in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline).

This library formalizes eight direct (unconditional) Mathlib theorems alongside eighteen conditional deductions associated with all 11 numbered results of the paper on the potentially crystalline geometric Breuil–Mézard conjecture for `GL_n` (`p ∤ 2n`), together with the public-version compact-type independence assertion and eq. (7). The eight direct targets establish the Hodge–Tate normalization twist and archimedean sign `μ(c_v) = -1`, finite-field eigenvalue avoidance for `|k_0| > 3n`, Iwahori Hecke eigenvalue separation, auxiliary cycle embedding injectivity and sign reflection, unitriangular and finite Kronecker-product matrix unimodularity, the generalized eigenspace rank bound `rank(N^i) ≤ g_i(U)`, and the pure Weil–Deligne nested-interval string equality `rank(N^i) = g_i`. All proofs use Lean's three standard axioms only. Both cited external arithmetic-geometric theorems absent from Mathlib and unformalized arithmetic-geometric or patching bridge steps of the paper enter as explicit hypotheses (and module finiteness in Lemma 5.3 lies outside the formal rank statement); see [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact breakdown.

## How to verify

Install Lean through elan. Use Bash and Python 3. From this directory run

```bash
bash scripts/check.sh
```

The script checks the frozen statement hashes, scans proof sources, builds the library and comparison targets, and verifies all axiom reports against Lean's three standard axioms. A successful run ends with

```text
Checked 26 comparison targets and 53 supporting declarations against the three permitted axioms.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
