# Geometric Breuil–Mézard Conjecture Proved in Every Dimension for Potentially Crystalline Lifts at Coprime Odd Primes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**MathPreprints:** [mathpreprints.org/WEUNJ.PXCZB](https://mathpreprints.org/WEUNJ.PXCZB)  
**Version:** `v3` (First version: December 20, 2026 UTC; This version: December 24, 2026, 14:12 UTC; mathematics unchanged since `v1`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25603145](https://doi.org/10.5281/zenodo.25603145) · [Zenodo (`v2`): 10.5281/zenodo.25436735](https://doi.org/10.5281/zenodo.25436735) · [Zenodo (`v1`): 10.5281/zenodo.25434124](https://doi.org/10.5281/zenodo.25434124) · [Zenodo (latest version): 10.5281/zenodo.25434123](https://doi.org/10.5281/zenodo.25434123)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v3) · [`v2`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v2) · [`v1`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v1) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/main/timestamps)

[Read the v3 paper](paper/geometric_breuil_mezard_potentially_crystalline_v3.pdf) · [v3 LaTeX source](paper/geometric_breuil_mezard_potentially_crystalline_v3.tex)

## Summary

For every n ≥ 1, odd prime p not dividing n (that is, p ∤ 2n), and finite extension K/ℚₚ, we prove the potentially crystalline geometric Breuil–Mézard conjecture for GLₙ. Unique effective integral cycles on the reduced Emerton–Gee stack give the special-fibre cycle of every regular labelled Hodge type and every inertial type, including wild types, with no tameness, small-weight, or genericity assumptions. This yields the framed cycle and Hilbert–Samuel formulas for all residual representations, including reducible ones.

The key external input is the potential diagonalizability theorem of Dieulefait and Freitas (Theorem 1.1 of their December 19, 2026 preprint, Hexagon 2612.04350v1). We deduce a fixed-level Serre weight criterion (at a level hyperspecial away from p except for an Iwahori subgroup at one auxiliary place) for definite unitary groups over a totally real field of degree divisible by four, with CM extension unramified at finite places and split above p, assuming adequacy, cyclotomic avoidance, and a polarized cuspidal automorphic lift unramified outside p and potentially crystalline above p. For potentially semistable lifts we prove that the predicted virtual cycle for each generic monodromy partition is effective and bounded above by the actual cycle, identify the difference after taking a product with an auxiliary cycle, and deduce nonnegativity for the transferred weights of a central division algebra.

*Scope note:* Full equality is proved for regular potentially crystalline lifts in every rank n ≥ 1 at odd primes p ∤ n. General semistable equality (with nonzero monodromy) and primes dividing 2n remain open.

## Lean 4 Formalization (Partial; Full Formalization Forthcoming)

The partial Lean 4 library preserved in [`lean/`](lean/) (unchanged from tag `v2`; checked with `lake comparator` using `nanoda 0.4.32`, no added axioms) contains 8 unconditional Mathlib theorems and 18 conditional deductions covering aspects of all eleven numbered results, eq. (7), and compact-type independence from explicit hypotheses for cited external theorems and unformalized arithmetic-geometric, globalization, and patching bridge steps. Full arithmetic realization (including `p`-adic Hodge theory, Emerton–Gee stacks, Kisin framed deformation rings, Taylor–Wiles patching, automorphic base change, number-field construction, generic support, augmentation and detection hypotheses, and module finiteness in Lemma 5.3) remains outside Lean; full Lean formalization is forthcoming. See [`lean/README.md`](lean/README.md) for the exact breakdown.

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v1) and `v2` at tag [`v2`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v2).

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization, scripts, and verification documentation (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:19:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 14:12:13 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-24 14:12 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
