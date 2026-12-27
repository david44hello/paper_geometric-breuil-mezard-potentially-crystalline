# Geometric Breuil–Mézard Conjecture Proven in Every Dimension for Potentially Crystalline Lifts at Coprime Odd Primes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/WEUNJ.PXCZB  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25680276  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25434123

## Abstract

For every n >= 1, odd prime p not dividing n (that is, p not dividing 2n), and finite extension K/Q_p, we prove the potentially crystalline geometric Breuil–Mézard conjecture for GL_n. Unique effective integral cycles on the reduced Emerton–Gee stack give the special-fibre cycle of every regular labelled Hodge type and every inertial type, including wild types, with no tameness, small-weight, or genericity assumptions. This yields the framed cycle and Hilbert–Samuel formulas for all residual representations, including reducible ones. The key external input is the potential diagonalizability theorem of Dieulefait and Freitas (Theorem 1.1 of their December 19, 2026 preprint). We deduce a fixed-level Serre weight criterion (at a level hyperspecial away from p except for an Iwahori subgroup at one auxiliary place) for definite unitary groups over a totally real field of degree divisible by four, with CM extension unramified at finite places and split above p, assuming adequacy, cyclotomic avoidance, and a polarized cuspidal automorphic lift unramified outside p and potentially crystalline above p. For potentially semistable lifts we prove that the predicted virtual cycle for each generic monodromy partition is effective and bounded above by the actual cycle, identify the difference after taking a product with an auxiliary cycle, and deduce nonnegativity for the transferred weights of a central division algebra; general semistable equality remains open.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/main/lean

## Contents

- `paper/geometric_breuil_mezard_potentially_crystalline_v4.pdf`: the paper (v4, 14 pages).
- `paper/geometric_breuil_mezard_potentially_crystalline_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:19:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 14:12:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981442** (`2026-12-24 14:24:01 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:20:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
