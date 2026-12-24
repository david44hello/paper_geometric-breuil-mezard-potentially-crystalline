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

## Lean 4 Verification (Partial)

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_geometric-breuil-mezard-potentially-crystalline/

Theorem numbers as in version 2 of the paper (identical in version 3).

Lean 4 source: https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/main/lean

The Lean 4 library in [`lean/`](lean/) (Lean `v4.35.0`, Mathlib `v4.35.0`, no added axioms; checked with `lake comparator` using `nanoda 0.4.32`) contains **15 unconditional Mathlib theorems** and **18 conditional deductions** (33 compared statements + 18 supporting declarations = 51 total) covering Theorem 1.1, Lemmas 2.1–2.3, Proposition 3.1, Corollary 4.1, Theorem 5.1, Lemmas 5.2–5.3, Corollaries 5.4–5.5, Section 1.1 Hodge–Tate normalization arithmetic, Section 3.1 cycle embedding, Section 3.3 eq. (7), and Section 5 compact-type independence.

**What is not yet formalized in Lean:** Mathlib does not yet formalize `p`-adic Hodge theory, Emerton–Gee stacks, Kisin framed lifting rings, Taylor–Wiles patching, or automorphic base change and definite unitary descent. Accordingly, the 20 cited external literature results (Emerton–Gee, Gee–Herzig–Savitt, CEGGPS, Dieulefait–Gee, Bellovin–Gee, Dieulefait–Freitas, BLGGT/BLGHT, Caraiani, Kisin, Labesse, Emerton–Gee–Herzig, Thorne, Shotton, Pyvovarov, Allen, Taylor–Yoshida, and Dotto) and the **10 paper-own realization and bridging steps** below are not formalized in Lean, and not custom Lean axioms; they are passed as theorem inputs via explicitly typed hypotheses in `BreuilMezard/Defs.lean`:

1. **Lemma 2.1 (`GlobalizationCitedInputs`):** Constructing the actual CM number field `F/F^+`, global `𝒢_n`-representation `r^0`, two disjoint totally real quadratic base changes split above `p` (via weak approximation), and polarized cuspidal automorphic seed instantiating `CMGlobalizationState` and `QuadraticBaseChangeStep`.
2. **Lemma 2.2 (`PrescribedComponentCitedInputs`):** Instantiating the actual local framed deformation spaces `Spec R_{ρ̄_v}^{□,λ,τ}[1/p]` and closed crystalline loci `crysLocus v`, with pure dimension and automorphic lift realization from Dieulefait–Freitas and Bellovin–Gee.
3. **Lemma 2.3 (`OrderedLocalizationCitedInputs`, `DescentAndIwahoriData`):** Identifying upper-right block matrices with actual Iwahori right cosets `I t_j I / I`, instantiating the Chebotarev auxiliary place `v_1`, Labesse trace identity, and `n!`-dimensional Iwahori invariants, and identifying the 1-dimensional characteristic-0 simultaneous eigenspace with a common residual Hecke localization.
4. **Proposition 3.1 (`PatchingCitedInputs`):** Wiring the prescribed global automorphic lifts of Lemmas 2.1–2.3 into finite-level patching data (`realized_at_level`) on actual local deformation rings `R_v`, and bridging the projective-limit homomorphism and König thread to an actual characteristic-0 augmentation point (`ceggps_aug_of_thread`), generic ranks, and `EG14` special-fibre specialization.
5. **Theorem 1.1 & §3.3 eq. (7) (`CrystallineBMCitedInputs`):** Instantiating the reduced Emerton–Gee stack cycles, framed lifting cycles, exact patched modules `M(σ)`, smooth framed pullback (`eg23_pullback_crys`, `eg23_smooth_atlas_point`), and Hilbert–Samuel component multiplicities.
6. **Corollary 4.1 (`UnitaryWeightCitedInputs`):** Instantiating the actual Noetherian char-`p` local ring `S_0 = S_∞/ϖ`, finite free patched graded pieces `M_∞^a`, augmentation quotient isomorphism `S(U, ⊠ σ_v^∨)_m ≃ M_∞^a / a M_∞^a`, local Theorem 1.1(c) multiplicities (`local_bm_formula`), and the full `n!`-dimensional Iwahori patching multiplicity identity (`eg14_patching_mult_of_irred`).
7. **Lemma 5.2 (`PurePointCitedInputs`):** Passing to a finite Galois extension `L/K` trivializing the inertial type and instantiating Kisin's universal filtered module at `x` and `η` with inertia-isotypic rank semicontinuity under specialization (`semicont_inert`).
8. **Lemma 5.3 (`MonodromyRankCitedInputs`):** Factoring the action on `M_P` through the reduced potentially semistable quotient `B` (`supp_contains_ann`, `supp_inj_Sinf`), and at every lying-over prime `y` above `augPrime` instantiating regularity/MCM freeness (`Allen` + `CEGGPS`), residue-fibre dimension `H_{P, Q(y)}` (`Pyvovarov` + `CEGGPS`), and purity (`Caraiani` / `Taylor–Yoshida`) (`at_lying_over_point`).
9. **Theorem 5.1, §5 compact-type independence & Corollary 5.4 (`MonodromyBoundCitedInputs`):** Instantiating the `EG14` special-fibre specializations of `M_P` and `R_Q` (`eg14_spec_MP`, `eg14_spec_RQ`) together with the correspondence between lying-over primes above `augPrime`, characteristic-0 augmentation points, and `M_P`-support (`lyingOver_gives_augPoint`, `augPoint_type_supp`).
10. **Corollary 5.5 (`DivisionAlgebraCitedInputs`):** Instantiating Dotto's discrete-series transfer `JL_p` (`dotto_thm_5_3`) and Teichmüller lifting of irreducible mod `p` division-algebra weights (`dotto_teichmuller_of_character`) into the Section 5 monodromy framework.

*(In addition, 3 small self-contained helper fields are currently bundled inside Lemmas 2.2 and 5.2: `exists_irred_comp` in `PrescribedComponentCitedInputs`, and `sylvester_gcd_semicont` and `frob_ss_rank` in `PurePointCitedInputs`. None of the 11 numbered results is proved unconditionally on concrete arithmetic objects.)*

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact breakdown.

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v1), `v2` at tag [`v2`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v2), and `v3` at tag [`v3`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v3).

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization, scripts, and verification documentation (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:19:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 14:12:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981442** (`2026-12-24 14:24:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
