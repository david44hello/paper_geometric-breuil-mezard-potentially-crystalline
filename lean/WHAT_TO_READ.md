# What to read: Geometric Breuil–Mézard in Lean 4

This guide summarizes the Lean 4 formalization of *Geometric Breuil–Mézard for GL_n in the potentially crystalline case*, what is proved unconditionally from Mathlib, what is proved conditionally from explicit inputs, and how the release is checked.

## Overview of the library

- `BreuilMezard/Defs/Weights.lean` — positive and negative cyclotomic Hodge–Tate normalizations (`htPos`, `negWeight`, `htNegTwisted`), coprime odd prime condition `CoprimeOddPrime p n`, multiplier sign `multiplierSign`, upper unitriangular integer matrices `IsUnitriangular`, and finite Kronecker tensor products `tensorMatrix`.
- `BreuilMezard/Defs/Cycles.lean` — formal integral cycles `Cycle Comp := Comp →₀ ℤ`, effectivity `Effective`, coefficientwise ordering `CycleLE`, external product `cycleProd`, auxiliary embedding `cycleEmbed`, Hilbert–Samuel linear extension `hsMult`, and lifting-ring relative dimension `cycleDim`.
- `BreuilMezard/Defs/AuxLocalization.lean` — avoiding eigenvalue tuples `AvoidingEigenvalues`, ordered Iwahori Hecke tuples `heckeTuple`, and coset exponent arithmetic `iwahoriCosetExpTwice`.
- `BreuilMezard/Defs/WeilDeligne.lean` — generalized eigenspace bound `genEigenspaceGcd`, Weil–Deligne `q`-strings `WDString`, purity `IsPureStrings`, string multiplicity and power ranks, Jordan partitions `IsPartition` / `powerRanks`, and specialization interface `PurePointData`.
- `BreuilMezard/Defs/Patching.lean` — explicit hypothesis structures for Sections 2–5 (`GlobalizationInput`, `PrescribedComponentInput`, `OrderedLocalizationInput`, `PatchingCycleInput`, `CrystallineBMData`, `UnitaryWeightData`, `MonodromyRankInput`, `MonodromyBoundData`, `DivisionAlgebraData`).
- `BreuilMezard/Paper/Statements.lean` — all 26 comparison targets matching `Challenge.lean`, `CLAIM_MAP.tsv`, and `comparator.json`.
- `BreuilMezard/Proofs/` — eight proof modules (`WeightsCycles`, `Crystalline`, `UnitaryWeights`, `AuxLocalization`, `WeilDeligne`, `Monodromy`, `NonVacuity`, `ComplexPurity`).

## What is proved unconditionally (8 comparison targets + supporting theorems)

These results depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and take no arithmetic-geometric or patching hypotheses:

1. **Section 1.1 (`BreuilMezard.ht_neg_twist_match`):** exact match `htNegTwisted lam i = htPos (negWeight lam) i.rev` for `ξ = -w_0 λ`, preservation of weak dominance and strict anti-monotonicity of positive Hodge–Tate numbers, and archimedean sign `multiplierSign n = -1`. (See also `rank_one_normalization_example` in `ComplexPurity.lean`.)
2. **Section 2 eigenvalue avoidance (`BreuilMezard.lemma_2_3_avoiding_eigenvalues`):** for any finite field `k_0` with `3n < |k_0|` and `q ∈ k_0^×`, `q ≠ 1`, there exist `n` pairwise distinct elements `δ_1, …, δ_n ∈ k_0^×` with `δ_i ≠ q δ_j` for all `i, j`.
3. **Section 2 Iwahori separation (`BreuilMezard.lemma_2_3_iwahori_separation`):** pairwise distinct eigenvalues `α_1, …, α_n ∈ F^×` yield `n!` pairwise distinct ordered Iwahori Hecke tuples `w ↦ (scale_j ∏_{i ≤ j} α_{w(i)})_j`, and the double-coset exponent identity `2 j(n - j) - j(n - j) + j(1 - n) = j(1 - j)` holds over `ℤ`.
4. **Section 3.1 cycle embedding (`BreuilMezard.cycleEmbed_injective_and_reflects_effective`):** for any effective nonzero auxiliary cycle `A_0`, the embedding `j(C) = C × A_0` is injective and reflects both effectivity (`Effective (j Z) ↔ Effective Z`) and coefficientwise inequalities (`CycleLE (j Z_1) (j Z_2) ↔ CycleLE Z_1 Z_2`).
5. **Section 3.3 unitriangular inversion (`BreuilMezard.unitriangular_integral_inverse`):** every upper unitriangular integer matrix `M` has determinant `1` and integral inverse `M.adjugate` over `ℤ`.
6. **Section 4 tensor unimodularity (`BreuilMezard.corollary_4_1_tensor_invertible`):** any finite Kronecker/tensor product `D = ⨂_{v ∈ V} d^{(v)}` of upper unitriangular integer matrices is invertible over `ℤ`.
7. **Section 5 generalized eigenspace rank bound (`BreuilMezard.lemma_5_2_rank_le_gcd`):** on any finite-dimensional `K`-vector space with `U N = q⁻¹ N U` where `U` splits over `S`, `rank(N^i) ≤ g_i(U)` for all `i ≥ 1`.
8. **Section 5 pure Weil–Deligne strings (`BreuilMezard.lemma_5_2_pure_strings_eq`):** for any pure family of Weil–Deligne `q`-strings with common logarithmic midpoint under an additive log-norm `v` with `v(q) > 0`, `rank(N^i) = g_i` for all `i ≥ 1`. (`pure_strings_complex_norm` specializes this to `K = ℂ` with `v(x) = log ‖x‖`.)

## What is proved from explicit inputs (18 comparison targets)

The remaining eighteen targets formalize conditional deductions associated with all 11 numbered results of the paper, together with eq. (7) (`section_3_3_any_mod_p`) and the public-version compact-type independence assertion (`section_5_compact_type_independence`), all from zero custom axioms (`PROVED GIVEN`). As detailed in [AUDIT_NOTES.md](AUDIT_NOTES.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv), the explicit inputs fall into two clearly separated classes:

- **Cited external results** (absent from Mathlib): Dieulefait–Freitas (19 December 2026 preprint, Theorem 1.1; prominent external input), Bellovin–Gee (Theorem 5.2.1), Kisin (Corollary 2.7.7, Theorems 2.5.5, 2.7.6, 3.3.4, 3.3.8), Gee–Herzig–Savitt (Example 3.3.3, Definition 3.3.4, Lemma 3.3.5; Conjecture 3.2.4 gives target context, not a cited premise), Emerton–Gee 2014 (Proposition 2.2.13, Lemma 2.2.14, Appendix A, §§5.1–5.5), Emerton–Gee 2023 (§§4.8, 8.1, 8.3, Theorems 6.4.4 and 6.6.3), CEGGPS (Lemma 2.5, Theorem 3.7, Lemmas 4.17–4.18, Corollary A.2), Labesse (Corollaire 5.3, Théorèmes 5.4 and 5.9), Caraiani (2012 Theorem 1.2, 2014 Theorem 1.1), Shotton (Theorem 3.7(1), Proposition 4.3, Theorem 6.20, Corollary 6.22), Pyvovarov (Lemma 5.1, Propositions 5.4–5.5), Allen (Lemma 1.1.3, Theorem 1.2.7), Dotto (Definition 3.4, Proposition 3.6, Lemma 5.1, Definition 5.2, Theorem 5.3), BLGGT (Theorem 2.1.1(2), Lemmas 2.2.2 and 2.2.4), BLGHT (Lemma 3.3), Dieulefait–Gee (Theorem 1), Thorne (Proposition 7.1), Taylor–Yoshida (Lemma 1.4).
- **Unformalized arithmetic-geometric and patching bridge steps of our own paper:**
  - Lemma 2.1 (`lemma_2_1_globalization`): proves propagation of all split-globalization properties through the two supplied quadratic base changes (`G = quadraticEnlarge (quadraticEnlarge initial)`), achieving `4 ∣ degFPlus` and `archimedeanSign = -1`; the number-field construction itself is outside Mathlib.
  - Lemma 2.2 (`lemma_2_2_prescribe`): combines the proved sign `multiplierSign n = -1` with Kisin zero-monodromy, Dieulefait–Freitas potential diagonalizability, and Bellovin–Gee Theorem 5.2.1.
  - Lemma 2.3 (`lemma_2_3_ordered_localization`): combines the unconditional eigenvalue-avoidance and Iwahori-separation theorems with the supplied `descent_and_localize` implication.
  - Proposition 3.1 (`proposition_3_1_patch`): derives `[M(T/ϖ)]_h = j([R^{crys}/ϖ]_d)` from specialization and product formulas given `full_support`.
  - Theorem 1.1(a)–(c) (`theorem_1_1_stack`, `theorem_1_1_framed`, `theorem_1_1_numerical`) and eq. (7) (`section_3_3_any_mod_p`): invert the unitriangular lift matrix `D` over `ℤ`, extract `Z_σ` and `C_σ(ρ̄)`, reflect effectivity and prove the framed identity via `j`, lift to the stack via the smooth finite-type point coefficient test, prove uniqueness, and apply Hilbert–Samuel linearity, taking `patching_identity` and effective patched weight cycles as explicit inputs.
  - Corollary 4.1 (`corollary_4_1_weights`): expands the product of local Breuil–Mézard sums, inverts the Kronecker product `D = ⨂_v d^{(v)}` over `ℤ` (valid even when `p ∣ n!`), proves `e_a = n! ∏_v μ_{a_v}`, and deduces the support equivalence, taking `global_patching_mult` and Nakayama nonvanishing as explicit inputs.
  - Lemma 5.2 (`lemma_5_2_pure_generic_monodromy`): applies the unconditional `lemma_5_2_pure_strings_eq` together with the semicontinuity squeeze, inertia-projector rank conservation, and partition uniqueness from power ranks + total dimension, taking `PurePointData` as explicit input.
  - Lemma 5.3 (`lemma_5_3_ranks`): genuinely invokes `lemma_5_2_pure_generic_monodromy` at the common augmentation point to deduce `rank_D M_P = H_{P, Q(D)}` on supported components and `0` off support; module finiteness of `M_P` on `B` is outside the formal Lean statement (not encoded in `MonodromyRankInput`).
  - Theorem 5.1(a)–(c) (`theorem_5_1_bound`, `theorem_5_1_vis`, `theorem_5_1_defect_and_equality`): inverts `H` over `ℤ` on supported components, proves eqs. (9), (10), (8), and the exact equality criterion, taking `patched_type_eq`, `ring_Q_eq`, and horizontal component positivity as explicit inputs.
  - Section 5 compact-type independence (`section_5_compact_type_independence`): proves `B_Q^(1) = B_Q^(2)` across two admissible compact-type families on the same geometric base given common augmentation-point support detection `hdet₁` / `hdet₂`, without identifying the compact types themselves.
  - Corollary 5.4 (`corollary_5_4_exists`) and Corollary 5.5(a)–(b) (`corollary_5_5_division_effective`, `corollary_5_5_division_bound`): deduce the automorphic existence test from Theorem 5.1(b) (given minimal-type support characterization `hmin`) and division-algebra effectivity and discrete-series upper bounds from Theorem 5.1(a) and Dotto's transfer identities.

## Verification

From `lean/`:

```bash
bash scripts/check.sh
```

This checks `FROZEN_STATEMENTS_SHA256SUMS`, scans all solution and probe files for banned constructs, verifies `Challenge.lean` contains exactly 26 `sorry` placeholders, builds `BreuilMezard`, `Challenge`, and `Solution`, and validates all 26 comparison targets and 53 supporting declarations against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Independent kernel comparison commands (from a copy with `.lake/packages` materialized):

```bash
lake comparator
lake comparator --paranoid
```

Verification runs recorded for this exact proof tree (Lean `v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; all `.lean` files and `comparator.json` byte-identical across the checked commit):
- Clean build from empty and `bash scripts/check.sh` (with empty `git status` afterward): PASS (`26` comparison targets and `53` supporting declarations depend only on `propext`, `Classical.choice`, `Quot.sound`).
- Native kernel replay over all 16 library and solution modules (`BreuilMezard.Defs.*`, `BreuilMezard.Proofs.*`, `BreuilMezard.Paper.Statements`, `BreuilMezard`, `Solution`): `leanchecker` (`12c38901`) PASS and `leanchecker --paranoid` (`ca74d1e9`) PASS. As standard in Lean `v4.35.0`, `unsafe`/`partial` compiler helpers are excluded by both native replay and export; safe proofs cannot depend on them.
- `lake comparator` (standard, minimal mode; `Challenge` imports `BreuilMezard.Defs.*` only; `comparator.json` selects bundled `nanoda_bin` `cbf13950`): PASS (Lean default kernel and bundled NanoDa accepted; `"Your solution is okay!"`).
- `lake comparator --paranoid` (minimal mode): PASS across all six export kernel checks (`Lean default kernel`, `Lean paranoid kernel`, `lean4lean` `baaec030` [18,975 declarations], `con-leche --verified` `23a32522` [18,978 declarations], `con-ron --verified` `60f4ca9f` [18,978 declarations], and bundled `nanoda_bin` `cbf13950`; `"Your solution is okay!"`).
- Separate standalone NanoDa `0.4.32` (`9b5b5be4`) comparator run (via `--config` overriding `external_kernels.nanoda` with `enable_nanoda` omitted): PASS (standalone NanoDa `0.4.32` and Lean default kernel accepted; `"Your solution is okay!"`). Bundled NanoDa and standalone NanoDa `0.4.32` are two runs of one implementation.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
