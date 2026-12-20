# Audit notes

This file records scope boundaries, normalization notes, and proof-route details for the Lean 4 formalization of *Geometric Breuil–Mézard for GL_n in the potentially crystalline case* (Lean v4.35.0, zero custom axioms; all 26 comparison targets and 53 supporting declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`).

## Scope and prime restriction

- The main theorem resolves the **regular potentially crystalline** geometric Breuil–Mézard conjecture for `GL_n` over any finite extension `K / ℚ_p` with `n ≥ 1` and odd prime `p ∤ n` (equivalently `p ∤ 2n`, formalized as `CoprimeOddPrime p n`).
- No general potentially semistable equality is claimed; Section 5 establishes two-sided bounds, supported/unsupported auxiliary cycle decompositions, an existence criterion, and division-algebra transfer bounds.
- Abstract monodromy cycle identities in Section 5 (`theorem_5_1_*`, `section_5_compact_type_independence`, `corollary_5_4_exists`, `corollary_5_5_*`) are prime-independent algebra on supplied patching data, while the paper's arithmetic application retains `p ∤ 2n`.
- In Theorem 1.1, the paper constructs the patching setup for one finite list of algebraic lifts and one further type `(λ, τ)` at a time, with the common unitriangular basis fixing the cycles independently of the globalization; no simultaneous construction over a single finite coefficient field for all types is claimed.

## Separation of inputs

Because Mathlib does not yet contain `p`-adic Hodge theory, Emerton–Gee stacks, Kisin deformation rings, Taylor–Wiles patching, or automorphic base change / definite unitary descent, the 18 conditional targets (`PROVED GIVEN`) take structured explicit hypotheses separating two kinds of inputs:

1. **Cited external theorems:**
   - Dieulefait–Freitas (19 December 2026 preprint, Hexagon `2612.04350v1`, Theorem 1.1: potential diagonalizability of potentially crystalline representations).
   - Bellovin–Gee (Theorem 5.2.1), Kisin (Corollary 2.7.7, Theorems 2.5.5, 2.7.6, 3.3.4, 3.3.8), Gee–Herzig–Savitt (Example 3.3.3, Definition 3.3.4, Lemma 3.3.5; Conjecture 3.2.4 provides target context, not a premise), Emerton–Gee 2014 (Proposition 2.2.13, Lemma 2.2.14, Appendix A, §§5.1–5.5), Emerton–Gee 2023 (§§4.8, 8.1, 8.3, Theorem 6.4.4, Theorem 6.6.3), CEGGPS (Lemma 2.5, Theorem 3.7, Lemmas 4.17–4.18, Corollary A.2), Labesse (Corollaire 5.3, Théorèmes 5.4 and 5.9), Caraiani (2012 Theorem 1.2, 2014 Theorem 1.1), Shotton (Theorem 3.7(1), Proposition 4.3, Theorem 6.20, Corollary 6.22), Pyvovarov (Lemma 5.1, Propositions 5.4–5.5), Allen (Lemma 1.1.3, Theorem 1.2.7), Dotto (Definition 3.4, Proposition 3.6, Lemma 5.1, Definition 5.2, Theorem 5.3), BLGGT (Theorem 2.1.1(2), Lemmas 2.2.2 and 2.2.4), BLGHT (Lemma 3.3), Dieulefait–Gee (Theorem 1), Thorne (Proposition 7.1), Taylor–Yoshida (Lemma 1.4).
2. **Unformalized arithmetic-geometric and patching bridge steps of the paper itself:**
   - `full_support` in `PatchingCycleInput` (Proposition 3.1),
   - `patching_identity` and `patchedWtCycle_eff` in `CrystallineBMData` (Theorem 1.1),
   - initial number-field globalization and quadratic base-change step in `GlobalizationInput` (Lemma 2.1 proves propagation through two quadratic base changes to achieve `4 ∣ [F^+ : ℚ]` together with `μ(c_v) = -1`, rather than constructing the number fields in Lean),
   - `descent_and_localize` in `OrderedLocalizationInput` (Lemma 2.3),
   - `global_patching_mult` and Nakayama nonvanishing in `UnitaryWeightData` (Corollary 4.1),
   - `patched_type_eq`, `ring_Q_eq`, and horizontal component cycle positivity in `MonodromyBoundData` (Theorem 5.1),
   - common augmentation-point support detection `hdet₁` / `hdet₂` in `section_5_compact_type_independence` and minimal-type support characterization `hmin` in `corollary_5_4_exists`,
   - `augmentation_point` in `MonodromyRankInput` (Lemma 5.3 formalizes only the generic rank formula via Lemma 5.2; module finiteness of `M_P` on `B` is outside the Lean statement and is not encoded as a field of `MonodromyRankInput`),
   - inertia-projector rank splitting and pure-string realization at `x` in `PurePointData` (Lemma 5.2).

## Formalization details

- **Lemma 5.2 (`lemma_5_2_rank_le_gcd` and `lemma_5_2_pure_strings_eq`):** The linear-algebra rank bound `rank(N^i) ≤ g_i(U)` is proved unconditionally in arbitrary characteristic over any finite-dimensional `K`-vector space where `U` splits over `S`, using finite-sum dimension subadditivity and the generalized-eigenspace shift. The pure-string equality `rank(N^i) = g_i` is proved unconditionally for any additive log-norm `v : Kˣ → ℝ` with `v(q) > 0` via the nested-interval criterion `|v(α) - w/2| ≤ ((len - 1)/2) v(q)`, and specialized to `K = ℂ` with `v(x) = log ‖x‖` in `pure_strings_complex_norm`.
- **Lemma 2.3 (`lemma_2_3_avoiding_eigenvalues` and `lemma_2_3_iwahori_separation`):** Both the finite-field pigeonhole bound (`|k_0| > 3n` excludes at most `3` forbidden elements per previously chosen entry) and the injectivity of the `n!` ordered Iwahori Hecke tuples via successive ratios (plus the coset exponent identity) are proved unconditionally in Mathlib.
- **Section 5 compact-type independence (`section_5_compact_type_independence`):** Formalizes the public-version statement that `B_Q` is independent of which admissible family of compact types is used (keeping Shotton's and Dotto's / Schneider–Zink's compact-type constructions distinct without identifying the compact types themselves).
- **Non-vacuity:** `BreuilMezard/Proofs/NonVacuity.lean` exhibits explicit concrete inhabitants for all 10 interface structures (`GlobalizationInput`, `PrescribedComponentInput`, `OrderedLocalizationInput`, `PatchingCycleInput`, `CrystallineBMData`, `UnitaryWeightData`, `PurePointData`, `MonodromyRankInput`, `MonodromyBoundData`, `DivisionAlgebraData`). These one-index witnesses certify logical consistency of the formal interfaces and make no claim of arithmetic realization.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
