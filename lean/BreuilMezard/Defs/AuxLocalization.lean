-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Auxiliary localization: eigenvalue avoidance and Iwahori Hecke separation

Definitions for Lemma 2.3: distinct residual Frobenius eigenvalues with no
ratio `q^{±1}` in a finite field `k₀` of cardinality `> 3n`, and the `n!`
ordered Iwahori Hecke eigenvalue tuples `q^{j(1-j)/2} ∏_{i ≤ j} α_{w(i)}`.
-/

@[expose] public section

namespace BreuilMezard

/-- A tuple of `n` nonzero elements `δ_1, …, δ_n ∈ k₀ˣ` that are pairwise
distinct and satisfy `δ_i ≠ q · δ_j` for all `i, j` (no ratio `q^{±1}`). -/
def AvoidingEigenvalues {k₀ : Type*} [Field k₀] (n : ℕ) (q : k₀ˣ)
    (δ : Fin n → k₀ˣ) : Prop :=
  Function.Injective δ ∧ ∀ i j : Fin n, δ i ≠ q * δ j

/-- The `j`-th Iwahori Hecke eigenvalue (for 0-based `j : Fin n`, corresponding
to `1 ≤ j + 1 ≤ n`) attached to permutation `w` and eigenvalues `α`, with
fixed nonzero scaling factors `scale j = q^{(j+1)(-j)/2}`. -/
def heckeTuple {F : Type*} [Field F] {n : ℕ}
    (scale : Fin n → Fˣ) (α : Fin n → Fˣ) (w : Equiv.Perm (Fin n))
    (j : Fin n) : Fˣ :=
  scale j * ∏ i : Fin n, if i.1 ≤ j.1 then α (w i) else 1

/-- Twice the exponent of `q` in the Iwahori double-coset Hecke calculation:
`2 · j(n - j) - j(n - j) + j(1 - n) = j(1 - j)`. -/
def iwahoriCosetExpTwice (n j : ℕ) : ℤ :=
  2 * ((j : ℤ) * ((n : ℤ) - (j : ℤ))) - (j : ℤ) * ((n : ℤ) - (j : ℤ)) +
    (j : ℤ) * (1 - (n : ℤ))

end BreuilMezard
