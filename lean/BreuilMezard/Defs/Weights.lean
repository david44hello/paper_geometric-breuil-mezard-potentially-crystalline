-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Hodge–Tate conventions, Serre weights, and unitriangular integer matrices

Definitions for Section 1.1 (positive and negative cyclotomic normalizations),
Section 2 (multiplier sign and prime condition), and Sections 3.3, 4, and 5
(unitriangular integer matrices and finite Kronecker tensor products).
-/

@[expose] public section

namespace BreuilMezard

/-- Prime and rank hypothesis `n ≥ 1`, `p` prime, `p ∤ 2n`. -/
def CoprimeOddPrime (p n : ℕ) : Prop :=
  Nat.Prime p ∧ 1 ≤ n ∧ ¬ (p ∣ 2 * n)

/-- Labelled Hodge–Tate numbers `λ_i + n - i` (with 0-based index `i : Fin n`,
so `i_1 = i + 1` gives `λ_i + n - 1 - i`) in the positive cyclotomic convention
`HT(ε) = +1`. -/
def htPos {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  lam i + (n : ℤ) - 1 - (i.1 : ℤ)

/-- Highest weight `ξ = -w_0 λ` in the negative cyclotomic convention for `s = ρ(1 - n)`. -/
def negWeight {n : ℕ} (lam : Fin n → ℤ) (j : Fin n) : ℤ :=
  -lam j.rev

/-- Labelled Hodge–Tate numbers of `s = ρ(1 - n)` in the negative cyclotomic
convention `HT(ε) = -1`: `-λ_i + i - 1` (0-based: `-λ_i + i`). -/
def htNegTwisted {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  -htPos lam i + ((n : ℤ) - 1)

/-- Archimedean sign of the multiplier `μ = ε^{1-n} δ^n` at complex conjugation `c_v`. -/
def multiplierSign (n : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (1 - (n : ℤ)) * (-1 : ℤˣ) ^ (n : ℤ)

/-- Upper unitriangular integer matrix with respect to a linear order on a finite index set. -/
def IsUnitriangular {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Matrix ι ι ℤ) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0)

/-- Finite tensor (Kronecker) product of integer matrices indexed by places `v : V`. -/
def tensorMatrix {V : Type*} [Fintype V] {ι : V → Type*}
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) : Matrix (∀ v, ι v) (∀ v, ι v) ℤ :=
  fun b a => ∏ v : V, d v (b v) (a v)

/-- Unimodularity (invertibility over `ℤ`) of a square integer matrix. -/
def IsIntInvertible {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop :=
  ∃ N : Matrix ι ι ℤ, M * N = 1 ∧ N * M = 1

end BreuilMezard
