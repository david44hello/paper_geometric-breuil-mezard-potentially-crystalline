-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Sort

/-!
# Weil–Deligne monodromy, generalized eigenspace bounds, and pure strings

Definitions for Lemma 5.2: generalized eigenspace multiplicity counts `g_i(U)`,
pure Weil–Deligne `q`-strings with common logarithmic midpoint, Jordan block
partitions via power ranks, and the specialization data at a pure point.
-/

@[expose] public section

namespace BreuilMezard

/-- The upper bound `g_i(U) = ∑_{α ∈ S} min(dim V_α, dim V_{q^{-i} α})`
on `rank(N^i)` for `U N = q^{-1} N U`. -/
noncomputable def genEigenspaceGcd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (U : Module.End K V) (q : Kˣ) (S : Finset K) (i : ℕ) : ℕ :=
  ∑ α ∈ S, min (Module.finrank K (U.maxGenEigenspace α))
    (Module.finrank K (U.maxGenEigenspace (((q⁻¹ : Kˣ) : K) ^ i * α)))

/-- A single Weil–Deligne `q`-string of eigenvalues `head, q⁻¹ head, …, q^{-(len-1)} head`. -/
structure WDString (K : Type*) [Field K] where
  head : Kˣ
  len : ℕ
  len_pos : 0 < len

/-- Membership of an eigenvalue `α` in a Weil–Deligne `q`-string. -/
abbrev stringContains {K : Type*} [Field K] (q : Kˣ) (s : WDString K) (α : Kˣ) : Prop :=
  ∃ k ∈ Finset.range s.len, (q⁻¹ : Kˣ) ^ k * s.head = α

/-- Purity of a finite family of Weil–Deligne `q`-strings with respect to an
additive log-norm `v : Kˣ → ℝ`: every string has the same endpoint sum
`v(head) + v(tail) = 2 v(head) - (len - 1) v(q) = w`. -/
def IsPureStrings {K : Type*} [Field K] {m : ℕ} (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ)
    (strings : Fin m → WDString K) : Prop :=
  (∀ x y : Kˣ, v (x * y) = v x + v y) ∧
  0 < v q ∧
  ∀ t : Fin m, 2 * v (strings t).head - (((strings t).len - 1 : ℕ) : ℝ) * v q = w

/-- Eigenvalue multiplicity of `α` across a finite family of `q`-strings. -/
def stringMult {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (q : Kˣ)
    (strings : Fin m → WDString K) (α : Kˣ) : ℕ :=
  (Finset.univ.filter fun t : Fin m => stringContains q (strings t) α).card

/-- Rank of `N^i` on a direct sum of `q`-strings: `∑_t (len_t - i)`. -/
def stringRankPow {K : Type*} [Field K] {m : ℕ}
    (strings : Fin m → WDString K) (i : ℕ) : ℕ :=
  ∑ t : Fin m, ((strings t).len - i)

/-- The gcd-degree `g_i = ∑_{α ∈ S} min(m_α, m_{q^{-i} α})` for a family of `q`-strings. -/
def stringGcdDeg {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (q : Kˣ)
    (strings : Fin m → WDString K) (S : Finset Kˣ) (i : ℕ) : ℕ :=
  ∑ α ∈ S, min (stringMult q strings α) (stringMult q strings ((q⁻¹ : Kˣ) ^ i * α))

/-- Rank of `N^i` determined by a Jordan block partition `P`. -/
def powerRanks (P : List ℕ) (i : ℕ) : ℕ :=
  (P.map (fun b => b - i)).sum

/-- A valid Jordan block partition: weakly decreasing list of positive integers. -/
def IsPartition (P : List ℕ) : Prop :=
  P.Pairwise (· ≥ ·) ∧ ∀ b ∈ P, 0 < b

/-- Specialization data at a pure Weil–Deligne point `x` on a component with
generic point `η`, recording Kisin's universal filtered module semicontinuity,
inertia-projector splitting, and the pure string decomposition at `x`. -/
structure PurePointData (K : Type*) [Field K] [DecidableEq K]
    (Inert : Type*) [Fintype Inert] where
  q : Kˣ
  v : Kˣ → ℝ
  w : ℝ
  m : ℕ
  strings : Fin m → WDString K
  S : Finset Kˣ
  pure : IsPureStrings q v w strings
  support_covers : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
    (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S
  dimInert : Inert → ℕ
  dimInert_pos : ∀ τ, 0 < dimInert τ
  Q_x : Inert → List ℕ
  Q_eta : Inert → List ℕ
  part_x : ∀ τ, IsPartition (Q_x τ)
  part_eta : ∀ τ, IsPartition (Q_eta τ)
  /-- Fixed inertial type fixes the multiplicity space dimension on each summand. -/
  mult_dim_eq : ∀ τ, (Q_x τ).sum = (Q_eta τ).sum
  rankX : ℕ → ℕ
  rankEta : ℕ → ℕ
  gcdX : ℕ → ℕ
  gcdEta : ℕ → ℕ
  /-- Inertia projectors split the total `N^i` ranks into sums over irreducible constituents. -/
  split_x : ∀ i, rankX i = ∑ τ : Inert, dimInert τ * powerRanks (Q_x τ) i
  split_eta : ∀ i, rankEta i = ∑ τ : Inert, dimInert τ * powerRanks (Q_eta τ) i
  /-- Semicontinuity on each inertia summand: rank can only drop at `x`. -/
  semicont_inert : ∀ i τ,
    dimInert τ * powerRanks (Q_x τ) i ≤ dimInert τ * powerRanks (Q_eta τ) i
  /-- Generic rank-gcd bound and Sylvester corank upper semicontinuity (`i ≥ 1`). -/
  rank_le_gcd_eta : ∀ i, 1 ≤ i → rankEta i ≤ gcdEta i
  gcd_semicont : ∀ i, 1 ≤ i → gcdEta i ≤ gcdX i
  /-- Frobenius semisimplification at the pure point `x` realizes `rankX` and `gcdX`
  via the pure Weil–Deligne `q`-strings. -/
  pure_realizes_rank : ∀ i, 1 ≤ i → rankX i = stringRankPow strings i
  pure_realizes_gcd : ∀ i, 1 ≤ i → gcdX i = stringGcdDeg q strings S i

end BreuilMezard
