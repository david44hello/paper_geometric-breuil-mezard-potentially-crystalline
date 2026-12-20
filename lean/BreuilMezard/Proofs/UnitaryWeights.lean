-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Patching
public import BreuilMezard.Proofs.WeightsCycles
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Proofs for Section 4: Fixed-level Serre weights on a definite unitary group

Proves Corollary 4.1 (`corollary_4_1_weights_proof`):
1. Expands `n! ∏_{v ∣ p} e(R_{v, b_v}/ϖ)` using local Theorem 1.1(c) and `Fintype.prod_sum`
   into `∑_a D_{b, a} (n! ∏_v μ_{a_v}(ρ̄_v))`.
2. Inverts the Kronecker product `D = ⨂_v d^{(v)}` over `ℤ` (valid even when `p ∣ n!`)
   to prove `e_a = n! ∏_v μ_{a_v}(ρ̄_v)`.
3. Deduces `S(U, ⊠ σ_v^∨)_m ≠ 0 ↔ ∀ v ∣ p, ρ̄_v ∈ Supp Z_{σ_v}`.
-/

@[expose] public section

namespace BreuilMezard

theorem corollary_4_1_weights_proof
    {V : Type*} [Fintype V] [DecidableEq V] {SerreAt : V → Type*}
    [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)]
    (d : UnitaryWeightData V SerreAt) (a : ∀ v : V, SerreAt v) :
    d.patchedE a = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) ∧
    (d.spaceNonzero a ↔ ∀ v : V, d.inLocalSupp v (a v)) := by
  obtain ⟨Dinv, _, hDinvL⟩ :=
    corollary_4_1_tensor_invertible_proof d.localD d.localD_unitriangular
  have hRHS : ∀ b : (∀ v, SerreAt v),
      (d.n.factorial : ℤ) * ∏ v : V, d.localRingE v (b v) =
        ∑ c : (∀ v, SerreAt v),
          tensorMatrix d.localD b c * ((d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v)) := by
    intro b
    simp_rw [d.local_bm_formula]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib]
    change (d.n.factorial : ℤ) * (tensorMatrix d.localD b c * ∏ v : V, d.localMu v (c v)) =
      tensorMatrix d.localD b c * ((d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v))
    ring
  have hmul : ∀ b : (∀ v, SerreAt v),
      ∑ c : (∀ v, SerreAt v), tensorMatrix d.localD b c • d.patchedE c =
        ∑ c : (∀ v, SerreAt v),
          tensorMatrix d.localD b c • ((d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v)) := by
    intro b
    simp only [smul_eq_mul]
    rw [d.global_patching_mult b, hRHS b]
  have hea : d.patchedE a = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) := by
    have h1 := inv_matrix_recover_smul (tensorMatrix d.localD) Dinv hDinvL d.patchedE a
    have h2 := inv_matrix_recover_smul (tensorMatrix d.localD) Dinv hDinvL
      (fun c => (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v)) a
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hmul b]
  refine ⟨hea, ?_⟩
  rw [d.spaceNonzero_iff, hea]
  have hfac : (0 : ℤ) < (d.n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos d.n
  constructor
  · intro hpos v
    rw [← d.localMu_pos_iff]
    have hprod_pos : 0 < ∏ u : V, d.localMu u (a u) := pos_of_mul_pos_right hpos (le_of_lt hfac)
    have hle := d.localMu_nonneg v (a v)
    by_contra hnot
    have hzero : d.localMu v (a v) = 0 := by omega
    have hprod_zero : ∏ u : V, d.localMu u (a u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) hzero
    linarith
  · intro hsupp
    refine mul_pos hfac ?_
    exact Finset.prod_pos fun v _ => (d.localMu_pos_iff v (a v)).mpr (hsupp v)

end BreuilMezard
