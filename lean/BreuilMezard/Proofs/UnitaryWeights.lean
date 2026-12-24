-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import BreuilMezard.Proofs.WeightsCycles
public import BreuilMezard.Proofs.CommAlg
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Proofs for Section 4: Fixed-level Serre weights on a definite unitary group (Corollary 4.1)

Proves `corollary_4_1_weights_proof`:
1. Proves from scalar residual Frobenius (`q_red ≠ 1`) that no ratio of lifted
   Frobenius eigenvalues equals `q^{±1}`, establishing full `n!`-dim Iwahori invariants.
2. Expands `n! ∏_{v ∣ p} e(R_{v, b_v}/ϖ)` and inverts the Kronecker product `D = ⨂_v d^{(v)}`
   over `ℤ` (retaining `n!` in `ℤ`, valid even when `p ∣ n!`).
3. Applies Mathlib's Nakayama lemma (`nakayama_quotient_nontrivial_iff_proof`) to the
   finite free patched graded piece `M_∞^a` over `S_0 = S_∞/ϖ` to deduce
   `Nontrivial (d.AutoSpace a) ↔ ∀ v ∣ p, ρ̄_v ∈ Supp Z_{σ_v}`.
-/

@[expose] public section

namespace BreuilMezard

theorem corollary_4_1_weights_proof
    {V : Type*} [Fintype V] [DecidableEq V] {SerreAt : V → Type*}
    [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)]
    (d : UnitaryWeightCitedInputs V SerreAt) (a : ∀ v : V, SerreAt v) :
    (d.rankPiece a : ℤ) = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) ∧
    (Nontrivial (d.AutoSpace a) ↔ ∀ v : V, d.inLocalSupp v (a v)) := by
  -- Step 1: Scalar residual Frobenius + `q_red ≠ 1` rules out any ratio `q^{±1}`
  have hno_ratio : ∀ i j : Fin d.n, d.frobEigen i ≠ d.qLift * d.frobEigen j := by
    obtain ⟨lam0, hlam0, hsc⟩ := d.scalar_res_frob
    intro i j heq
    have hred := congrArg (fun u : d.OEˣ => d.redHom (u : d.OE)) heq
    simp only [Units.val_mul, map_mul, hsc i, hsc j] at hred
    have hmul : (1 : d.kE) * lam0 = d.redHom (d.qLift : d.OE) * lam0 := by
      rw [one_mul]; exact hred
    exact d.q_red_ne_one (mul_right_cancel₀ hlam0 hmul).symm
  -- Step 2: Invert the integer Kronecker product `D = ⨂_v d^{(v)}` retaining `n!` in `ℤ`
  obtain ⟨Dinv, _, hDinvL⟩ :=
    corollary_4_1_tensor_invertible_proof d.localD d.ghs_localD_unitriangular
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
      ∑ c : (∀ v, SerreAt v), tensorMatrix d.localD b c • (d.rankPiece c : ℤ) =
        ∑ c : (∀ v, SerreAt v),
          tensorMatrix d.localD b c • ((d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v)) := by
    intro b
    simp only [smul_eq_mul]
    rw [d.eg14_patching_mult_of_irred hno_ratio b, hRHS b]
  have hea : (d.rankPiece a : ℤ) = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) := by
    have h1 := inv_matrix_recover_smul (tensorMatrix d.localD) Dinv hDinvL
      (fun c => (d.rankPiece c : ℤ)) a
    have h2 := inv_matrix_recover_smul (tensorMatrix d.localD) Dinv hDinvL
      (fun c => (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (c v)) a
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hmul b]
  refine ⟨hea, ?_⟩
  -- Step 3: Nakayama on `M_∞^a` over local ring `S₀` links `Nontrivial (AutoSpace a)` to `0 < rankPiece a`
  have hauto_iff_piece : Nontrivial (d.AutoSpace a) ↔ Nontrivial (d.PatchedPiece a) := by
    rw [(d.eg14_aug_quotient_equiv a).toEquiv.nontrivial_congr]
    exact nakayama_quotient_nontrivial_iff_proof d.augIdeal d.augIdeal_le_max
  have hpiece_iff_pos : Nontrivial (d.PatchedPiece a) ↔ (0 : ℤ) < (d.rankPiece a : ℤ) := by
    rw [(d.piece_free_equiv a).toEquiv.nontrivial_congr]
    constructor
    · intro hnt
      by_contra hle
      have hr0 : d.rankPiece a = 0 := by omega
      have hsub : Subsingleton (Fin (d.rankPiece a) → d.S₀) := by
        rw [hr0]; infer_instance
      exact not_subsingleton _ hsub
    · intro hpos
      have hrpos : 0 < d.rankPiece a := by omega
      obtain ⟨x, y, hxy⟩ := exists_pair_ne d.S₀
      refine ⟨⟨fun _ => x, fun _ => y, fun heq => hxy (congr_fun heq ⟨0, hrpos⟩)⟩⟩
  rw [hauto_iff_piece, hpiece_iff_pos, hea]
  have hfac : (0 : ℤ) < (d.n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos d.n
  constructor
  · intro hpos v
    rw [← d.eg23_localMu_pos_iff]
    have hprod_pos : 0 < ∏ u : V, d.localMu u (a u) := pos_of_mul_pos_right hpos (le_of_lt hfac)
    have hle := d.localMu_nonneg v (a v)
    by_contra hnot
    have hzero : d.localMu v (a v) = 0 := by omega
    have hprod_zero : ∏ u : V, d.localMu u (a u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) hzero
    linarith
  · intro hsupp
    refine mul_pos hfac ?_
    exact Finset.prod_pos fun v _ => (d.eg23_localMu_pos_iff v (a v)).mpr (hsupp v)

end BreuilMezard
