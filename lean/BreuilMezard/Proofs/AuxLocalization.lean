-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.AuxLocalization
public import BreuilMezard.Defs.Patching
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 2 (Lemma 2.3): eigenvalue avoidance and Iwahori separation

Unconditional Mathlib proofs of:
- `lemma_2_3_avoiding_eigenvalues_proof`: finite-field pigeonhole selection of `n`
  nonzero elements with no ratio `q^{±1}` when `|k₀| > 3n`,
- `lemma_2_3_iwahori_separation_proof`: injectivity of the `n!` ordered Iwahori
  Hecke eigenvalue tuples via successive ratios, and the double-coset exponent identity,
- `lemma_2_3_ordered_localization_proof`: Lemma 2.3 combining avoidance, separation,
  and the explicit descent/Chebotarev input.
-/

@[expose] public section

namespace BreuilMezard

/-- Section 2 (Lemma 2.3 eigenvalue avoidance). In any finite field `k_0` of
cardinality `> 3n` with `q ∈ k_0^×`, `q ≠ 1`, there exist `n` pairwise distinct
nonzero elements with no ratio equal to `q^{±1}`. -/
theorem lemma_2_3_avoiding_eigenvalues_proof
    {k₀ : Type*} [Field k₀] [Fintype k₀]
    (n : ℕ) (q : k₀ˣ) (hq : q ≠ 1) (hcard : 3 * n < Fintype.card k₀) :
    ∃ δ : Fin n → k₀ˣ, AvoidingEigenvalues n q δ := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun a => a.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨δ, hinj, hratio⟩ := ih (by omega)
    let bad : Finset k₀ˣ :=
      Finset.univ.biUnion fun j : Fin n => ({δ j, q * δ j, q⁻¹ * δ j} : Finset k₀ˣ)
    have hbad_card : bad.card ≤ 3 * n := by
      calc
        bad.card ≤ ∑ j : Fin n, ({δ j, q * δ j, q⁻¹ * δ j} : Finset k₀ˣ).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin n, 3 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
        _ = 3 * n := by simp [Nat.mul_comm]
    have huniv_card : Fintype.card k₀ˣ = Fintype.card k₀ - 1 := Fintype.card_units k₀
    have hlt : bad.card < (Finset.univ : Finset k₀ˣ).card := by
      rw [Finset.card_univ, huniv_card]
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx_ne : ∀ j : Fin n, x ≠ δ j := by
      intro j h
      apply hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h]⟩
    have hx_ne_mul : ∀ j : Fin n, x ≠ q * δ j := by
      intro j h
      apply hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h]⟩
    have hx_ne_inv : ∀ j : Fin n, δ j ≠ q * x := by
      intro j h
      apply hx
      have h' : x = q⁻¹ * δ j := by rw [h, inv_mul_cancel_left]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [h']⟩
    refine ⟨Fin.snoc δ x, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases ?_ ?_ b
        · intro _; rfl
        · intro j hab
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hx_ne j hab).elim
      · intro i
        refine Fin.lastCases ?_ ?_ b
        · intro hab
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hx_ne i hab.symm).elim
        · intro j hab
          simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hinj hab)
    · intro a b
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases ?_ ?_ b
        · simp only [Fin.snoc_last]
          intro h
          apply hq
          exact mul_right_cancel (h.symm.trans (one_mul x).symm)
        · intro j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hx_ne_mul j
      · intro i
        refine Fin.lastCases ?_ ?_ b
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hx_ne_inv i
        · intro j
          simp only [Fin.snoc_castSucc]
          exact hratio i j

private lemma hecke_prefix_step {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → Fˣ) (w : Equiv.Perm (Fin n)) (jf : Fin n) :
    (∏ i : Fin n, if i.1 < jf.1 + 1 then α (w i) else 1) =
      (∏ i : Fin n, if i.1 < jf.1 then α (w i) else 1) * α (w jf) := by
  have hpoint :
      ∀ i : Fin n,
        (if i.1 < jf.1 + 1 then α (w i) else 1) =
          (if i.1 < jf.1 then α (w i) else 1) * (if i = jf then α (w i) else 1) := by
    intro i
    by_cases hlt : i.1 < jf.1
    · have hne : i ≠ jf := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hlt' : i.1 < jf.1 + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt', hne]
    · by_cases heq : i = jf
      · subst heq
        simp
      · have hgt : jf.1 < i.1 := by
          have : i.1 ≠ jf.1 := fun h => heq (Fin.ext h)
          omega
        have hnot : ¬ i.1 < jf.1 + 1 := by omega
        simp [hlt, heq, hnot]
  calc
    (∏ i : Fin n, if i.1 < jf.1 + 1 then α (w i) else 1)
        = ∏ i : Fin n,
            ((if i.1 < jf.1 then α (w i) else 1) * (if i = jf then α (w i) else 1)) := by
          refine Finset.prod_congr rfl fun i _ => hpoint i
    _ = (∏ i : Fin n, if i.1 < jf.1 then α (w i) else 1) *
          (∏ i : Fin n, if i = jf then α (w i) else 1) := Finset.prod_mul_distrib
    _ = (∏ i : Fin n, if i.1 < jf.1 then α (w i) else 1) * α (w jf) := by
          simp

/-- Section 2 (Lemma 2.3 Iwahori separation). Distinct eigenvalues yield `n!`
distinct ordered Iwahori Hecke eigenvalue tuples, and the coset exponent identity holds. -/
theorem lemma_2_3_iwahori_separation_proof
    {F : Type*} [Field F] {n : ℕ}
    (scale α : Fin n → Fˣ) (hα : Function.Injective α) :
    Function.Injective (heckeTuple scale α) ∧
    ∀ j : ℕ, iwahoriCosetExpTwice n j = (j : ℤ) * (1 - (j : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ h
    have hpref : ∀ k : ℕ, k ≤ n →
        (∏ i : Fin n, if i.1 < k then α (w₁ i) else 1) =
          (∏ i : Fin n, if i.1 < k then α (w₂ i) else 1) := by
      intro k hk
      cases k with
      | zero => simp
      | succ j =>
        let jf : Fin n := ⟨j, by omega⟩
        have hj := congr_fun h jf
        simp only [heckeTuple] at hj
        have hprod := mul_left_cancel hj
        have heq1 : (∏ i : Fin n, if i.1 < j + 1 then α (w₁ i) else 1) =
            (∏ i : Fin n, if i.1 ≤ jf.1 then α (w₁ i) else 1) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [jf]
        have heq2 : (∏ i : Fin n, if i.1 < j + 1 then α (w₂ i) else 1) =
            (∏ i : Fin n, if i.1 ≤ jf.1 then α (w₂ i) else 1) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [jf]
        rw [heq1, heq2]
        exact hprod
    ext jf
    have hstep := hpref (jf.1 + 1) (Nat.succ_le_of_lt jf.2)
    rw [hecke_prefix_step α w₁ jf, hecke_prefix_step α w₂ jf,
      hpref jf.1 (Nat.le_of_lt jf.2)] at hstep
    exact congrArg Fin.val (hα (mul_left_cancel hstep))
  · intro j
    simp only [iwahoriCosetExpTwice]
    ring

/-- Lemma 2.3. Single ordered auxiliary localization at `v_1 ∤ p` realizing every
prescribed component tuple with characteristic-zero dimension one. -/
theorem lemma_2_3_ordered_localization_proof
    {p n : ℕ} {k₀ : Type*} [Field k₀] [Fintype k₀] {Tuple : Type*}
    (inp : OrderedLocalizationInput p n k₀ Tuple) :
    ∃ (δ : Fin n → k₀ˣ) (w₀ : Equiv.Perm (Fin n)),
      AvoidingEigenvalues n inp.q δ ∧
      Function.Injective (heckeTuple inp.scale δ) ∧
      ∀ t : Tuple, inp.goodLocalization δ w₀ t := by
  obtain ⟨δ, hδ⟩ := lemma_2_3_avoiding_eigenvalues_proof n inp.q inp.q_ne_one inp.card_k0_gt
  have hsep : Function.Injective (heckeTuple inp.scale δ) :=
    (lemma_2_3_iwahori_separation_proof inp.scale δ hδ.1).1
  obtain ⟨w₀, hw₀⟩ := inp.descent_and_localize δ hδ hsep
  exact ⟨δ, w₀, hδ, hsep, hw₀⟩

end BreuilMezard
