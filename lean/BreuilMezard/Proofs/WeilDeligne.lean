-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import BreuilMezard.Proofs.LinearAlg
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 5 (Lemma 5.2): Weil–Deligne purity and generic monodromy

Unconditional Mathlib proofs of:
- `lemma_5_2_rank_le_gcd_proof`: generalized eigenspace shift under `U N = q⁻¹ N U`
  giving `rank(N^i) ≤ g_i(U)`,
- `lemma_5_2_pure_strings_eq_proof`: nested-interval purity equality
  `stringRankPow strings i = stringGcdDeg q strings S i` for pure `q`-strings,
- `lemma_5_2_pure_generic_monodromy_proof`: combines `inertia_projector_rank_split_proof`,
  `lemma_5_2_rank_le_gcd_proof` at the generic point `η`, `lemma_5_2_pure_strings_eq_proof`
  at the pure point `x`, semicontinuity squeeze, and partition uniqueness from power ranks.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Part 1: Generalized eigenspace shift and `rank(N^i) ≤ g_i(U)` -/

private lemma shift_sub_id_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U N : Module.End K V) (c : K)
    (hcomm : U ∘ₗ N = c • (N ∘ₗ U)) (α : K) :
    ∀ (k : ℕ) (v : V),
      ((U - (c * α) • (1 : Module.End K V)) ^ k) (N v) =
        c ^ k • N (((U - α • (1 : Module.End K V)) ^ k) v) := by
  have h1 : ∀ w : V,
      (U - (c * α) • (1 : Module.End K V)) (N w) =
        c • N ((U - α • (1 : Module.End K V)) w) := by
    intro w
    have hUN : U (N w) = c • N (U w) := by
      have := LinearMap.congr_fun hcomm w
      simpa [LinearMap.comp_apply, LinearMap.smul_apply] using this
    simp [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hUN, map_sub, map_smul, smul_sub, mul_smul]
  intro k
  induction k with
  | zero =>
    intro v
    simp [Module.End.one_apply]
  | succ k ih =>
    intro v
    calc
      ((U - (c * α) • (1 : Module.End K V)) ^ (k + 1)) (N v)
          = (U - (c * α) • (1 : Module.End K V))
              (((U - (c * α) • (1 : Module.End K V)) ^ k) (N v)) := by
            rw [pow_succ', Module.End.mul_apply]
      _ = (U - (c * α) • (1 : Module.End K V))
            (c ^ k • N (((U - α • (1 : Module.End K V)) ^ k) v)) := by
            rw [ih v]
      _ = c ^ k • (U - (c * α) • (1 : Module.End K V))
            (N (((U - α • (1 : Module.End K V)) ^ k) v)) := map_smul _ _ _
      _ = c ^ k • (c • N ((U - α • (1 : Module.End K V))
            (((U - α • (1 : Module.End K V)) ^ k) v))) := by
            rw [h1]
      _ = c ^ (k + 1) • N (((U - α • (1 : Module.End K V)) ^ (k + 1)) v) := by
            rw [smul_smul, ← pow_succ, pow_succ' (U - α • (1 : Module.End K V)) k,
              Module.End.mul_apply]

private lemma mem_maxGenEigenspace_map_N {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U N : Module.End K V) (c : K)
    (hcomm : U ∘ₗ N = c • (N ∘ₗ U)) (α : K) (v : V)
    (hv : v ∈ U.maxGenEigenspace α) :
    N v ∈ U.maxGenEigenspace (c * α) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have h := shift_sub_id_pow U N c hcomm α k v
  rw [hk, map_zero, smul_zero] at h
  exact h

private lemma mem_maxGenEigenspace_map_N_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U N : Module.End K V) (c : K)
    (hcomm : U ∘ₗ N = c • (N ∘ₗ U)) :
    ∀ (i : ℕ) (α : K) (v : V),
      v ∈ U.maxGenEigenspace α →
      (N ^ i) v ∈ U.maxGenEigenspace (c ^ i * α) := by
  intro i
  induction i with
  | zero =>
    intro α v hv
    simpa [Module.End.one_apply] using hv
  | succ i ih =>
    intro α v hv
    rw [pow_succ' N i, Module.End.mul_apply]
    have h1 := mem_maxGenEigenspace_map_N U N c hcomm (c ^ i * α) ((N ^ i) v) (ih α v hv)
    have hmul : c * (c ^ i * α) = c ^ (i + 1) * α := by ring
    rwa [hmul] at h1

private lemma finrank_biSup_le_sum {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [DecidableEq ι]
    (S : Finset ι) (P : ι → Submodule K V) :
    Module.finrank K (↥(⨆ a ∈ S, P a : Submodule K V)) ≤
      ∑ a ∈ S, Module.finrank K (P a) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsup : (⨆ x ∈ insert a s, P x : Submodule K V) = P a ⊔ (⨆ x ∈ s, P x) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    rw [hsup, Finset.sum_insert ha]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (P a) (⨆ x ∈ s, P x)
    omega

/-- Section 5 (Lemma 5.2 linear-algebra bound). For `U N = q^{-1} N U` on a
finite-dimensional space where `U` splits over `S`, `rank(N^i) ≤ g_i(U)`. -/
theorem lemma_5_2_rank_le_gcd_proof
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U N : Module.End K V) (q : Kˣ) (S : Finset K)
    (hcomm : U ∘ₗ N = ((q⁻¹ : Kˣ) : K) • (N ∘ₗ U))
    (hsplit : (⨆ α ∈ S, U.maxGenEigenspace α) = ⊤)
    (i : ℕ) (_hi : 1 ≤ i) :
    Module.finrank K (LinearMap.range (N ^ i)) ≤ genEigenspaceGcd U q S i := by
  classical
  let c : K := ((q⁻¹ : Kˣ) : K)
  have hrange : LinearMap.range (N ^ i) = ⨆ α ∈ S, (U.maxGenEigenspace α).map (N ^ i) := by
    rw [← Submodule.map_top, ← hsplit]
    simp only [Submodule.map_iSup]
  rw [hrange]
  refine le_trans (finrank_biSup_le_sum S fun α => (U.maxGenEigenspace α).map (N ^ i)) ?_
  unfold genEigenspaceGcd
  refine Finset.sum_le_sum fun α _ => ?_
  refine le_min ?_ ?_
  · exact Submodule.finrank_map_le (N ^ i) (U.maxGenEigenspace α)
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_maxGenEigenspace_map_N_pow U N c hcomm i α v hv

/-! ### Part 2: Nested-interval purity equality for Weil–Deligne `q`-strings -/

private lemma log_val_one {K : Type*} [Field K] (v : Kˣ → ℝ)
    (hadd : ∀ x y : Kˣ, v (x * y) = v x + v y) :
    v 1 = 0 := by
  have h := hadd 1 1
  simp only [mul_one] at h
  linarith

private lemma log_val_inv {K : Type*} [Field K] (v : Kˣ → ℝ)
    (hadd : ∀ x y : Kˣ, v (x * y) = v x + v y) (x : Kˣ) :
    v x⁻¹ = -v x := by
  have h := hadd x⁻¹ x
  rw [inv_mul_cancel, log_val_one v hadd] at h
  linarith

private lemma log_val_inv_pow {K : Type*} [Field K] (v : Kˣ → ℝ)
    (hadd : ∀ x y : Kˣ, v (x * y) = v x + v y) (q : Kˣ) :
    ∀ k : ℕ, v ((q⁻¹ : Kˣ) ^ k) = -(k : ℝ) * v q := by
  intro k
  induction k with
  | zero => simp [log_val_one v hadd]
  | succ k ih =>
    rw [pow_succ, hadd, ih, log_val_inv v hadd q]
    push_cast
    ring

private lemma inv_pow_mul_injective {K : Type*} [Field K] (q : Kˣ) (v : Kˣ → ℝ)
    (hadd : ∀ x y : Kˣ, v (x * y) = v x + v y) (hvq : 0 < v q) (head : Kˣ) :
    Function.Injective (fun k : ℕ => (q⁻¹ : Kˣ) ^ k * head) := by
  intro k₁ k₂ h
  have hv := congrArg v h
  rw [hadd, hadd, log_val_inv_pow v hadd q k₁, log_val_inv_pow v hadd q k₂] at hv
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by nlinarith
  exact Nat.cast_injective hcast

/-- Section 5 (Lemma 5.2 pure nested-interval strings). For a pure family of
Weil–Deligne `q`-strings with common logarithmic midpoint, `rank(N^i) = g_i`. -/
theorem lemma_5_2_pure_strings_eq_proof
    {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ) (strings : Fin m → WDString K) (S : Finset Kˣ)
    (hpure : IsPureStrings q v w strings)
    (hcov : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
      (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S)
    (i : ℕ) (_hi : 1 ≤ i) :
    stringRankPow strings i = stringGcdDeg q strings S i := by
  classical
  obtain ⟨hv_add, hvq, hmid⟩ := hpure
  have hdouble :
      stringRankPow strings i =
        ∑ α ∈ S,
          (Finset.univ.filter fun t : Fin m =>
            stringContains q (strings t) α ∧
              stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)).card := by
    have hswap :
        (∑ α ∈ S,
          (Finset.univ.filter fun t : Fin m =>
            stringContains q (strings t) α ∧
              stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)).card) =
          ∑ t : Fin m,
            (S.filter fun α =>
              stringContains q (strings t) α ∧
                stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    unfold stringRankPow
    refine Finset.sum_congr rfl fun t _ => ?_
    have hset :
        (S.filter fun α =>
          stringContains q (strings t) α ∧
            stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)) =
        (Finset.range ((strings t).len - i)).image
          (fun k => (q⁻¹ : Kˣ) ^ k * (strings t).head) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨k₁, hk₁, hα₁⟩, ⟨k₂, hk₂, hα₂⟩⟩
        rw [Finset.mem_range] at hk₁ hk₂
        have hpow_eq : (q⁻¹ : Kˣ) ^ k₂ * (strings t).head =
            (q⁻¹ : Kˣ) ^ (i + k₁) * (strings t).head := by
          rw [hα₂, ← hα₁, pow_add, mul_assoc]
        have hk_eq : k₂ = i + k₁ :=
          inv_pow_mul_injective q v hv_add hvq (strings t).head hpow_eq
        exact ⟨k₁, by omega, hα₁⟩
      · rintro ⟨k, hk, rfl⟩
        have hk_len : k < (strings t).len := by omega
        have hki_len : k + i < (strings t).len := by omega
        refine ⟨hcov t k (Finset.mem_range.mpr hk_len),
          ⟨k, Finset.mem_range.mpr hk_len, rfl⟩,
          ⟨k + i, Finset.mem_range.mpr hki_len, ?_⟩⟩
        rw [pow_add, mul_assoc, mul_left_comm]
    rw [hset, Finset.card_image_of_injective _ (inv_pow_mul_injective q v hv_add hvq (strings t).head),
      Finset.card_range]
  rw [hdouble]
  unfold stringGcdDeg stringMult
  refine Finset.sum_congr rfl fun α _ => ?_
  let A : Finset (Fin m) := Finset.univ.filter fun t : Fin m => stringContains q (strings t) α
  let B : Finset (Fin m) := Finset.univ.filter fun t : Fin m =>
    stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)
  have hinter :
      (Finset.univ.filter fun t : Fin m =>
        stringContains q (strings t) α ∧
          stringContains q (strings t) ((q⁻¹ : Kˣ) ^ i * α)) = A ∩ B := by
    ext t; simp [A, B]
  rw [hinter]
  by_cases hcmp : w ≤ 2 * v α - (i : ℝ) * v q
  · have hsub : A ⊆ B := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨k, hk, hα⟩ := ht
      rw [Finset.mem_range] at hk
      have hvα : v α = v (strings t).head - (k : ℝ) * v q := by
        rw [← hα, hv_add, log_val_inv_pow v hv_add q k]; ring
      have hmidt := hmid t
      have hlen_pos := (strings t).len_pos
      have hreal : ((2 * k + i : ℕ) : ℝ) * v q ≤ (((strings t).len - 1 : ℕ) : ℝ) * v q := by
        push_cast; linarith
      have hnat_real : ((2 * k + i : ℕ) : ℝ) ≤ (((strings t).len - 1 : ℕ) : ℝ) := by nlinarith
      have hnat : 2 * k + i ≤ (strings t).len - 1 := Nat.cast_le.mp hnat_real
      refine ⟨k + i, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← hα, pow_add, mul_assoc, mul_left_comm]
    rw [Finset.inter_eq_left.mpr hsub, min_eq_left (Finset.card_le_card hsub)]
  · have hcmp' : 2 * v α - (i : ℝ) * v q ≤ w := le_of_not_ge hcmp
    have hsub : B ⊆ A := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨k', hk', hα'⟩ := ht
      rw [Finset.mem_range] at hk'
      have hvα' : v α - (i : ℝ) * v q = v (strings t).head - (k' : ℝ) * v q := by
        have h1 : v ((q⁻¹ : Kˣ) ^ i * α) = v α - (i : ℝ) * v q := by
          rw [hv_add, log_val_inv_pow v hv_add q i]; ring
        have h2 : v ((q⁻¹ : Kˣ) ^ k' * (strings t).head) =
            v (strings t).head - (k' : ℝ) * v q := by
          rw [hv_add, log_val_inv_pow v hv_add q k']; ring
        rw [← h1, ← hα', h2]
      have hmidt := hmid t
      have hlen_pos := (strings t).len_pos
      have hreal : ((((strings t).len - 1) + i : ℕ) : ℝ) * v q ≤ ((2 * k' : ℕ) : ℝ) * v q := by
        push_cast; linarith
      have hnat_real : ((((strings t).len - 1) + i : ℕ) : ℝ) ≤ ((2 * k' : ℕ) : ℝ) := by nlinarith
      have hnat : (strings t).len - 1 + i ≤ 2 * k' := Nat.cast_le.mp hnat_real
      have hik : i ≤ k' := by omega
      refine ⟨k' - i, Finset.mem_range.mpr (by omega), ?_⟩
      apply mul_left_cancel (a := (q⁻¹ : Kˣ) ^ i)
      rw [← hα', ← mul_assoc, ← pow_add, Nat.add_sub_of_le hik]
    rw [Finset.inter_eq_right.mpr hsub, min_eq_right (Finset.card_le_card hsub)]

/-! ### Part 3: Partition uniqueness from power ranks and Lemma 5.2 -/

private lemma powerRanks_step (P : List ℕ) (i : ℕ) :
    powerRanks P i = powerRanks P (i + 1) + (P.filter fun b => decide (i < b)).length := by
  induction P with
  | nil => simp [powerRanks]
  | cons b bs ih =>
    simp only [powerRanks, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : i < b
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma filter_gt_step (P : List ℕ) (k : ℕ) (_hk : 1 ≤ k) :
    (P.filter fun b => decide (k - 1 < b)).length =
      (P.filter fun b => decide (k < b)).length + P.count k := by
  induction P with
  | nil => simp
  | cons b bs ih =>
    simp only [List.filter_cons, List.count_cons, beq_iff_eq]
    by_cases heq : b = k
    · rw [heq]
      have h1 : k - 1 < k := by omega
      have h2 : ¬ k < k := Nat.lt_irrefl k
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · by_cases hlt : k < b
      · have h1 : k - 1 < b := by omega
        simp only [heq, hlt, h1, decide_true, ↓reduceIte, List.length_cons]
        omega
      · have h1 : ¬ k - 1 < b := by omega
        simp only [heq, hlt, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma partition_eq_of_powerRanks_eq {P Q : List ℕ}
    (hP : IsPartition P) (hQ : IsPartition Q)
    (hrank : ∀ i : ℕ, powerRanks P i = powerRanks Q i) :
    P = Q := by
  have hgt : ∀ i : ℕ,
      (P.filter fun b => decide (i < b)).length =
        (Q.filter fun b => decide (i < b)).length := by
    intro i
    have hp := powerRanks_step P i
    have hq := powerRanks_step Q i
    have h0 := hrank i
    have h1 := hrank (i + 1)
    omega
  have hcount : ∀ k : ℕ, P.count k = Q.count k := by
    intro k
    cases k with
    | zero =>
      have hp0 : P.count 0 = 0 := List.count_eq_zero.mpr fun h => Nat.lt_irrefl 0 (hP.2 0 h)
      have hq0 : Q.count 0 = 0 := List.count_eq_zero.mpr fun h => Nat.lt_irrefl 0 (hQ.2 0 h)
      rw [hp0, hq0]
    | succ k =>
      have hp := filter_gt_step P (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hq := filter_gt_step Q (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hg1 := hgt k
      have hg2 := hgt (k + 1)
      simp only [Nat.add_sub_cancel] at hp hq
      omega
  have hperm : P.Perm Q := List.perm_iff_count.mpr hcount
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hP.1 hQ.1

/-- Lemma 5.2. A pure Weil–Deligne point on a component of the local generic
fibre has the generic monodromy tuple of that component on every inertia constituent. -/
theorem lemma_5_2_pure_generic_monodromy_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    (d : PurePointCitedInputs K Keta Inert) :
    ∀ τ : Inert, d.Q_x τ = d.Q_eta τ := by
  intro τ
  refine partition_eq_of_powerRanks_eq (d.part_x τ) (d.part_eta τ) ?_
  intro i
  cases i with
  | zero =>
    simpa [powerRanks] using d.mult_dim_eq τ
  | succ j =>
    have hi : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    -- Total ranks split over inertia projectors (proved in `LinearAlg.lean`)
    have hsplit_x : Module.finrank K (LinearMap.range (d.projX.N ^ (j + 1))) =
        ∑ τ' : Inert, Module.finrank K (LinearMap.range ((d.projX.N ^ (j + 1)).comp (d.projX.proj τ'))) :=
      inertia_projector_rank_split_proof d.projX (j + 1)
    have hsplit_eta : Module.finrank Keta (LinearMap.range (d.projEta.N ^ (j + 1))) =
        ∑ τ' : Inert, Module.finrank Keta (LinearMap.range ((d.projEta.N ^ (j + 1)).comp (d.projEta.proj τ'))) :=
      inertia_projector_rank_split_proof d.projEta (j + 1)
    -- Squeeze: `rank(N_x^{j+1}) ≤ rank(N_η^{j+1}) ≤ g_{j+1}(η) ≤ g_{j+1}(x) = rank(N_x^{j+1})`
    have hle_sum : Module.finrank K (LinearMap.range (d.projX.N ^ (j + 1))) ≤
        Module.finrank Keta (LinearMap.range (d.projEta.N ^ (j + 1))) := by
      rw [hsplit_x, hsplit_eta]
      exact Finset.sum_le_sum fun τ' _ => d.semicont_inert (j + 1) τ'
    have hle_gcd : Module.finrank Keta (LinearMap.range (d.projEta.N ^ (j + 1))) ≤
        genEigenspaceGcd d.Ueta d.qEta d.Seta (j + 1) :=
      lemma_5_2_rank_le_gcd_proof d.Ueta d.projEta.N d.qEta d.Seta d.eta_comm d.eta_split (j + 1) hi
    have hgcd_le : genEigenspaceGcd d.Ueta d.qEta d.Seta (j + 1) ≤
        stringGcdDeg d.q d.strings d.S (j + 1) :=
      d.sylvester_gcd_semicont (j + 1) hi
    have hpure_eq : Module.finrank K (LinearMap.range (d.projX.N ^ (j + 1))) =
        stringGcdDeg d.q d.strings d.S (j + 1) := by
      rw [d.frob_ss_rank (j + 1) hi]
      exact lemma_5_2_pure_strings_eq_proof d.q d.v d.w d.strings d.S
        d.pure d.support_covers (j + 1) hi
    have hsum_eq :
        ∑ τ' : Inert, Module.finrank K (LinearMap.range ((d.projX.N ^ (j + 1)).comp (d.projX.proj τ'))) =
        ∑ τ' : Inert, Module.finrank Keta (LinearMap.range ((d.projEta.N ^ (j + 1)).comp (d.projEta.proj τ'))) := by
      omega
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun τ' _ => d.semicont_inert (j + 1) τ')).mp hsum_eq τ (Finset.mem_univ τ)
    rw [d.isotypic_rank_x (j + 1) τ, d.isotypic_rank_eta (j + 1) τ] at hterm_eq
    exact Nat.eq_of_mul_eq_mul_left (d.dimInert_pos τ) hterm_eq

end BreuilMezard
