-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Foundational proofs for weights, cycles, unitriangular matrices, and tensor products

Self-contained Mathlib proofs for:
- Section 1.1: Hodge–Tate normalization comparison (`ξ = -w_0 λ`) and oddness `μ(c_v) = -1`.
- Section 3.1: `cycleOfLengths`, cycle product evaluation, auxiliary embedding `j(C) = C × A₀`
  injectivity, effectivity reflection, and `CycleLE` reflection.
- Section 3.3: upper unitriangular integer matrices have `det = 1` and integral inverse `M.adjugate`.
- Section 4: finite Kronecker/tensor products of unitriangular integer matrices are invertible over `ℤ`.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Section 1.1: Normalization comparison and multiplier sign -/

lemma multiplierSign_eq_neg_one (n : ℕ) : multiplierSign n = -1 := by
  unfold multiplierSign
  rw [← zpow_add]
  have h : (1 - (n : ℤ)) + (n : ℤ) = 1 := by ring
  rw [h, zpow_one]

theorem ht_neg_twist_match_proof (n : ℕ) (lam : Fin n → ℤ) :
    (∀ i : Fin n, htNegTwisted lam i = htPos (negWeight lam) i.rev) ∧
    (Antitone lam → Antitone (negWeight lam) ∧ StrictAnti (htPos lam)) ∧
    multiplierSign n = -1 := by
  refine ⟨?_, ?_, multiplierSign_eq_neg_one n⟩
  · intro i
    unfold htNegTwisted htPos negWeight
    simp only [Fin.rev_rev, Fin.val_rev]
    have hi : (i.1 : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast i.isLt
    have hsub : ((n - (i.1 + 1) : ℕ) : ℤ) = (n : ℤ) - ((i.1 : ℤ) + 1) := by
      rw [Nat.cast_sub i.isLt]; push_cast; ring
    rw [hsub]; ring
  · intro hanti
    constructor
    · intro i j hij
      unfold negWeight
      have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
      linarith [hanti hrev]
    · intro i j hij
      unfold htPos
      have hle : lam j ≤ lam i := hanti (le_of_lt hij)
      have hlt : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
      linarith

/-! ### Section 3.1: Length-defined cycles, cycle product, and auxiliary embedding `j` -/

lemma cycleOfLengths_apply {Comp : Type*} [Fintype Comp] [DecidableEq Comp]
    (len : Comp → ℕ) (c : Comp) :
    cycleOfLengths len c = (len c : ℤ) := by
  unfold cycleOfLengths
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma cycleOfLengths_effective {Comp : Type*} [Fintype Comp] [DecidableEq Comp]
    (len : Comp → ℕ) :
    Effective (cycleOfLengths len) := by
  intro c
  rw [cycleOfLengths_apply]
  exact Int.natCast_nonneg (len c)

lemma cycleOfLengths_ne_zero {Comp : Type*} [Fintype Comp] [DecidableEq Comp]
    (len : Comp → ℕ) (hpos : ∃ c : Comp, 0 < len c) :
    cycleOfLengths len ≠ 0 := by
  obtain ⟨c, hc⟩ := hpos
  intro hzero
  have h1 : cycleOfLengths len c = 0 := by rw [hzero]; rfl
  rw [cycleOfLengths_apply] at h1
  omega

lemma cycleProd_apply {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (Z₁ : Cycle C₁) (Z₂ : Cycle C₂) (c₁ : C₁) (c₂ : C₂) :
    cycleProd Z₁ Z₂ (c₁, c₂) = Z₁ c₁ * Z₂ c₂ := by
  unfold cycleProd
  simp only [Finsupp.sum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finsupp.sum]
  calc
    ∑ x ∈ Z₁.support, Z₂.sum (fun c₂' a₂ => if x = c₁ ∧ c₂' = c₂ then Z₁ x * a₂ else 0)
      = ∑ x ∈ Z₁.support, if x = c₁ then Z₁ x * Z₂ c₂ else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x = c₁
          · subst hx
            simp only [true_and, ↓reduceIte, Finsupp.sum]
            by_cases hc₂ : c₂ ∈ Z₂.support
            · rw [Finset.sum_eq_single c₂]
              · simp
              · intro b _ hne; simp [hne]
              · intro h; exact absurd hc₂ h
            · have hzero : Z₂ c₂ = 0 := Finsupp.notMem_support_iff.mp hc₂
              rw [hzero, mul_zero]
              refine Finset.sum_eq_zero fun b hb => ?_
              have hne : b ≠ c₂ := fun heq => hc₂ (heq ▸ hb)
              simp [hne]
          · simp [hx]
    _ = Z₁ c₁ * Z₂ c₂ := by
          by_cases hc₁ : c₁ ∈ Z₁.support
          · rw [Finset.sum_eq_single c₁]
            · simp
            · intro b _ hne; simp [hne]
            · intro h; exact absurd hc₁ h
          · have hzero : Z₁ c₁ = 0 := Finsupp.notMem_support_iff.mp hc₁
            rw [hzero, zero_mul]
            refine Finset.sum_eq_zero fun b hb => ?_
            have hne : b ≠ c₁ := fun heq => hc₁ (heq ▸ hb)
            simp [hne]

lemma cycleEmbed_apply {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (Z : Cycle C₁) (c₁ : C₁) (c₂ : C₂) :
    cycleEmbed A₀ Z (c₁, c₂) = Z c₁ * A₀ c₂ :=
  cycleProd_apply Z A₀ c₁ c₂

lemma cycleEmbed_smul {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (k : ℤ) (Z : Cycle C₁) :
    cycleEmbed A₀ (k • Z) = k • cycleEmbed A₀ Z := by
  ext ⟨c₁, c₂⟩
  simp only [cycleEmbed_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

lemma cycleEmbed_finset_sum {C₁ C₂ ι : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (s : Finset ι) (f : ι → Cycle C₁) :
    cycleEmbed A₀ (∑ i ∈ s, f i) = ∑ i ∈ s, cycleEmbed A₀ (f i) :=
  map_sum (cycleEmbed A₀) f s

lemma cycleProd_sum_left {C₁ C₂ ι : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (s : Finset ι) (f : ι → Cycle C₁) (Z₂ : Cycle C₂) :
    cycleProd (∑ i ∈ s, f i) Z₂ = ∑ i ∈ s, cycleProd (f i) Z₂ :=
  map_sum (cycleEmbed Z₂) f s

lemma cycleProd_sum_right {C₁ C₂ ι : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (Z₁ : Cycle C₁) (s : Finset ι) (g : ι → Cycle C₂) :
    cycleProd Z₁ (∑ i ∈ s, g i) = ∑ i ∈ s, cycleProd Z₁ (g i) := by
  ext ⟨c₁, c₂⟩
  simp only [cycleProd_apply, Finsupp.finsetSum_apply, Finset.mul_sum]

lemma exists_pos_coeff_of_effective_ne_zero {C : Type*} {A : Cycle C}
    (heff : Effective A) (hne : A ≠ 0) : ∃ c : C, 0 < A c := by
  by_contra h
  push Not at h
  apply hne
  ext c
  have h1 := heff c
  have h2 := h c
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem cycleEmbed_injective_and_reflects_effective_proof
    {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (heff : Effective A₀) (hne : A₀ ≠ 0) :
    Function.Injective (cycleEmbed (C₁ := C₁) A₀) ∧
    (∀ Z : Cycle C₁, Effective (cycleEmbed A₀ Z) ↔ Effective Z) ∧
    (∀ Z₁ Z₂ : Cycle C₁, CycleLE (cycleEmbed A₀ Z₁) (cycleEmbed A₀ Z₂) ↔ CycleLE Z₁ Z₂) := by
  obtain ⟨c₂, hc₂⟩ := exists_pos_coeff_of_effective_ne_zero heff hne
  have hne₂ : A₀ c₂ ≠ 0 := ne_of_gt hc₂
  refine ⟨?_, ?_, ?_⟩
  · intro Z₁ Z₂ h
    ext c₁
    have hpt := congr_fun (congr_arg DFunLike.coe h) (c₁, c₂)
    simp only [cycleEmbed_apply] at hpt
    exact mul_right_cancel₀ hne₂ hpt
  · intro Z
    constructor
    · intro h c₁
      have hpt := h (c₁, c₂)
      rw [cycleEmbed_apply] at hpt
      exact nonneg_of_mul_nonneg_left hpt hc₂
    · intro h ⟨c₁, c₂'⟩
      rw [cycleEmbed_apply]
      exact mul_nonneg (h c₁) (heff c₂')
  · intro Z₁ Z₂
    constructor
    · intro h c₁
      have hpt := h (c₁, c₂)
      simp only [cycleEmbed_apply] at hpt
      have hsub : 0 ≤ (Z₂ c₁ - Z₁ c₁) * A₀ c₂ := by linarith
      have := nonneg_of_mul_nonneg_left hsub hc₂
      linarith
    · intro h ⟨c₁, c₂'⟩
      simp only [cycleEmbed_apply]
      exact mul_le_mul_of_nonneg_right (h c₁) (heff c₂')

/-! ### Hilbert–Samuel linearity helpers -/

lemma hsMult_smul {Comp : Type*} (e_comp : Comp → ℕ) (k : ℤ) (Z : Cycle Comp) :
    hsMult e_comp (k • Z) = k * hsMult e_comp Z := by
  unfold hsMult
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_smul_index' (by intro c; simp)]
  simp only [smul_eq_mul, mul_assoc]
  rw [Finsupp.mul_sum]

lemma hsMult_finset_sum {Comp ι : Type*} (e_comp : Comp → ℕ)
    (s : Finset ι) (f : ι → Cycle Comp) :
    hsMult e_comp (∑ i ∈ s, f i) = ∑ i ∈ s, hsMult e_comp (f i) :=
  map_sum (hsMult e_comp) f s

/-! ### Section 3.3: Unitriangular integer matrices -/

theorem unitriangular_integral_inverse_proof
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℤ) (hM : IsUnitriangular M) :
    M.det = 1 ∧ IsIntInvertible M := by
  have htri : M.BlockTriangular id := fun _ _ hlt => hM.2 _ _ hlt
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => hM.1 i
  refine ⟨hdet, M.adjugate, ?_, ?_⟩
  · rw [Matrix.mul_adjugate, hdet, one_smul]
  · rw [Matrix.adjugate_mul, hdet, one_smul]

/-- Left-multiplying an `ℤ`-module linear combination `∑_b M_{a,b} • x_b` by an
inverse matrix `N` (`N * M = 1`) recovers `x_c`. -/
lemma inv_matrix_recover_smul {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G]
    (M N : Matrix ι ι ℤ) (hNM : N * M = 1) (x : ι → G) (c : ι) :
    ∑ b : ι, N c b • (∑ a : ι, M b a • x a) = x c := by
  let f : ι → ι → ℤ := fun i j => N i j
  let g : ι → ι → ℤ := fun i j => M i j
  change ∑ b : ι, f c b • (∑ a : ι, g b a • x a) = x c
  calc
    ∑ b : ι, f c b • (∑ a : ι, g b a • x a)
      = ∑ b : ι, ∑ a : ι, (f c b * g b a) • x a := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => smul_smul (f c b) (g b a) (x a)
    _ = ∑ a : ι, ∑ b : ι, (f c b * g b a) • x a := Finset.sum_comm
    _ = ∑ a : ι, (∑ b : ι, f c b * g b a) • x a := by
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_smul ..).symm
    _ = ∑ a : ι, (N * M) c a • x a := by
          refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_apply]
    _ = ∑ a : ι, (1 : Matrix ι ι ℤ) c a • x a := by rw [hNM]
    _ = x c := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro a _ hne
            rw [Matrix.one_apply_ne (Ne.symm hne), zero_smul]
          · intro h; exact absurd (Finset.mem_univ c) h

/-! ### Section 4: Finite Kronecker/tensor product invertibility -/

lemma tensorMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    {ι : V → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (A B : ∀ v, Matrix (ι v) (ι v) ℤ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun v => A v * B v) := by
  ext b c
  simp only [Matrix.mul_apply, tensorMatrix]
  calc
    ∑ a : (∀ v, ι v), (∏ v : V, A v (b v) (a v)) * (∏ v : V, B v (a v) (c v))
      = ∑ a : (∀ v, ι v), ∏ v : V, A v (b v) (a v) * B v (a v) (c v) := by
          refine Finset.sum_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
    _ = ∏ v : V, ∑ j : ι v, A v (b v) j * B v j (c v) :=
          (Fintype.prod_sum (fun v j => A v (b v) j * B v j (c v))).symm

lemma tensorMatrix_one {V : Type*} [Fintype V] [DecidableEq V]
    {ι : V → Type*} [∀ v, DecidableEq (ι v)] :
    tensorMatrix (fun v : V => (1 : Matrix (ι v) (ι v) ℤ)) = 1 := by
  ext b c
  simp only [tensorMatrix, Matrix.one_apply]
  by_cases h : b = c
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ v : V, b v ≠ c v := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

theorem corollary_4_1_tensor_invertible_proof
    {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
    [∀ v, Fintype (ι v)] [∀ v, LinearOrder (ι v)]
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) (hd : ∀ v, IsUnitriangular (d v)) :
    IsIntInvertible (tensorMatrix d) := by
  have hinv : ∀ v, IsIntInvertible (d v) := fun v =>
    (unitriangular_integral_inverse_proof (d v) (hd v)).2
  choose dInv hdInvR hdInvL using hinv
  refine ⟨tensorMatrix dInv, ?_, ?_⟩
  · rw [tensorMatrix_mul]
    have heq : (fun v => d v * dInv v) = (fun v => (1 : Matrix (ι v) (ι v) ℤ)) :=
      funext hdInvR
    rw [heq, tensorMatrix_one]
  · rw [tensorMatrix_mul]
    have heq : (fun v => dInv v * d v) = (fun v => (1 : Matrix (ι v) (ι v) ℤ)) :=
      funext hdInvL
    rw [heq, tensorMatrix_one]

end BreuilMezard
