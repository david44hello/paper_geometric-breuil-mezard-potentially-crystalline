-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Patching
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith

/-!
# Proofs for Section 5: Monodromy bounds, compact-type independence, and Corollaries 5.4–5.5

Proofs of all Section 5 cycle-level results:
- `theorem_5_1_vis_proof` (Theorem 5.1(b), eq. (9)),
- `theorem_5_1_defect_and_equality_proof` (Theorem 5.1(c), eq. (10) and equality criterion),
- `theorem_5_1_bound_proof` (Theorem 5.1(a), eq. (8)),
- `section_5_compact_type_independence_proof` (independence of `B_Q` from compact-type family),
- `corollary_5_4_exists_proof` (Corollary 5.4 existence test),
- `corollary_5_5_division_bound_proof` and `corollary_5_5_division_effective_proof`
  (Corollary 5.5(a)–(b) division algebra transfer bounds).
-/

@[expose] public section

namespace BreuilMezard

/-! ### Local helpers for cycle embeddings, effective sums, and unitriangular inverses -/

private lemma cycleProd_apply {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (Z₁ : Cycle C₁) (Z₂ : Cycle C₂) (x₁ : C₁) (x₂ : C₂) :
    cycleProd Z₁ Z₂ (x₁, x₂) = Z₁ x₁ * Z₂ x₂ := by
  classical
  simp only [cycleProd, Finsupp.sum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finsupp.sum]
  have hinner : ∀ c₁ : C₁,
      (Z₂.sum fun c₂ a₂ => if c₁ = x₁ ∧ c₂ = x₂ then Z₁ c₁ * a₂ else 0) =
        if c₁ = x₁ then Z₁ c₁ * Z₂ x₂ else 0 := by
    intro c₁
    by_cases h1 : c₁ = x₁
    · subst h1
      simp only [true_and, ↓reduceIte]
      rw [Finsupp.sum]
      by_cases hx2 : x₂ ∈ Z₂.support
      · rw [Finset.sum_eq_single x₂]
        · simp
        · intro c₂ _ hne; simp [hne]
        · intro h; exact (h hx2).elim
      · have hz : Z₂ x₂ = 0 := Finsupp.notMem_support_iff.mp hx2
        rw [hz, mul_zero]
        refine Finset.sum_eq_zero fun c₂ hc₂ => ?_
        have hne : c₂ ≠ x₂ := fun h => hx2 (h ▸ hc₂)
        simp [hne]
    · simp only [h1, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => rfl
  simp_rw [hinner]
  by_cases hx1 : x₁ ∈ Z₁.support
  · rw [Finset.sum_eq_single x₁]
    · simp
    · intro c₁ _ hne; simp [hne]
    · intro h; exact (h hx1).elim
  · have hz : Z₁ x₁ = 0 := Finsupp.notMem_support_iff.mp hx1
    rw [hz, zero_mul]
    refine Finset.sum_eq_zero fun c₁ hc₁ => ?_
    have hne : c₁ ≠ x₁ := fun h => hx1 (h ▸ hc₁)
    simp [hne]

private lemma exists_pos_of_effective_ne_zero {C : Type*}
    {Z : Cycle C} (heff : Effective Z) (hne : Z ≠ 0) :
    ∃ x : C, 0 < Z x := by
  by_contra hall
  push Not at hall
  apply hne
  ext x
  exact le_antisymm (hall x) (heff x)

private lemma cycleEmbed_injective {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    {A₀ : Cycle C₂} (heff : Effective A₀) (hne : A₀ ≠ 0) :
    Function.Injective (cycleEmbed (C₁ := C₁) A₀) := by
  obtain ⟨x₂, hx₂⟩ := exists_pos_of_effective_ne_zero heff hne
  intro Z₁ Z₂ h
  ext x₁
  have hx := congrArg (fun f : Cycle (C₁ × C₂) => f (x₁, x₂)) h
  simp only [cycleEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cycleProd_apply] at hx
  exact mul_right_cancel₀ (ne_of_gt hx₂) hx

private lemma cycleEmbed_reflects_effective {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    {A₀ : Cycle C₂} (heff : Effective A₀) (hne : A₀ ≠ 0)
    {Z : Cycle C₁} (hZ : Effective (cycleEmbed A₀ Z)) :
    Effective Z := by
  obtain ⟨x₂, hx₂⟩ := exists_pos_of_effective_ne_zero heff hne
  intro x₁
  have hx := hZ (x₁, x₂)
  simp only [cycleEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cycleProd_apply] at hx
  exact nonneg_of_mul_nonneg_left hx hx₂

private lemma cycleEmbed_zsmul {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (a : ℤ) (Z : Cycle C₁) :
    cycleEmbed A₀ (a • Z) = a • cycleEmbed A₀ Z :=
  map_zsmul (cycleEmbed A₀) a Z

private lemma effective_sum {ι C : Type*} (s : Finset ι) (f : ι → Cycle C)
    (hf : ∀ i ∈ s, Effective (f i)) :
    Effective (∑ i ∈ s, f i) := by
  intro x
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => hf i hi x

private lemma effective_sum_eq_zero_iff {ι C : Type*} (s : Finset ι) (f : ι → Cycle C)
    (heff : ∀ i ∈ s, Effective (f i)) (hne : ∀ i ∈ s, f i ≠ 0) :
    (∑ i ∈ s, f i) = 0 ↔ s = ∅ := by
  constructor
  · intro hsum
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨x, hx⟩ := exists_pos_of_effective_ne_zero (heff i hi) (hne i hi)
    have hzero : (∑ j ∈ s, f j) x = 0 := by rw [hsum]; rfl
    rw [Finsupp.finsetSum_apply] at hzero
    have hle : f i x ≤ ∑ j ∈ s, f j x :=
      Finset.single_le_sum (fun j hj => heff j hj x) hi
    linarith
  · intro hs
    rw [hs, Finset.sum_empty]

private lemma unitriangular_exists_left_inv {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℤ) (hM : IsUnitriangular M) :
    ∃ Hinv : Matrix ι ι ℤ, Hinv * M = 1 := by
  have htri : M.BlockTriangular id := fun i j hij => hM.2 i j hij
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => hM.1 i
  refine ⟨M.adjugate, ?_⟩
  rw [Matrix.adjugate_mul, hdet, one_smul]

/-! ### Theorem 5.1 (b), (c), (a) and compact-type independence -/

/-- Theorem 5.1(b) (eq. (9)). Identification of `j(B_Q)` as the sum of `[D_0]`
over supported product components `D` with `Q(D) = Q`. -/
theorem theorem_5_1_vis_proof
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    cycleEmbed d.auxCycle (virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∈ d.supported),
        d.compCycle D := by
  unfold virtualCycleB
  rw [map_sum]
  calc
    (∑ P : MonTuple, cycleEmbed d.auxCycle (Hinv Q P • d.typeCycle P))
        = ∑ P : MonTuple, Hinv Q P • ∑ D ∈ d.supported, d.H P (d.Q_of D) • d.compCycle D := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [cycleEmbed_zsmul, d.patched_type_eq P]
    _ = ∑ P : MonTuple, ∑ D ∈ d.supported, (Hinv Q P * d.H P (d.Q_of D)) • d.compCycle D := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [smul_smul]
    _ = ∑ D ∈ d.supported, ∑ P : MonTuple, (Hinv Q P * d.H P (d.Q_of D)) • d.compCycle D :=
          Finset.sum_comm
    _ = ∑ D ∈ d.supported, (∑ P : MonTuple, Hinv Q P * d.H P (d.Q_of D)) • d.compCycle D := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_smul]
    _ = ∑ D ∈ d.supported, ((Hinv * d.H) Q (d.Q_of D)) • d.compCycle D := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rfl
    _ = ∑ D ∈ d.supported, (if d.Q_of D = Q then d.compCycle D else 0) := by
          rw [hinv]
          refine Finset.sum_congr rfl fun D _ => ?_
          by_cases h : d.Q_of D = Q
          · simp [Matrix.one_apply, h]
          · have h' : Q ≠ d.Q_of D := fun heq => h heq.symm
            simp [h, h']
    _ = ∑ D ∈ d.supported.filter (fun D => d.Q_of D = Q), d.compCycle D := by
          rw [Finset.sum_filter]
    _ = ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∈ d.supported), d.compCycle D := by
          congr 1
          ext D
          simp [and_comm]

/-- Theorem 5.1(c) (eq. (10) and equality criterion). Identification of the
auxiliary defect `j([R_Q/ϖ]_d - B_Q)` over unsupported components and exact
characterization of equality `B_Q = [R_Q/ϖ]_d`. -/
theorem theorem_5_1_defect_and_equality_proof
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    cycleEmbed d.auxCycle (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∉ d.supported),
        d.compCycle D ∧
    (virtualCycleB Hinv d.typeCycle Q = d.ringCycleQ Q ↔
      ∀ D : CompB, d.Q_of D = Q → D ∈ d.supported) := by
  have hdefect :
      cycleEmbed d.auxCycle (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) =
        ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∉ d.supported),
          d.compCycle D := by
    rw [map_sub, d.ring_Q_eq Q, theorem_5_1_vis_proof d Hinv hinv Q]
    have hpart :
        (∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q), d.compCycle D) =
          (∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∈ d.supported), d.compCycle D) +
          (∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∉ d.supported), d.compCycle D) := by
      have hdisj :
          Disjoint
            (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∈ d.supported)
            (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∉ d.supported) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hunion :
          (Finset.univ.filter fun D => d.Q_of D = Q) =
            (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∈ d.supported) ∪
            (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∉ d.supported) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        tauto
      rw [hunion, Finset.sum_union hdisj]
    rw [hpart, add_sub_cancel_left]
  refine ⟨hdefect, ?_⟩
  have hinj := cycleEmbed_injective (C₁ := FramedComp) d.auxCycle_eff d.auxCycle_ne_zero
  constructor
  · intro heq D hQD
    have hzero : cycleEmbed d.auxCycle (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) = 0 := by
      rw [heq, sub_self, map_zero]
    rw [hdefect] at hzero
    have hempty := (effective_sum_eq_zero_iff _ d.compCycle
      (fun D' _ => d.compCycle_eff D') (fun D' _ => d.compCycle_ne_zero D')).mp hzero
    by_contra hnot
    have hmem : D ∈ Finset.univ.filter (fun D' => d.Q_of D' = Q ∧ D' ∉ d.supported) := by
      simp [hQD, hnot]
    rw [hempty] at hmem
    exact Finset.notMem_empty D hmem
  · intro hall
    have hempty : Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∉ d.supported) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro D hmem
      have ⟨hQD, hnot⟩ := (Finset.mem_filter.mp hmem).2
      exact hnot (hall D hQD)
    have hzero : cycleEmbed d.auxCycle (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) = 0 := by
      rw [hdefect, hempty, Finset.sum_empty]
    have hsub : d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q = 0 :=
      hinj (hzero.trans (map_zero _).symm)
    exact (sub_eq_zero.mp hsub).symm

/-- Theorem 5.1(a) (eq. (8)). Two-sided coefficientwise bound `0 ≤ B_Q ≤ [R_Q/ϖ]_d`
for each generic monodromy tuple `Q`. -/
theorem theorem_5_1_bound_proof
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    Effective (virtualCycleB Hinv d.typeCycle Q) ∧
    CycleLE (virtualCycleB Hinv d.typeCycle Q) (d.ringCycleQ Q) := by
  refine ⟨?_, ?_⟩
  · refine cycleEmbed_reflects_effective d.auxCycle_eff d.auxCycle_ne_zero ?_
    rw [theorem_5_1_vis_proof d Hinv hinv Q]
    exact effective_sum _ d.compCycle fun D _ => d.compCycle_eff D
  · have hdiff : Effective (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) := by
      refine cycleEmbed_reflects_effective d.auxCycle_eff d.auxCycle_ne_zero ?_
      rw [(theorem_5_1_defect_and_equality_proof d Hinv hinv Q).1]
      exact effective_sum _ d.compCycle fun D _ => d.compCycle_eff D
    intro x
    have hx := hdiff x
    simp only [Finsupp.sub_apply] at hx
    linarith

/-- Section 5 (compact-type family independence). Two admissible families of
compact types on the same geometric patching base, each detecting the components
that carry a characteristic-zero augmentation point, produce the exact same
predicted cycle `B_Q` without identifying the compact types themselves. -/
theorem section_5_compact_type_independence_proof
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d₁ d₂ : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (hQ : d₁.Q_of = d₂.Q_of)
    (hcomp : d₁.compCycle = d₂.compCycle)
    (haux : d₁.auxCycle = d₂.auxCycle)
    (hasAugPoint : CompB → Prop)
    (hdet₁ : ∀ D : CompB, D ∈ d₁.supported ↔ hasAugPoint D)
    (hdet₂ : ∀ D : CompB, D ∈ d₂.supported ↔ hasAugPoint D)
    (Hinv₁ Hinv₂ : Matrix MonTuple MonTuple ℤ)
    (hinv₁ : Hinv₁ * d₁.H = 1) (hinv₂ : Hinv₂ * d₂.H = 1)
    (Q : MonTuple) :
    virtualCycleB Hinv₁ d₁.typeCycle Q = virtualCycleB Hinv₂ d₂.typeCycle Q := by
  have hinj := cycleEmbed_injective (C₁ := FramedComp) d₁.auxCycle_eff d₁.auxCycle_ne_zero
  apply hinj
  rw [theorem_5_1_vis_proof d₁ Hinv₁ hinv₁ Q, haux, theorem_5_1_vis_proof d₂ Hinv₂ hinv₂ Q]
  have hfilt :
      (Finset.univ.filter fun D => d₁.Q_of D = Q ∧ D ∈ d₁.supported) =
        (Finset.univ.filter fun D => d₂.Q_of D = Q ∧ D ∈ d₂.supported) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ, hdet₁, hdet₂]
  rw [hfilt, hcomp]

/-! ### Corollaries 5.4 and 5.5 -/

/-- Corollary 5.4. Nonvanishing of `B_Q` is equivalent to the existence of a
characteristic-zero localized automorphic eigensystem with monodromy tuple `Q`. -/
theorem corollary_5_4_exists_proof
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1)
    (hasAutomorphicPoint : MonTuple → Prop)
    (hmin : ∀ Q, hasAutomorphicPoint Q ↔ ∃ D : CompB, d.Q_of D = Q ∧ D ∈ d.supported)
    (Q : MonTuple) :
    virtualCycleB Hinv d.typeCycle Q ≠ 0 ↔ hasAutomorphicPoint Q := by
  have hinj := cycleEmbed_injective (C₁ := FramedComp) d.auxCycle_eff d.auxCycle_ne_zero
  rw [hmin Q]
  have hzero_iff :
      virtualCycleB Hinv d.typeCycle Q = 0 ↔
        (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∈ d.supported) = ∅ := by
    calc
      virtualCycleB Hinv d.typeCycle Q = 0
          ↔ cycleEmbed d.auxCycle (virtualCycleB Hinv d.typeCycle Q) = 0 := by
            constructor
            · intro h; rw [h, map_zero]
            · intro h; exact hinj (h.trans (map_zero _).symm)
      _ ↔ (∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∈ d.supported),
            d.compCycle D) = 0 := by
            rw [theorem_5_1_vis_proof d Hinv hinv Q]
      _ ↔ (Finset.univ.filter fun D => d.Q_of D = Q ∧ D ∈ d.supported) = ∅ :=
            effective_sum_eq_zero_iff _ d.compCycle
              (fun D _ => d.compCycle_eff D) (fun D _ => d.compCycle_ne_zero D)
  rw [ne_eq, hzero_iff, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

/-- Corollary 5.5(b). For a discrete series inertial type `τ` and labelled weight
`λ`, `cyc_{ρ̄}(JL_p(red σ_D(τ, λ)))` is effective and bounded above by the special
cycle of the generically discrete series locus. -/
theorem corollary_5_5_division_bound_proof
    {MonTuple CompB FramedComp AuxComp ModPWeight DSParam : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : DivisionAlgebraData MonTuple CompB FramedComp AuxComp ModPWeight DSParam)
    (param : DSParam) :
    Effective (d.transferDS param) ∧
    CycleLE (d.transferDS param) ((d.monoOf param).ringCycleQ (d.qDS param)) := by
  obtain ⟨Hinv, hinv⟩ :=
    unitriangular_exists_left_inv (d.monoOf param).H (d.monoOf param).H_unitriangular
  rw [d.dotto_transfer_eq param Hinv hinv]
  exact theorem_5_1_bound_proof (d.monoOf param) Hinv hinv (d.qDS param)

/-- Corollary 5.5(a). Dotto's transfer `JL_p` followed by `cyc_{ρ̄}` is effective
on every irreducible mod `p` weight of `O_D^×`. -/
theorem corollary_5_5_division_effective_proof
    {MonTuple CompB FramedComp AuxComp ModPWeight DSParam : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : DivisionAlgebraData MonTuple CompB FramedComp AuxComp ModPWeight DSParam)
    (w : ModPWeight) :
    Effective (d.transferModP w) := by
  obtain ⟨param, hparam⟩ := d.teichmuller_lift w
  rw [hparam]
  exact (corollary_5_5_division_bound_proof d param).1

end BreuilMezard
