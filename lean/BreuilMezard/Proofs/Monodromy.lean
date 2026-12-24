-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import BreuilMezard.Proofs.WeightsCycles
public import BreuilMezard.Proofs.CommAlg
public import BreuilMezard.Proofs.LinearAlg
public import BreuilMezard.Proofs.WeilDeligne
import Mathlib.Tactic.Linarith

/-!
# Proofs for Section 5: Lemma 5.3, Theorem 5.1, compact-type independence, and Corollaries 5.4–5.5

Proves:
- `lemma_5_3_ranks_proof`: module finiteness on `B`, finiteness of `O(D)` over `S_∞`,
  Lying Over to a prime `y` above `augPrime`, Stacks Tag 00NT (`RegularLocalMCM` => free
  => generic rank = residue fibre dim), and Lemma 5.2 (`Q(y) = Q(D)`).
- `theorem_5_1_vis_proof`, `theorem_5_1_defect_and_equality_proof`, `theorem_5_1_bound_proof`:
  derived directly from Lemma 5.3 + `EG14` eq. (5) + `Shotton` Kostka unitriangularity.
- `section_5_compact_type_independence_proof`: derived from Lemma 5.3 + minimal-type
  occurrence (`H_{minType, Q} > 0`).
- `corollary_5_4_exists_proof`: derived from Theorem 5.1(b) + Lemma 5.3 + minimal type.
- `corollary_5_5_division_bound_proof` and `corollary_5_5_division_effective_proof`:
  derived from Theorem 5.1(a), `Dotto`, and `divAlg_mod_p_weight_is_residue_character_proof`.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Lemma 5.3: Module finiteness, Lying Over, Regular-MCM freeness, and generic ranks -/

theorem lemma_5_3_ranks_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple : Type*} [Fintype MonTuple]
    {CompB : Type*}
    (d : MonodromyRankCitedInputs K Keta Inert MonTuple CompB) :
    (∀ P : MonTuple, Module.Finite d.B (d.MP P)) ∧
    (∀ D : CompB, d.supported D → Module.Finite d.Sinf (d.B ⧸ d.primeOf D)) ∧
    (∀ D : CompB, d.supported D →
      ∃ y : Ideal (d.B ⧸ d.primeOf D), y.IsPrime ∧ y.under d.Sinf = d.augPrime) ∧
    (∀ P D, d.supported D → d.rank P D = d.H P (d.Q_of D)) ∧
    (∀ P D, ¬ d.supported D → d.rank P D = 0) := by
  have hfinB : ∀ P : MonTuple, Module.Finite d.B (d.MP P) :=
    fun P => module_finite_of_scalar_tower (S := d.Sinf) (B := d.B) (M := d.MP P)
  have hfinOD : ∀ D : CompB, d.supported D → Module.Finite d.Sinf (d.B ⧸ d.primeOf D) :=
    fun D hD => quotient_finite_over_base_of_ann_le d.MP (d.primeOf D) (d.supp_contains_ann D hD)
  have hlie : ∀ D : CompB, d.supported D →
      ∃ y : Ideal (d.B ⧸ d.primeOf D), y.IsPrime ∧ y.under d.Sinf = d.augPrime := by
    intro D hsupp
    have _ : Module.Finite d.Sinf (d.B ⧸ d.primeOf D) := hfinOD D hsupp
    exact exists_prime_lying_over_of_finite_inj (d.supp_inj_Sinf D hsupp) d.augPrime
  refine ⟨hfinB, hfinOD, hlie, ?_, d.rank_off_support⟩
  intro P D hsupp
  obtain ⟨y, hyPrime, hyUnder⟩ := hlie D hsupp
  let q_y : Ideal d.B := y.comap (Ideal.Quotient.mk (d.primeOf D))
  have _ : q_y.IsPrime := hyPrime.comap (Ideal.Quotient.mk (d.primeOf D))
  have _ : IsNoetherianRing (Localization.AtPrime q_y) :=
    IsLocalization.isNoetherianRing q_y.primeCompl _ inferInstance
  obtain ⟨instDom, FracBy, instFld, instAlg, instFrac, instFinLoc, pd, hmcm, hrank, hfibre, hgen⟩ :=
    @d.at_lying_over_point D hsupp y hyPrime hyUnder
  have hfree_eq := (@regular_local_mcm_free_and_rank_eq_fibre_proof
    (Localization.AtPrime q_y) FracBy (LocalizedModule q_y.primeCompl (d.MP P))
    inferInstance inferInstance inferInstance instDom instFld instAlg instFrac
    inferInstance inferInstance (instFinLoc P) (hmcm P)).2
  have hQ : pd.Q_x = pd.Q_eta := funext (lemma_5_2_pure_generic_monodromy_proof pd)
  rw [hrank P, hfree_eq, hfibre P, hQ, hgen]

/-! ### Local helpers for Theorem 5.1 and Corollaries 5.4–5.5 -/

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
    obtain ⟨x, hx⟩ := exists_pos_coeff_of_effective_ne_zero (heff i hi) (hne i hi)
    have hzero : (∑ j ∈ s, f j) x = 0 := by rw [hsum]; rfl
    rw [Finsupp.finsetSum_apply] at hzero
    have hle : f i x ≤ ∑ j ∈ s, f j x :=
      Finset.single_le_sum (fun j hj => heff j hj x) hi
    linarith
  · intro hs
    rw [hs, Finset.sum_empty]

private lemma patched_type_eq_derived
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (P : MonTuple) :
    cycleEmbed (cycleOfLengths d.auxLen) (d.typeCycle P) =
      ∑ D ∈ Finset.univ.filter (fun D => d.rankData.supported D),
        (d.rankData.H P (d.rankData.Q_of D) : ℤ) • cycleOfLengths (d.compLen D) := by
  have h53 := lemma_5_3_ranks_proof d.rankData
  rw [d.eg14_spec_MP P, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hD : d.rankData.supported D
  · simp [hD, h53.2.2.2.1 P D hD]
  · simp [hD, h53.2.2.2.2 P D hD]

private lemma supported_iff_hasAugPointOn
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (D : CompB) :
    d.rankData.supported D ↔ d.hasAugPointOn D := by
  constructor
  · intro hsupp
    have h53 := lemma_5_3_ranks_proof d.rankData
    exact d.lyingOver_gives_augPoint D (h53.2.2.1 D hsupp)
  · intro haug
    obtain ⟨Qy, hQy⟩ := d.augPoint_type_supp D haug
    exact hQy d.minType (d.shotton_min_pos Qy)

/-! ### Theorem 5.1 (b), (c), (a) and compact-type independence -/

theorem theorem_5_1_vis_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ)
    (hinv : Hinv * Matrix.of (fun P Q => (d.rankData.H P Q : ℤ)) = 1)
    (Q : MonTuple) :
    cycleEmbed (cycleOfLengths d.auxLen) (virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D),
        cycleOfLengths (d.compLen D) := by
  unfold virtualCycleB
  rw [map_sum]
  let suppSet := Finset.univ.filter (fun D : CompB => d.rankData.supported D)
  calc
    (∑ P : MonTuple, cycleEmbed (cycleOfLengths d.auxLen) (Hinv Q P • d.typeCycle P))
        = ∑ P : MonTuple, Hinv Q P •
            ∑ D ∈ suppSet, (d.rankData.H P (d.rankData.Q_of D) : ℤ) • cycleOfLengths (d.compLen D) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [cycleEmbed_smul, patched_type_eq_derived d P]
    _ = ∑ P : MonTuple, ∑ D ∈ suppSet,
          (Hinv Q P * (d.rankData.H P (d.rankData.Q_of D) : ℤ)) • cycleOfLengths (d.compLen D) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [smul_smul]
    _ = ∑ D ∈ suppSet, ∑ P : MonTuple,
          (Hinv Q P * (d.rankData.H P (d.rankData.Q_of D) : ℤ)) • cycleOfLengths (d.compLen D) :=
          Finset.sum_comm
    _ = ∑ D ∈ suppSet,
          (∑ P : MonTuple, Hinv Q P * (d.rankData.H P (d.rankData.Q_of D) : ℤ)) •
            cycleOfLengths (d.compLen D) := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_smul]
    _ = ∑ D ∈ suppSet,
          ((Hinv * Matrix.of (fun P Q' => (d.rankData.H P Q' : ℤ))) Q (d.rankData.Q_of D)) •
            cycleOfLengths (d.compLen D) := by
          refine Finset.sum_congr rfl fun D _ => rfl
    _ = ∑ D ∈ suppSet,
          (if d.rankData.Q_of D = Q then cycleOfLengths (d.compLen D) else 0) := by
          rw [hinv]
          refine Finset.sum_congr rfl fun D _ => ?_
          by_cases h : d.rankData.Q_of D = Q
          · simp [Matrix.one_apply, h]
          · have h' : Q ≠ d.rankData.Q_of D := fun heq => h heq.symm
            simp [h, h']
    _ = ∑ D ∈ suppSet.filter (fun D => d.rankData.Q_of D = Q),
          cycleOfLengths (d.compLen D) := by
          rw [Finset.sum_filter (s := suppSet)]
    _ = ∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D),
          cycleOfLengths (d.compLen D) := by
          congr 1; ext D; simp [suppSet, and_comm]

theorem theorem_5_1_defect_and_equality_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ)
    (hinv : Hinv * Matrix.of (fun P Q => (d.rankData.H P Q : ℤ)) = 1)
    (Q : MonTuple) :
    cycleEmbed (cycleOfLengths d.auxLen) (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D),
        cycleOfLengths (d.compLen D) ∧
    (virtualCycleB Hinv d.typeCycle Q = d.ringCycleQ Q ↔
      ∀ D : CompB, d.rankData.Q_of D = Q → d.rankData.supported D) := by
  have hdefect :
      cycleEmbed (cycleOfLengths d.auxLen) (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) =
        ∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D),
          cycleOfLengths (d.compLen D) := by
    rw [map_sub, d.eg14_spec_RQ Q, theorem_5_1_vis_proof d Hinv hinv Q]
    have hpart :
        (∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q), cycleOfLengths (d.compLen D)) =
          (∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D),
            cycleOfLengths (d.compLen D)) +
          (∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D),
            cycleOfLengths (d.compLen D)) := by
      have hdisj :
          Disjoint
            (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D)
            (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hunion :
          (Finset.univ.filter fun D => d.rankData.Q_of D = Q) =
            (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D) ∪
            (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        tauto
      rw [hunion, Finset.sum_union hdisj]
    rw [hpart, add_sub_cancel_left]
  refine ⟨hdefect, ?_⟩
  have hprop := cycleEmbed_injective_and_reflects_effective_proof (C₁ := FramedComp)
    (cycleOfLengths d.auxLen) (cycleOfLengths_effective d.auxLen)
    (cycleOfLengths_ne_zero d.auxLen d.auxLen_pos_exists)
  constructor
  · intro heq D hQD
    have hzero :
        cycleEmbed (cycleOfLengths d.auxLen) (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) = 0 := by
      rw [heq, sub_self, map_zero]
    rw [hdefect] at hzero
    have hempty := (effective_sum_eq_zero_iff _ (fun D => cycleOfLengths (d.compLen D))
      (fun D' _ => cycleOfLengths_effective (d.compLen D'))
      (fun D' _ => cycleOfLengths_ne_zero (d.compLen D') (d.compLen_pos_exists D'))).mp hzero
    by_contra hnot
    have hmem : D ∈ Finset.univ.filter (fun D' => d.rankData.Q_of D' = Q ∧ ¬ d.rankData.supported D') := by
      simp [hQD, hnot]
    rw [hempty] at hmem
    exact Finset.notMem_empty D hmem
  · intro hall
    have hempty :
        Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ ¬ d.rankData.supported D) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro D hmem
      have ⟨hQD, hnot⟩ := (Finset.mem_filter.mp hmem).2
      exact hnot (hall D hQD)
    have hzero :
        cycleEmbed (cycleOfLengths d.auxLen) (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) = 0 := by
      rw [hdefect, hempty, Finset.sum_empty]
    have hsub : d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q = 0 :=
      hprop.1 (hzero.trans (map_zero _).symm)
    exact (sub_eq_zero.mp hsub).symm

theorem theorem_5_1_bound_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ)
    (hinv : Hinv * Matrix.of (fun P Q => (d.rankData.H P Q : ℤ)) = 1)
    (Q : MonTuple) :
    Effective (virtualCycleB Hinv d.typeCycle Q) ∧
    CycleLE (virtualCycleB Hinv d.typeCycle Q) (d.ringCycleQ Q) := by
  have hprop := cycleEmbed_injective_and_reflects_effective_proof (C₁ := FramedComp)
    (cycleOfLengths d.auxLen) (cycleOfLengths_effective d.auxLen)
    (cycleOfLengths_ne_zero d.auxLen d.auxLen_pos_exists)
  refine ⟨?_, ?_⟩
  · rw [← hprop.2.1, theorem_5_1_vis_proof d Hinv hinv Q]
    exact effective_sum _ _ fun D _ => cycleOfLengths_effective (d.compLen D)
  · have hdiff : Effective (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) := by
      rw [← hprop.2.1, (theorem_5_1_defect_and_equality_proof d Hinv hinv Q).1]
      exact effective_sum _ _ fun D _ => cycleOfLengths_effective (d.compLen D)
    intro x
    have hx := hdiff x
    simp only [Finsupp.sub_apply] at hx
    linarith

theorem section_5_compact_type_independence_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d₁ d₂ : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (hQ : d₁.rankData.Q_of = d₂.rankData.Q_of)
    (hcomp : d₁.compLen = d₂.compLen)
    (haux : d₁.auxLen = d₂.auxLen)
    (haug : d₁.hasAugPointOn = d₂.hasAugPointOn)
    (Hinv₁ Hinv₂ : Matrix MonTuple MonTuple ℤ)
    (hinv₁ : Hinv₁ * Matrix.of (fun P Q => (d₁.rankData.H P Q : ℤ)) = 1)
    (hinv₂ : Hinv₂ * Matrix.of (fun P Q => (d₂.rankData.H P Q : ℤ)) = 1)
    (Q : MonTuple) :
    virtualCycleB Hinv₁ d₁.typeCycle Q = virtualCycleB Hinv₂ d₂.typeCycle Q := by
  have hprop := cycleEmbed_injective_and_reflects_effective_proof (C₁ := FramedComp)
    (cycleOfLengths d₁.auxLen) (cycleOfLengths_effective d₁.auxLen)
    (cycleOfLengths_ne_zero d₁.auxLen d₁.auxLen_pos_exists)
  apply hprop.1
  rw [theorem_5_1_vis_proof d₁ Hinv₁ hinv₁ Q, haux, theorem_5_1_vis_proof d₂ Hinv₂ hinv₂ Q]
  have hfilt :
      (Finset.univ.filter fun D => d₁.rankData.Q_of D = Q ∧ d₁.rankData.supported D) =
        (Finset.univ.filter fun D => d₂.rankData.Q_of D = Q ∧ d₂.rankData.supported D) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ,
      supported_iff_hasAugPointOn d₁, supported_iff_hasAugPointOn d₂, haug]
  rw [hfilt, hcomp]

/-! ### Corollaries 5.4 and 5.5 -/

theorem corollary_5_4_exists_proof
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (d : MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ)
    (hinv : Hinv * Matrix.of (fun P Q => (d.rankData.H P Q : ℤ)) = 1)
    (Q : MonTuple) :
    virtualCycleB Hinv d.typeCycle Q ≠ 0 ↔
      ∃ D : CompB, d.rankData.Q_of D = Q ∧ d.hasAugPointOn D := by
  have hprop := cycleEmbed_injective_and_reflects_effective_proof (C₁ := FramedComp)
    (cycleOfLengths d.auxLen) (cycleOfLengths_effective d.auxLen)
    (cycleOfLengths_ne_zero d.auxLen d.auxLen_pos_exists)
  have hzero_iff :
      virtualCycleB Hinv d.typeCycle Q = 0 ↔
        (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D) = ∅ := by
    calc
      virtualCycleB Hinv d.typeCycle Q = 0
          ↔ cycleEmbed (cycleOfLengths d.auxLen) (virtualCycleB Hinv d.typeCycle Q) = 0 := by
            constructor
            · intro h; rw [h, map_zero]
            · intro h; exact hprop.1 (h.trans (map_zero _).symm)
      _ ↔ (∑ D ∈ Finset.univ.filter (fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D),
            cycleOfLengths (d.compLen D)) = 0 := by
            rw [theorem_5_1_vis_proof d Hinv hinv Q]
      _ ↔ (Finset.univ.filter fun D => d.rankData.Q_of D = Q ∧ d.rankData.supported D) = ∅ :=
            effective_sum_eq_zero_iff _ _
              (fun D _ => cycleOfLengths_effective (d.compLen D))
              (fun D _ => cycleOfLengths_ne_zero (d.compLen D) (d.compLen_pos_exists D))
  rw [ne_eq, hzero_iff, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty, supported_iff_hasAugPointOn d]

theorem corollary_5_5_division_bound_proof
    {p : ℕ} [Fact p.Prime]
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    {DSParam : Type*}
    (d : DivisionAlgebraCitedInputs p K Keta Inert MonTuple CompB FramedComp AuxComp DSParam)
    (param : DSParam) :
    Effective (d.transferDS param) ∧
    CycleLE (d.transferDS param) ((d.monoOf param).ringCycleQ (d.qDS param)) := by
  let Hmat : Matrix MonTuple MonTuple ℤ :=
    Matrix.of fun P Q => ((d.monoOf param).rankData.H P Q : ℤ)
  obtain ⟨_, Hinv, _, hinv⟩ :=
    unitriangular_integral_inverse_proof Hmat (d.monoOf param).shotton_H_unitriangular
  rw [d.dotto_thm_5_3 param Hinv hinv]
  exact theorem_5_1_bound_proof (d.monoOf param) Hinv hinv (d.qDS param)

theorem corollary_5_5_division_effective_proof
    {p : ℕ} [Fact p.Prime]
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    {DSParam : Type*}
    (d : DivisionAlgebraCitedInputs p K Keta Inert MonTuple CompB FramedComp AuxComp DSParam)
    (w : DivAlgModPWeight p) :
    Effective (d.transferModP w) := by
  obtain ⟨_, _, χ, hχ⟩ := divAlg_mod_p_weight_is_residue_character_proof w
  obtain ⟨param, hparam⟩ := d.dotto_teichmuller_of_character w χ hχ
  rw [hparam]
  exact (corollary_5_5_division_bound_proof d param).1

end BreuilMezard
