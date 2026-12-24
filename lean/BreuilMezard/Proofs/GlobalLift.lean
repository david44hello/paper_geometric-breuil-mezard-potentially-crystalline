-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import BreuilMezard.Proofs.WeightsCycles
import Mathlib.Topology.Sets.Closeds

/-!
# Proofs for Section 2: Split globalization (Lemma 2.1) and prescribed components (Lemma 2.2)

Proves:
- `lemma_2_1_globalization_proof`: propagates unramifiedness away from `p`,
  `δ(c_v) = -1`, full `GL_n(k₀)` image over `G_{F(ζ_p)}`, and cuspidality (via
  residual irreducibility ruling out isobaric splitting!) through two quadratic base
  changes, derives component-group unramifiedness `I_v ≤ G_F`, `4 ∣ [F^+ : ℚ]`,
  norm-triviality of `δ^n`, `μ(c_v) = -1`, and the polarized seed.
- `lemma_2_2_prescribe_proof`: closedness + pure dimension imply every maximal
  irreducible subset of the potentially crystalline locus is an irreducible component
  of the potentially semistable generic fibre, combined with `μ(c_v) = -1`, `DF`, `BG`.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Lemma 2.1: Split globalization -/

private lemma quadStep_propagates
    {p n : ℕ} {k₀ Gn : Type*} [Field k₀] [Fintype k₀] [Group Gn]
    {S : CMGlobalizationState p n k₀ Gn}
    (step : QuadraticBaseChangeStep S)
    (hunram_r0 : ∀ v, S.inertiaAwayP v ≤ S.r0.ker)
    (hdelta : (S.compProj.comp S.r0) S.complexConj = -1)
    (hsurj : ∀ g : Matrix.GeneralLinearGroup (Fin n) k₀, ∃ x ∈ S.GFZetaP, S.rbarC x = g)
    (hcusp : S.r0_automorphic_cuspidal) :
    (∀ v, step.next.inertiaAwayP v ≤ step.next.r0.ker) ∧
    (step.next.compProj.comp step.next.r0) step.next.complexConj = -1 ∧
    (∀ g : Matrix.GeneralLinearGroup (Fin n) k₀,
      ∃ x ∈ step.next.GFZetaP, step.next.rbarC x = g) ∧
    step.next.r0_automorphic_cuspidal := by
  have hunram' : ∀ v, step.next.inertiaAwayP v ≤ step.next.r0.ker := by
    intro v x hx
    rw [MonoidHom.mem_ker, step.r0_compat, MonoidHom.comp_apply]
    have hmem : step.restrict x ∈ S.inertiaAwayP (step.placeDown v) :=
      step.inertia_compat v ⟨x, hx, rfl⟩
    exact MonoidHom.mem_ker.mp (hunram_r0 (step.placeDown v) hmem)
  have hdelta' : (step.next.compProj.comp step.next.r0) step.next.complexConj = -1 := by
    rw [MonoidHom.comp_apply, step.compProj_eq, step.r0_compat, MonoidHom.comp_apply,
      step.cc_compat]
    exact hdelta
  have hsurj' : ∀ g : Matrix.GeneralLinearGroup (Fin n) k₀,
      ∃ y ∈ step.next.GFZetaP, step.next.rbarC y = g := by
    intro g
    obtain ⟨x, hx, hxg⟩ := hsurj g
    obtain ⟨y, hy, hmemS, hcompat⟩ := step.disjoint_lifts x hx
    refine ⟨y, hy, ?_⟩
    rw [step.rbarC_compat y hmemS, hcompat, hxg]
  have hirred : step.rbarC_abs_irred := step.rbarC_abs_irred_of_full hsurj'
  have hcusp' : step.next.r0_automorphic_cuspidal :=
    (step.base_change_dichotomy hcusp).resolve_right
      (fun hsplit => step.isobaric_implies_reducible hsplit hirred)
  exact ⟨hunram', hdelta', hsurj', hcusp'⟩

theorem lemma_2_1_globalization_proof
    {p n : ℕ} {k₀ Gn : Type*} [Field k₀] [Fintype k₀] [Group Gn]
    (inp : GlobalizationCitedInputs p n k₀ Gn) :
    ∃ G : CMGlobalizationState p n k₀ Gn,
      4 ∣ G.degFPlus ∧
      (∀ v, G.inertiaAwayP v ≤ G.r0.ker) ∧
      (∀ v, G.inertiaAwayP v ≤ G.GF) ∧
      G.splitsAboveP ∧ G.matchesLocal ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) k₀, ∃ x ∈ G.GFZetaP, G.rbarC x = g) ∧
      G.adequate ∧ G.GFZetaP ≠ ⊤ ∧
      3 * n < Fintype.card k₀ ∧
      G.r0_automorphic_cuspidal ∧
      (∀ x ∈ G.GF, ((G.compProj.comp G.r0) x) ^ n = 1) ∧
      G.eps_cc ^ (1 - (n : ℤ)) * ((G.compProj.comp G.r0) G.complexConj) ^ (n : ℤ) = -1 ∧
      inp.polarizedSeed G := by
  let step1 := inp.quadStep inp.initial
  have h1 := quadStep_propagates step1 inp.initial_unramified_away_p inp.initial_delta_cc
    inp.initial_surj_on_GFZetaP inp.initial_cuspidal
  let step2 := inp.quadStep step1.next
  have h2 := quadStep_propagates step2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  let G := step2.next
  have hdeg4 : 4 ∣ G.degFPlus := by
    refine ⟨inp.initial.degFPlus, ?_⟩
    rw [step2.deg_double, step1.deg_double]
    omega
  -- Component-group projection detects `F / F^+` and gives `I_v ≤ G_F` away from `p`
  have hunram_GF : ∀ v, G.inertiaAwayP v ≤ G.GF := by
    intro v x hx
    rw [G.GF_eq_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
    have hr0 : G.r0 x = 1 := MonoidHom.mem_ker.mp (h2.1 v hx)
    rw [hr0, map_one]
  -- Norm-triviality of polarizing character `δ^n` on `G_F`
  have hnorm : ∀ x ∈ G.GF, ((G.compProj.comp G.r0) x) ^ n = 1 := by
    intro x hx
    rw [G.GF_eq_ker, MonoidHom.mem_ker] at hx
    rw [hx, one_pow]
  -- Archimedean multiplier sign `μ(c_v) = (-1)^{1-n} (-1)^n = -1`
  have hsign : G.eps_cc ^ (1 - (n : ℤ)) * ((G.compProj.comp G.r0) G.complexConj) ^ (n : ℤ) = -1 := by
    rw [G.eps_cc_eq, h2.2.1]
    exact multiplierSign_eq_neg_one n
  have hseed : inp.polarizedSeed G :=
    inp.blggt_car_seed G h2.2.2.2 hunram_GF hnorm hsign G.r0_crys_potDiag_above_p_holds
  exact ⟨G, hdeg4, h2.1, hunram_GF, G.splitsAboveP_holds, G.matchesLocal_holds,
    h2.2.2.1, G.adequate_holds, G.zeta_p_not_in_F, G.card_k0_gt, h2.2.2.2,
    hnorm, hsign, hseed⟩

/-! ### Lemma 2.2: Prescribed components -/

theorem lemma_2_2_prescribe_proof
    {p n : ℕ} {Place : Type*}
    (inp : PrescribedComponentCitedInputs p n Place)
    (tuple : ∀ v : Place, Set (inp.PstSpec v))
    (htuple : ∀ v : Place,
      Maximal (fun s : Set (inp.PstSpec v) => IsIrreducible s ∧ s ⊆ inp.crysLocus v) (tuple v)) :
    (∀ v : Place, tuple v ∈ irreducibleComponents (inp.PstSpec v)) ∧
    inp.realizedByAutomorphicLift tuple := by
  have hcomp : ∀ v : Place, tuple v ∈ irreducibleComponents (inp.PstSpec v) := by
    intro v
    have hmax := htuple v
    have hirredA : IsIrreducible (tuple v) := hmax.1.1
    have hsubA : tuple v ⊆ inp.crysLocus v := hmax.1.2
    have hclosedA : IsClosed (tuple v) := by
      have hcl_irred : IsIrreducible (closure (tuple v)) := hirredA.closure
      have hcl_sub : closure (tuple v) ⊆ inp.crysLocus v :=
        closure_minimal hsubA (inp.kisin_crys_closed v)
      have hle : closure (tuple v) ⊆ tuple v :=
        hmax.2 ⟨hcl_irred, hcl_sub⟩ subset_closure
      have heq : closure (tuple v) = tuple v := Set.Subset.antisymm hle subset_closure
      exact closure_eq_iff_isClosed.mp heq
    obtain ⟨B, hBmem, hAB⟩ := inp.exists_irred_comp v hirredA
    have hirredB : IsIrreducible B := hBmem.1
    have hclosedB : IsClosed B := isClosed_of_mem_irreducibleComponents B hBmem
    have hEq : tuple v = B := by
      by_contra hne
      have hssub : tuple v ⊂ B := lt_of_le_of_ne hAB hne
      have hlt : inp.dimAt v (tuple v) < inp.dimAt v B :=
        inp.dim_strict_mono v hirredA hclosedA hirredB hclosedB hssub
      have hdimA : inp.dimAt v (tuple v) = inp.pureDim v := inp.kisin_crys_pure_dim v hmax
      have hdimB : inp.dimAt v B ≤ inp.pureDim v := inp.kisin_pst_dim_le v hBmem
      omega
    rwa [hEq]
  refine ⟨hcomp, ?_⟩
  exact inp.bg_thm_5_2_1 tuple (multiplierSign_eq_neg_one n)
    inp.seed_holds.1 inp.seed_holds.2 hcomp
    (fun v => inp.df_thm_1_1 v (tuple v) (htuple v))

end BreuilMezard
