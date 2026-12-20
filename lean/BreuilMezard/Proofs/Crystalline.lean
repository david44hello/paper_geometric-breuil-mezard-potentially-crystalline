-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Patching
public import BreuilMezard.Proofs.WeightsCycles

/-!
# Proofs for Sections 1–3: Globalization, prescribed components, patching, and Theorem 1.1

Proves:
- Lemma 2.1 (`lemma_2_1_globalization_proof`): quadratic base-change iteration for `4 ∣ [F^+ : ℚ]`.
- Lemma 2.2 (`lemma_2_2_prescribe_proof`): oddness check + Kisin + Dieulefait–Freitas + Bellovin–Gee.
- Proposition 3.1 (`proposition_3_1_patch_proof`): full generic support + specialization/product factorization.
- Theorem 1.1(a)–(c) (`theorem_1_1_stack_proof`, `theorem_1_1_framed_proof`, `theorem_1_1_numerical_proof`):
  unitriangular extraction over `ℤ`, auxiliary sign reflection & injectivity, smooth finite-type point
  coefficient test, uniqueness, and Hilbert–Samuel linearity.
- Section 3.3 eq. (7) (`section_3_3_any_mod_p_proof`).
-/

@[expose] public section

namespace BreuilMezard

/-! ### Lemma 2.1: Split globalization -/

theorem lemma_2_1_globalization_proof
    {p n : ℕ} {k₀ : Type*} [Field k₀] [Fintype k₀]
    (inp : GlobalizationInput p n k₀) :
    let G := inp.quadraticEnlarge (inp.quadraticEnlarge inp.initial)
    4 ∣ G.degFPlus ∧ G.unramifiedAtFinite ∧ G.splitsAboveP ∧ G.matchesLocal ∧
      G.unramifiedOutsideP ∧ G.fullImage ∧ G.adequate ∧ G.cyclotomicAvoidance ∧
      3 * n < Fintype.card k₀ ∧ G.hasPotDiagSeed ∧ G.archimedeanSign = -1 := by
  let G₁ := inp.quadraticEnlarge inp.initial
  let G₂ := inp.quadraticEnlarge G₁
  have hgood₁ := inp.enlarge_preserves inp.initial inp.initial_good
  have hgood₂ := inp.enlarge_preserves G₁ hgood₁
  have hdeg₂ : 4 ∣ G₂.degFPlus := by
    refine ⟨inp.initial.degFPlus, ?_⟩
    rw [inp.enlarge_deg G₁, inp.enlarge_deg inp.initial]
    omega
  refine ⟨hdeg₂, hgood₂.1, hgood₂.2.1, hgood₂.2.2.1, hgood₂.2.2.2.1,
    hgood₂.2.2.2.2.1, hgood₂.2.2.2.2.2.1, hgood₂.2.2.2.2.2.2.1,
    G₂.card_k0_gt, hgood₂.2.2.2.2.2.2.2, ?_⟩
  rw [G₂.archimedeanSign_eq, multiplierSign_eq_neg_one]

/-! ### Lemma 2.2: Prescribed components -/

theorem lemma_2_2_prescribe_proof
    {p n : ℕ} {Place : Type*} {Comp : Place → Type*}
    (inp : PrescribedComponentInput p n Place Comp)
    (tuple : ∀ v : Place, Comp v) :
    inp.realizedByAutomorphicLift tuple :=
  inp.bellovin_gee tuple (multiplierSign_eq_neg_one n)
    inp.seed_holds.1 inp.seed_holds.2
    (fun v => inp.kisin_zero_monodromy v (tuple v))
    (fun v => inp.dieulefait_freitas_pd v (tuple v))

/-! ### Proposition 3.1: Patching cycle calculation -/

theorem proposition_3_1_patch_proof
    {C₀ C_A F₀ F_A : Type*} [Fintype C₀] [Fintype C_A]
    [DecidableEq F₀] [DecidableEq F_A]
    (inp : PatchingCycleInput C₀ C_A F₀ F_A) :
    inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle := by
  rw [inp.specialization, inp.ringCycle_eq, inp.auxCycle_eq]
  have hrank : ∀ d : C₀ × C_A, inp.rank d = 1 := fun ⟨c₀, c_A⟩ =>
    inp.rank_on_support (c₀, c_A) (inp.full_support c₀ c_A)
  simp_rw [hrank, Nat.cast_one, one_smul]
  rw [Fintype.sum_prod_type]
  change (∑ c₀ : C₀, ∑ c_A : C_A, cycleProd (inp.localCompCycle c₀) (inp.auxCompCycle c_A)) =
    cycleProd (∑ c₀ : C₀, inp.localCompCycle c₀) (∑ c_A : C_A, inp.auxCompCycle c_A)
  rw [cycleProd_sum_left]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [cycleProd_sum_right]

/-! ### Theorem 1.1: Potentially crystalline geometric Breuil–Mézard -/

private lemma bm_embed_extracted_eq
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Dinv : Matrix SerreWt SerreWt ℤ)
    (hDinvL : Dinv * Matrix.of (fun b c => d.mult (d.liftParam b) c) = 1)
    (r : Rhobar) (σ : SerreWt) :
    cycleEmbed (d.auxCycle r)
      (∑ b : SerreWt, Dinv σ b • d.framedCycle r (d.liftParam b)) =
      d.patchedWtCycle r σ := by
  rw [cycleEmbed_finset_sum]
  simp_rw [cycleEmbed_smul, d.patching_identity]
  exact inv_matrix_recover_smul (Matrix.of fun b c => d.mult (d.liftParam b) c)
    Dinv hDinvL (d.patchedWtCycle r) σ

theorem theorem_1_1_stack_proof
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp) :
    ∃! Z : SerreWt → Cycle StackComp,
      (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ := by
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.lift_unitriangular
  let Z₀ : SerreWt → Cycle StackComp := fun σ =>
    ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b)
  have hpull_Z₀ : ∀ (r : Rhobar) (σ : SerreWt),
      d.pullback r (Z₀ σ) = ∑ b : SerreWt, Dinv σ b • d.framedCycle r (d.liftParam b) := by
    intro r σ
    change d.pullback r (∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, d.pullback_crys]
  have hj_Z₀ : ∀ (r : Rhobar) (σ : SerreWt),
      cycleEmbed (d.auxCycle r) (d.pullback r (Z₀ σ)) = d.patchedWtCycle r σ := by
    intro r σ
    rw [hpull_Z₀]
    exact bm_embed_extracted_eq d Dinv hDinvL r σ
  have hframed_eff : ∀ (r : Rhobar) (σ : SerreWt), Effective (d.pullback r (Z₀ σ)) := by
    intro r σ
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (d.auxCycle r) (d.auxCycle_eff r) (d.auxCycle_ne_zero r)
    rw [← hprop.2.1]
    rw [hj_Z₀]
    exact d.patchedWtCycle_eff r σ
  have hframed_eq : ∀ (r : Rhobar) (t : TypeParam),
      d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z₀ σ) := by
    intro r t
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (d.auxCycle r) (d.auxCycle_eff r) (d.auxCycle_ne_zero r)
    apply hprop.1
    rw [d.patching_identity, cycleEmbed_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cycleEmbed_smul, hj_Z₀]
  have hstack_eff : ∀ σ : SerreWt, Effective (Z₀ σ) := by
    intro σ c
    obtain ⟨r, x, htest⟩ := d.smooth_point_test c
    rw [← htest (Z₀ σ)]
    exact hframed_eff r σ x
  have hstack_eq : ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z₀ σ := by
    intro t
    ext c
    obtain ⟨r, x, htest⟩ := d.smooth_point_test c
    rw [← htest (d.stackCycle t), ← htest (∑ σ : SerreWt, d.mult t σ • Z₀ σ)]
    rw [d.pullback_crys, map_sum]
    simp_rw [map_zsmul]
    rw [hframed_eq r t]
  refine ⟨Z₀, ⟨hstack_eff, hstack_eq⟩, ?_⟩
  intro Z ⟨_, hZeq⟩
  funext σ
  change Z σ = ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b)
  simp_rw [hZeq]
  exact (inv_matrix_recover_smul D Dinv hDinvL Z σ).symm

theorem theorem_1_1_framed_proof
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ) :
    ∀ r : Rhobar,
      (∀ σ : SerreWt, Effective (d.pullback r (Z σ))) ∧
      ∀ t : TypeParam, d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z σ) := by
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.lift_unitriangular
  have hZ_formula : ∀ σ, Z σ = ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b) := by
    intro σ
    simp_rw [hZ.2]
    exact (inv_matrix_recover_smul D Dinv hDinvL Z σ).symm
  intro r
  constructor
  · intro σ
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (d.auxCycle r) (d.auxCycle_eff r) (d.auxCycle_ne_zero r)
    rw [← hprop.2.1, hZ_formula σ, map_sum]
    simp_rw [map_zsmul, d.pullback_crys]
    rw [bm_embed_extracted_eq d Dinv hDinvL r σ]
    exact d.patchedWtCycle_eff r σ
  · intro t
    rw [← d.pullback_crys, hZ.2 t, map_sum]
    refine Finset.sum_congr rfl fun σ _ => map_zsmul (d.pullback r) (d.mult t σ) (Z σ)

theorem theorem_1_1_numerical_proof
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ) :
    ∀ (r : Rhobar) (t : TypeParam),
      hsMult (d.compHS r) (d.framedCycle r t) =
        ∑ σ : SerreWt, d.mult t σ * hsMult (d.compHS r) (d.pullback r (Z σ)) := by
  intro r t
  rw [(theorem_1_1_framed_proof d Z hZ r).2 t, hsMult_finset_sum]
  refine Finset.sum_congr rfl fun σ _ => hsMult_smul (d.compHS r) (d.mult t σ) (d.pullback r (Z σ))

theorem section_3_3_any_mod_p_proof
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ)
    (r : Rhobar) (multV : SerreWt → ℤ) (patchedV : Cycle (FramedComp r × AuxComp r))
    (hV : patchedV = ∑ σ : SerreWt, multV σ • d.patchedWtCycle r σ) :
    patchedV = cycleEmbed (d.auxCycle r) (∑ σ : SerreWt, multV σ • d.pullback r (Z σ)) := by
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.lift_unitriangular
  have hZ_formula : ∀ σ, Z σ = ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b) := by
    intro σ
    simp_rw [hZ.2]
    exact (inv_matrix_recover_smul D Dinv hDinvL Z σ).symm
  rw [hV, cycleEmbed_finset_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cycleEmbed_smul, hZ_formula σ, map_sum]
  simp_rw [map_zsmul, d.pullback_crys]
  rw [bm_embed_extracted_eq d Dinv hDinvL r σ]

end BreuilMezard
