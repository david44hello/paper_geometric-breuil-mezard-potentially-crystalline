-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Nondegenerate joint-consistency witnesses for all interfaces in `BreuilMezard.Defs`

Constructs concrete, nondegenerate inhabitants of every interface structure in
`BreuilMezard.Defs`, avoiding empty indexing types, zero vector spaces, or
trivial `p`-subgroups:
- `GlobalizationCitedInputs` with the actual `Matrix.GeneralLinearGroup (Fin 1) (ZMod 5)`
  (`|GL₁(𝔽₅)| = 4`), nontrivial `GFZetaP ≠ ⊤`, and genuine compatible `restrict`;
- `OrderedLocalizationCitedInputs` with nonempty `InertPlace := Unit`;
- `PatchingCitedInputs` with nonempty `PlaceOther := Unit` and actual commutative
  rings `ℤ` in the projective system;
- `UnitaryWeightCitedInputs` with actual char-`5` local ring `S₀ := ZMod 5` and
  char-`0` integral domain `OE := ℤ` with `qLift = -1` (`-1 ≢ 1 mod 5`);
- `PurePointCitedInputs` with nontrivial 1-dimensional spaces `Vx = Veta = ℚ`,
  a genuine nonempty `WDString` (`m = 1`, `len = 1`), and partition `[1]`;
- `MonodromyRankCitedInputs` with actual `Localization.AtPrime` and `LocalizedModule`;
- `DivAlgModPWeight 5` with the nontrivial order-`5` normal `5`-subgroup
  `P ≃ C₅` inside `G = Multiplicative (ZMod 5) × (ZMod 5)ˣ` and `G ⧸ P ≃* (ZMod 5)ˣ`.
-/

@[expose] public section

namespace BreuilMezard

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Concrete witness for `CoprimeOddPrime 5 1` (`p = 5`, `n = 1`, `5 ∤ 2`). -/
lemma coprimeOddPrime_witness : CoprimeOddPrime 5 1 := by
  refine ⟨by norm_num, le_rfl, by norm_num⟩

/-- Concrete `CMGlobalizationState` with actual `GL₁(𝔽₅)` (`|GL₁(𝔽₅)| = 4`) and
nontrivial cyclotomic subgroup `GFZetaP ≠ ⊤`. -/
noncomputable def cmState_witness (d : ℕ) (hd : 0 < d) :
    CMGlobalizationState 5 1 (ZMod 5) ℤˣ where
  degFPlus := d
  degFPlus_pos := hd
  GFPlus := ℤˣ × (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5) × ℤˣ)
  compProj := MonoidHom.id ℤˣ
  r0 := MonoidHom.fst ℤˣ (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5) × ℤˣ)
  GF := (MonoidHom.fst ℤˣ (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5) × ℤˣ)).ker
  GF_eq_ker := rfl
  complexConj := (-1, (1, 1))
  eps_cc := -1
  eps_cc_eq := rfl
  FinPlaceAwayP := Unit
  inertiaAwayP _ := ⊥
  rbarC :=
    { toFun := fun x => x.1.2.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  GFZetaP :=
    { carrier := { x | x.1.2.2 = 1 }
      mul_mem' := fun ha hb => by change _ * _ = 1; rw [ha, hb, mul_one]
      one_mem' := rfl
      inv_mem' := fun ha => by change _⁻¹ = 1; rw [ha, inv_one] }
  card_k0_gt := by simp
  zeta_p_not_in_F := by
    intro h
    let z : (MonoidHom.fst ℤˣ (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5) × ℤˣ)).ker :=
      ⟨(1, (1, -1)), rfl⟩
    have hz : z ∈ (⊤ : Subgroup _) := trivial
    rw [← h] at hz
    have hbad : (-1 : ℤˣ) = 1 := hz
    exact absurd hbad (by decide)
  adequate := True
  adequate_holds := trivial
  splitsAboveP := True
  splitsAboveP_holds := trivial
  matchesLocal := True
  matchesLocal_holds := trivial
  r0_automorphic_cuspidal := True
  r0_crys_potDiag_above_p := True
  r0_crys_potDiag_above_p_holds := trivial

/-- Joint-consistency witness for `GlobalizationCitedInputs 5 1 (ZMod 5) ℤˣ`. -/
noncomputable def globalizationCitedInputs_witness :
    GlobalizationCitedInputs 5 1 (ZMod 5) ℤˣ where
  coprime := coprimeOddPrime_witness
  initial := cmState_witness 1 Nat.one_pos
  initial_unramified_away_p _ := bot_le
  initial_delta_cc := rfl
  initial_surj_on_GFZetaP g :=
    ⟨⟨(1, (g, 1)), rfl⟩, rfl, rfl⟩
  initial_cuspidal := trivial
  quadStep S := {
    next := { S with
      degFPlus := 2 * S.degFPlus
      degFPlus_pos := Nat.mul_pos (by decide) S.degFPlus_pos
    }
    deg_double := rfl
    restrict := MonoidHom.id _
    restrict_inj := Function.injective_id
    compProj_eq := rfl
    r0_compat := rfl
    cc_compat := rfl
    placeDown := id
    inertia_compat _ := by simp
    rbarC_compat _ _ := rfl
    disjoint_lifts x hx := ⟨x, hx, x.2, rfl⟩
    rbarC_abs_irred := True
    rbarC_abs_irred_of_full _ := trivial
    isobaric_split := False
    base_change_dichotomy h := Or.inl h
    isobaric_implies_reducible h := False.elim h
  }
  polarizedSeed _ := True
  blggt_car_seed _ _ _ _ _ _ := trivial

/-- Joint-consistency witness for `PrescribedComponentCitedInputs 5 1 Unit`. -/
noncomputable def prescribedComponentCitedInputs_witness :
    PrescribedComponentCitedInputs 5 1 Unit where
  coprime := coprimeOddPrime_witness
  degFPlus := 4
  four_dvd_deg := dvd_refl 4
  PstSpec _ := Unit
  crysLocus _ := Set.univ
  kisin_crys_closed _ := isClosed_univ
  dimAt _ _ := 0
  pureDim _ := 0
  dim_strict_mono _ A B hA _ _ _ hAB := by
    obtain ⟨x, hx⟩ := hA.1
    cases x
    have hAu : A = Set.univ := by
      ext y; cases y; exact ⟨fun _ => trivial, fun _ => hx⟩
    have hBu : B = Set.univ := Set.eq_univ_of_subset hAB.le (by rw [hAu])
    exact absurd (hAu.trans hBu.symm) hAB.ne
  kisin_pst_dim_le := fun _ _ _ => le_rfl
  kisin_crys_pure_dim := fun _ _ _ => rfl
  exists_irred_comp _ {A} _ := by
    refine ⟨Set.univ, ?_, Set.subset_univ A⟩
    refine ⟨⟨Set.univ_nonempty, ?_⟩, fun B _ _ => Set.subset_univ B⟩
    intro u v _ _ hu hv
    obtain ⟨x, _, hx⟩ := hu
    obtain ⟨y, _, hy⟩ := hv
    cases x; cases y
    exact ⟨(), trivial, hx, hy⟩
  isPotDiag _ _ := True
  df_thm_1_1 _ _ _ := trivial
  adequate_and_avoid := True
  hasSeed := True
  seed_holds := ⟨trivial, trivial⟩
  realizedByAutomorphicLift _ := True
  bg_thm_5_2_1 _ _ _ _ _ _ := trivial

/-- Joint-consistency witness for `OrderedLocalizationCitedInputs 5 1 (ZMod 5) (ZMod 5) Unit`
with nonempty `InertPlace := Unit`. -/
noncomputable def orderedLocalizationCitedInputs_witness :
    OrderedLocalizationCitedInputs 5 1 (ZMod 5) (ZMod 5) Unit where
  coprime := coprimeOddPrime_witness
  card_k0_gt := by simp
  q := Units.mk0 (2 : ZMod 5) (by decide)
  q_ne_one := by decide
  scale_k0 _ := 1
  descentData δ _ _ := {
    Summand := Unit
    mult _ := 1
    localTrace _ := 1
    InertPlace := Unit
    inertSphericalTrace _ := 1
    inert_trace_ne_zero _ := one_ne_zero
    splitAndInfTrace := 1
    splitAndInf_ne_zero := one_ne_zero
    trace_identity := by simp
    OE := ZMod 5
    red := RingHom.id (ZMod 5)
    emb := RingHom.id (ZMod 5)
    emb_inj := Function.injective_id
    alphaOE := δ
    alpha_red _ := rfl
    W := ZMod 5
    dim_eq_factorial := by simp
    scale _ := 1
    T _ := (δ 0 : ZMod 5) • LinearMap.id
    eigenfunc _ := LinearMap.id
    eigenfunc_spec w := by
      refine ⟨?_, fun j v => ?_⟩
      · intro h
        have := LinearMap.congr_fun h (1 : ZMod 5)
        simp at this
      · have hw : w 0 = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        simp [heckeTuple, hw]
  }

/-- Joint-consistency witness for `PatchingCitedInputs Unit Unit (fun _ => Unit) Unit Unit`
with nonempty `PlaceOther := Unit` and actual commutative ring `ℤ` projective system. -/
noncomputable def patchingCitedInputs_witness :
    PatchingCitedInputs Unit Unit (fun _ => Unit) Unit Unit where
  R_v0 := ℤ
  R_other _ := ℤ
  R_inf := ℤ
  locV0 := RingHom.id ℤ
  locOther _ := RingHom.id ℤ
  R_fin _ := ℤ
  trans _ := RingHom.id ℤ
  phi _ := RingHom.id ℤ
  phi_surj _ := Function.surjective_id
  phi_compat _ := rfl
  localCompCycle _ := Finsupp.single () 1
  auxCompCycle _ := Finsupp.single () 1
  ringCycle := Finsupp.single () 1
  ringCycle_eq := by simp
  auxCycle := Finsupp.single () 1
  auxCycle_eq := by simp
  GenPoint := Unit
  pointAtV0 _ := ()
  pointAtOther _ _ := ()
  liesOnComp _ _ := True
  regular_unique_comp _ d := by
    rcases d with ⟨⟨⟩, f⟩
    have hf : f = fun _ : Unit => () := funext fun _ => rfl
    subst hf
    simp
  inAugSupport _ := True
  inModuleSupport _ := True
  aug_point_in_supp _ _ _ _ := trivial
  LevelDatum _ := Unit
  levelTrans _ _ := ()
  levelAtV0 _ _ := ()
  levelAtOther _ _ _ := ()
  levelAtV0_compat _ _ := rfl
  levelAtOther_compat _ _ := rfl
  realized_at_level _ c_A _ := ⟨(), rfl, funext fun _ => rfl⟩
  ceggps_aug_of_thread _ _ _ _ _ := ⟨(), trivial, rfl, funext fun _ => rfl⟩
  rank _ := 1
  ceggps_rank_on_support _ _ := rfl
  ceggps_rank_off_support _ h := absurd trivial h
  patchedCycle := cycleProd (Finsupp.single () 1) (Finsupp.single () 1)
  eg14_specialization := by simp

/-- Joint-consistency witness for `CrystallineBMCitedInputs`. -/
noncomputable def crystallineBMCitedInputs_witness :
    CrystallineBMCitedInputs (Fin 1) (Fin 1) Unit Unit (fun _ => Unit) (fun _ => Unit) where
  p := 5
  n := 1
  coprime := coprimeOddPrime_witness
  mult _ _ := 1
  liftParam x := x
  ghs_lift_unitriangular := ⟨fun _ => rfl, fun i j h => by omega⟩
  stackCycle _ := Finsupp.single () 1
  framedCycle _ _ := Finsupp.single () 1
  auxLen _ _ := 1
  auxLen_pos_exists _ := ⟨(), Nat.one_pos⟩
  patchedWtLen _ _ _ := 1
  PlaceOther _ := Unit
  C₀ _ _ := Unit
  C_other _ _ := Unit
  patchData _ _ := patchingCitedInputs_witness
  patchData_ring _ _ := rfl
  patchData_aux _ _ := by
    simp [patchingCitedInputs_witness, cycleOfLengths]
  exactness_patched _ _ := by
    ext ⟨a, b⟩
    cases a; cases b
    simp [patchingCitedInputs_witness, cycleOfLengths, cycleProd]
  pullback _ := AddMonoidHom.id _
  eg23_pullback_crys _ _ := rfl
  eg23_smooth_atlas_point c := ⟨(), c, by simp, fun c' h => (h (Subsingleton.elim c' c)).elim⟩
  compHS _ _ := 1
  compHS_pos _ _ := Nat.one_pos

/-- Joint-consistency witness for `UnitaryWeightCitedInputs (Fin 1) (fun _ => Fin 1)`
with actual char-`5` Noetherian local ring `S₀ := ZMod 5` and char-`0` domain `OE := ℤ`. -/
noncomputable def unitaryWeightCitedInputs_witness :
    UnitaryWeightCitedInputs (Fin 1) (fun _ => Fin 1) where
  p := 5
  n := 1
  coprime := coprimeOddPrime_witness
  S₀ := ZMod 5
  augIdeal := ⊥
  augIdeal_le_max := bot_le
  PatchedPiece _ := Fin 1 → ZMod 5
  rankPiece _ := 1
  piece_free_equiv _ := LinearEquiv.refl (ZMod 5) _
  AutoSpace _ := (Fin 1 → ZMod 5) ⧸ ((⊥ : Ideal (ZMod 5)) • (⊤ : Submodule (ZMod 5) (Fin 1 → ZMod 5)))
  eg14_aug_quotient_equiv _ := LinearEquiv.refl (ZMod 5) _
  OE := ℤ
  kE := ZMod 5
  redHom := Int.castRingHom (ZMod 5)
  qLift := (-1 : ℤˣ)
  q_red_ne_one := by decide
  frobEigen _ := 1
  scalar_res_frob := ⟨1, one_ne_zero, fun _ => by simp⟩
  localD _ := 1
  ghs_localD_unitriangular _ := ⟨fun _ => by simp, fun i j h => by omega⟩
  localMu _ _ := 1
  localMu_nonneg _ _ := zero_le_one
  inLocalSupp _ _ := True
  eg23_localMu_pos_iff _ _ := ⟨fun _ => trivial, fun _ => zero_lt_one⟩
  localRingE _ _ := 1
  local_bm_formula _ b := by
    fin_cases b
    simp [Matrix.one_apply]
  eg14_patching_mult_of_irred _ b := by
    have hb : b = fun _ => 0 := funext fun i => Fin.eq_zero (b i)
    subst hb
    simp [tensorMatrix, Matrix.one_apply]
    decide

/-- Nondegenerate joint-consistency witness for `PurePointCitedInputs ℚ ℚ Unit`
with nontrivial 1-dimensional spaces `Vx = Veta = ℚ`, a genuine `WDString` (`m = 1`,
`len = 1`), and nontrivial partition `[1]`. -/
noncomputable def purePointCitedInputs_witness : PurePointCitedInputs ℚ ℚ Unit where
  Vx := ℚ
  projX := {
    N := 0
    proj _ := LinearMap.id
    proj_idemp _ := rfl
    proj_orthog _ _ h := absurd (Subsingleton.elim _ _) h
    proj_sum_one := by simp
    proj_comm_N _ := by simp
  }
  Veta := ℚ
  projEta := {
    N := 0
    proj _ := LinearMap.id
    proj_idemp _ := rfl
    proj_orthog _ _ h := absurd (Subsingleton.elim _ _) h
    proj_sum_one := by simp
    proj_comm_N _ := by simp
  }
  Ueta := LinearMap.id
  qEta := Units.mk0 (2 : ℚ) (by norm_num)
  Seta := {1}
  eta_comm := by simp
  eta_split := by
    rw [eq_top_iff]
    intro v _
    refine Submodule.mem_iSup_of_mem (1 : ℚ) (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self 1) ?_)
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simp⟩
  q := Units.mk0 (2 : ℚ) (by norm_num)
  v := fun x => Real.log |((x : ℚ) : ℝ)|
  w := 0
  m := 1
  strings _ := ⟨1, 1, Nat.one_pos⟩
  S := {1}
  pure := by
    refine ⟨?_, ?_, fun _ => by simp⟩
    · intro x y
      simp only [Units.val_mul, Rat.cast_mul, abs_mul]
      have hx : |((x : ℚ) : ℝ)| ≠ 0 := by
        simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero]
        exact x.ne_zero
      have hy : |((y : ℚ) : ℝ)| ≠ 0 := by
        simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero]
        exact y.ne_zero
      exact Real.log_mul hx hy
    · change 0 < Real.log |(((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) : ℝ)|
      have h2 : |(((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) : ℝ)| = 2 := by norm_num
      rw [h2]
      exact Real.log_pos (by norm_num)
  support_covers _ k hk := by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hk)
    subst hk0
    simp
  dimInert _ := 1
  dimInert_pos _ := Nat.one_pos
  Q_x _ := [1]
  Q_eta _ := [1]
  part_x _ := ⟨List.pairwise_singleton _ _, fun b hb => by
    rw [List.mem_singleton.mp hb]; exact Nat.one_pos⟩
  part_eta _ := ⟨List.pairwise_singleton _ _, fun b hb => by
    rw [List.mem_singleton.mp hb]; exact Nat.one_pos⟩
  mult_dim_eq _ := rfl
  isotypic_rank_x i _ := by
    cases i with
    | zero =>
      change Module.finrank ℚ (LinearMap.range (LinearMap.id : Module.End ℚ ℚ)) = 1 * powerRanks [1] 0
      rw [LinearMap.range_id, finrank_top, Module.finrank_self]
      simp [powerRanks]
    | succ j =>
      have h0 : ((0 : Module.End ℚ ℚ) ^ (j + 1)) ∘ₗ LinearMap.id = 0 := by
        rw [zero_pow (Nat.succ_ne_zero j), LinearMap.zero_comp]
      rw [h0, LinearMap.range_zero, finrank_bot]
      simp [powerRanks]
  isotypic_rank_eta i _ := by
    cases i with
    | zero =>
      change Module.finrank ℚ (LinearMap.range (LinearMap.id : Module.End ℚ ℚ)) = 1 * powerRanks [1] 0
      rw [LinearMap.range_id, finrank_top, Module.finrank_self]
      simp [powerRanks]
    | succ j =>
      have h0 : ((0 : Module.End ℚ ℚ) ^ (j + 1)) ∘ₗ LinearMap.id = 0 := by
        rw [zero_pow (Nat.succ_ne_zero j), LinearMap.zero_comp]
      rw [h0, LinearMap.range_zero, finrank_bot]
      simp [powerRanks]
  semicont_inert _ _ := le_rfl
  sylvester_gcd_semicont i hi := by
    unfold genEigenspaceGcd
    simp only [Finset.sum_singleton]
    have hneq : (((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ i * 1 ≠ 1 := by
      rw [mul_one]
      have hlt : ((((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ)) < 1 := by norm_num
      have hpos : (0 : ℚ) ≤ (((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) := by norm_num
      have hpow : ((((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ)) ^ i < 1 :=
        pow_lt_one₀ hpos hlt (by omega)
      exact ne_of_lt hpow
    have hbot : Module.End.maxGenEigenspace (LinearMap.id : Module.End ℚ ℚ)
        ((((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ i * 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [Module.End.mem_maxGenEigenspace] at hv
      obtain ⟨k, hk⟩ := hv
      have hsub_ne : (1 : ℚ) - (((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ i * 1 ≠ 0 :=
        sub_ne_zero.mpr hneq.symm
      have hpow_app : ∀ m : ℕ,
          (((LinearMap.id : Module.End ℚ ℚ) -
            ((((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ i * 1) • (1 : Module.End ℚ ℚ)) ^ m) v =
          ((1 - (((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ i * 1) ^ m) • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', Module.End.mul_apply, ihm, map_smul]
          simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
            Module.End.one_apply, smul_eq_mul]
          ring
      rw [hpow_app k] at hk
      exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k hsub_ne)
    rw [hbot, finrank_bot, min_eq_right (Nat.zero_le _)]
    exact Nat.zero_le _
  frob_ss_rank i hi := by
    have h0 : (0 : Module.End ℚ ℚ) ^ i = 0 := zero_pow (by omega)
    rw [h0, LinearMap.range_zero, finrank_bot]
    have hsub : 1 - i = 0 := by omega
    simp [stringRankPow, hsub]

/-- Joint-consistency witness for `MonodromyRankCitedInputs ℚ ℚ Unit (Fin 1) Unit`
using actual `Localization.AtPrime` and `LocalizedModule`. -/
noncomputable def monodromyRankCitedInputs_witness :
    MonodromyRankCitedInputs ℚ ℚ Unit (Fin 1) Unit where
  Sinf := ℚ
  B := ℚ
  MP _ := ℚ
  primeOf _ := ⊥
  supported _ := True
  supp_contains_ann _ _ := by
    refine le_trans (iInf_le _ (0 : Fin 1)) ?_
    intro x hx
    rw [Module.mem_annihilator] at hx
    have h1 := hx (1 : ℚ)
    simp only [smul_eq_mul, mul_one] at h1
    exact Ideal.mem_bot.mpr h1
  supp_inj_Sinf _ _ := RingHom.injective _
  augPrime := ⊥
  H _ _ := 1
  Q_of _ := 0
  toTuple _ := 0
  rank _ _ := 1
  rank_off_support _ _ h := absurd trivial h
  at_lying_over_point _ _ y hy _ := by
    let q_y : Ideal ℚ := y.comap (Ideal.Quotient.mk (⊥ : Ideal ℚ))
    have hqy_prime : q_y.IsPrime := hy.comap (Ideal.Quotient.mk (⊥ : Ideal ℚ))
    have hqy_bot : q_y = ⊥ := Ideal.eq_bot_of_prime q_y
    -- `Localization.AtPrime q_y` over `ℚ` is a field (`IsDomain` + isomorphic to `ℚ`)
    have eLoc : ℚ ≃+* Localization.AtPrime q_y :=
      RingEquiv.ofBijective (algebraMap ℚ (Localization.AtPrime q_y)) (by
        constructor
        · exact RingHom.injective _
        · intro z
          obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q_y.primeCompl z
          have hs0 : (s : ℚ) ≠ 0 := by
            intro h0
            have hmem : (0 : ℚ) ∈ q_y.primeCompl := h0 ▸ s.2
            exact hmem q_y.zero_mem
          refine ⟨a * (s : ℚ)⁻¹, ?_⟩
          have h1 : algebraMap ℚ (Localization.AtPrime q_y) (a * (s : ℚ)⁻¹) *
              algebraMap ℚ (Localization.AtPrime q_y) s =
              z * algebraMap ℚ (Localization.AtPrime q_y) s := by
            rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one, hs]
          exact IsLocalization.map_units (Localization.AtPrime q_y) s |>.mul_right_cancel h1)
    have instDomLoc : IsDomain (Localization.AtPrime q_y) := eLoc.symm.toMulEquiv.isDomain ℚ
    let instAlgQ : Algebra (Localization.AtPrime q_y) ℚ := eLoc.symm.toRingHom.toAlgebra
    have instFracQ : IsFractionRing (Localization.AtPrime q_y) ℚ :=
      { map_units := fun ⟨a, ha⟩ => by
          change IsUnit (eLoc.symm a)
          apply isUnit_iff_ne_zero.mpr
          intro h0
          have ha0 : a = 0 := eLoc.symm.injective (h0.trans (map_zero eLoc.symm).symm)
          have hne0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
          exact hne0 ha0
        surj := fun q => ⟨⟨eLoc q, 1⟩, by
          change q * eLoc.symm 1 = eLoc.symm (eLoc q)
          simp⟩
        exists_of_eq := fun {a b} h => ⟨1, by
          have hab : a = b := eLoc.symm.injective h
          simp [hab]⟩ }
    -- `Localization.AtPrime q_y ≃ₗ[Loc] LocalizedModule q_y.primeCompl ℚ` via `r ↦ r • (1 / 1)`
    let gen : LocalizedModule q_y.primeCompl ℚ := LocalizedModule.mk 1 1
    let φ : Localization.AtPrime q_y →ₗ[Localization.AtPrime q_y] LocalizedModule q_y.primeCompl ℚ :=
      LinearMap.toSpanSingleton (Localization.AtPrime q_y) _ gen
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro r₁ r₂
        refine Localization.induction_on₂ r₁ r₂ ?_
        intro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
        have h1 : LocalizedModule.mk ((a₁ : ℚ) * (1 : ℚ)) (s₁ * (1 : q_y.primeCompl)) =
            LocalizedModule.mk ((a₂ : ℚ) * (1 : ℚ)) (s₂ * (1 : q_y.primeCompl)) := by
          change Localization.mk a₁ s₁ • LocalizedModule.mk (1 : ℚ) (1 : q_y.primeCompl) =
            Localization.mk a₂ s₂ • LocalizedModule.mk (1 : ℚ) (1 : q_y.primeCompl) at h
          rwa [LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk] at h
        simp only [mul_one] at h1
        obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h1
        apply Localization.mk_eq_mk_iff.mpr
        rw [Localization.r_iff_exists]
        refine ⟨u, ?_⟩
        change (u : ℚ) * ((s₂ : ℚ) * a₁) = (u : ℚ) * ((s₁ : ℚ) * a₂) at hu
        exact hu
      · intro x
        refine LocalizedModule.induction_on (fun a s => ?_) x
        refine ⟨Localization.mk a s, ?_⟩
        change Localization.mk a s • LocalizedModule.mk (1 : ℚ) 1 = LocalizedModule.mk a s
        rw [LocalizedModule.mk_smul_mk]
        simp
    let eMod : LocalizedModule q_y.primeCompl ℚ ≃ₗ[Localization.AtPrime q_y] Localization.AtPrime q_y :=
      (LinearEquiv.ofBijective φ hφ_bij).symm
    have instFinLoc : ∀ _ : Fin 1, Module.Finite (Localization.AtPrime q_y)
        (LocalizedModule q_y.primeCompl ℚ) := fun _ => Module.Finite.equiv eMod.symm
    refine ⟨instDomLoc, ℚ, inferInstance, instAlgQ, instFracQ,
      instFinLoc, purePointCitedInputs_witness, ?_, ?_, ?_, rfl⟩
    · intro _
      refine ⟨0, Fin.elim0, ?_, fun k => Fin.elim0 k⟩
      ext x
      simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · intro hx; subst hx; exact not_isUnit_zero
      · intro hnu
        by_contra hx0
        have hq0 : eLoc.symm x ≠ 0 := fun h => hx0 (eLoc.symm.injective (h.trans (map_zero _).symm))
        have hu : IsUnit (eLoc.symm x) := isUnit_iff_ne_zero.mpr hq0
        have hu' : IsUnit (eLoc (eLoc.symm x)) := hu.map eLoc.toRingHom
        rw [RingEquiv.apply_symm_apply] at hu'
        exact hnu hu'
    · intro _
      let eT : TensorProduct (Localization.AtPrime q_y) ℚ
            (LocalizedModule q_y.primeCompl ℚ) ≃ₗ[ℚ] ℚ :=
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eMod).trans
          (TensorProduct.AlgebraTensorModule.rid (Localization.AtPrime q_y) ℚ ℚ)
      rw [LinearEquiv.finrank_eq eT, Module.finrank_self]
    · intro _
      let kLoc := IsLocalRing.ResidueField (Localization.AtPrime q_y)
      let eT : TensorProduct (Localization.AtPrime q_y) kLoc
            (LocalizedModule q_y.primeCompl ℚ) ≃ₗ[kLoc] kLoc :=
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl kLoc kLoc) eMod).trans
          (TensorProduct.AlgebraTensorModule.rid (Localization.AtPrime q_y) kLoc kLoc)
      rw [LinearEquiv.finrank_eq eT, Module.finrank_self]

/-- Joint-consistency witness for `MonodromyBoundCitedInputs`. -/
noncomputable def monodromyBoundCitedInputs_witness :
    MonodromyBoundCitedInputs ℚ ℚ Unit (Fin 1) Unit Unit Unit where
  rankData := monodromyRankCitedInputs_witness
  instDecSupp _ := isTrue trivial
  shotton_H_unitriangular := ⟨fun _ => by simp [monodromyRankCitedInputs_witness],
    fun i j h => by omega⟩
  minType := 0
  shotton_min_pos _ := Nat.one_pos
  compLen _ _ := 1
  compLen_pos_exists _ := ⟨((), ()), Nat.one_pos⟩
  auxLen _ := 1
  auxLen_pos_exists := ⟨(), Nat.one_pos⟩
  typeCycle _ := Finsupp.single () 1
  ringCycleQ _ := Finsupp.single () 1
  eg14_spec_MP _ := by
    ext ⟨a, b⟩
    cases a; cases b
    simp [monodromyRankCitedInputs_witness, cycleOfLengths, cycleEmbed, cycleProd]
  eg14_spec_RQ Q := by
    fin_cases Q
    ext ⟨a, b⟩
    cases a; cases b
    simp [monodromyRankCitedInputs_witness, cycleOfLengths, cycleEmbed, cycleProd]
  hasAugPointOn _ := True
  lyingOver_gives_augPoint _ _ := trivial
  augPoint_type_supp _ _ := ⟨0, fun _ _ => trivial⟩

/-- Nondegenerate joint-consistency witness for `DivAlgModPWeight 5`:
nontrivial order-`5` normal `5`-subgroup `P = ker snd ≃ C₅` inside
`G = Multiplicative (ZMod 5) × (ZMod 5)ˣ`, quotient `G ⧸ P ≃* (ZMod 5)ˣ`,
acting on `V = ZMod 5` by the nontrivial character `(a, u) ↦ u`. -/
noncomputable def divAlgModPWeight_witness : DivAlgModPWeight 5 where
  G := Multiplicative (ZMod 5) × (ZMod 5)ˣ
  P := (MonoidHom.snd (Multiplicative (ZMod 5)) (ZMod 5)ˣ).ker
  isPGroup_P := by
    intro ⟨⟨a, u⟩, hu⟩
    have hu1 : u = 1 := hu
    subst hu1
    refine ⟨1, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change a ^ 5 = 1
      have h5 : (5 : ℕ) • Multiplicative.toAdd a = 0 := by
        rw [nsmul_eq_mul]
        have hz : ((5 : ℕ) : ZMod 5) = 0 := by decide
        rw [hz, zero_mul]
      exact h5
    · simp
  kD := ZMod 5
  quotEquiv :=
    QuotientGroup.quotientKerEquivOfSurjective
      (MonoidHom.snd (Multiplicative (ZMod 5)) (ZMod 5)ˣ)
      (fun u => ⟨(1, u), rfl⟩)
  𝔽 := ZMod 5
  V := ZMod 5
  rep :=
    { toFun := fun g => ((g.2 : ZMod 5) • LinearMap.id)
      map_one' := by ext; simp
      map_mul' := fun g₁ g₂ => by ext; simp [mul_comm] }
  irred W _ := by
    by_cases h : W = ⊥
    · exact Or.inl h
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      have : x = (x * y⁻¹) • y := by simp [mul_assoc, inv_mul_cancel₀ hy0]
      rw [this]
      exact W.smul_mem _ hy
  has_eigenvec g := ⟨(g.2 : ZMod 5), (1 : ZMod 5), one_ne_zero, by simp⟩

/-- Joint-consistency witness for `DivisionAlgebraCitedInputs`. -/
noncomputable def divisionAlgebraCitedInputs_witness :
    DivisionAlgebraCitedInputs 5 ℚ ℚ Unit (Fin 1) Unit Unit Unit Unit where
  monoOf _ := monodromyBoundCitedInputs_witness
  qDS _ := 0
  transferDS _ := Finsupp.single () 1
  dotto_thm_5_3 _ Hinv hinv := by
    unfold virtualCycleB
    have hH : Matrix.of (fun P Q : Fin 1 =>
        ((monodromyBoundCitedInputs_witness).rankData.H P Q : ℤ)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [monodromyBoundCitedInputs_witness, monodromyRankCitedInputs_witness]
    rw [hH, mul_one] at hinv
    subst hinv
    simp [monodromyBoundCitedInputs_witness]
  transferModP _ := Finsupp.single () 1
  dotto_teichmuller_of_character _ _ _ := ⟨(), rfl⟩

end BreuilMezard
