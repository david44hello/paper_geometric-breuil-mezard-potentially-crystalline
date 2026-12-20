-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Patching
public import BreuilMezard.Proofs.WeightsCycles
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity witnesses for all interface structures

Constructs explicit concrete inhabitants of every interface structure in
`BreuilMezard.Defs.WeilDeligne` and `BreuilMezard.Defs.Patching`, verifying
that no theorem hypothesis is vacuous.
-/

@[expose] public section

namespace BreuilMezard

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Witness for `CoprimeOddPrime 5 1` (`p = 5`, `n = 1`, `5 ∤ 2`). -/
lemma coprimeOddPrime_witness : CoprimeOddPrime 5 1 := by
  refine ⟨by norm_num, le_rfl, by norm_num⟩

/-- Non-vacuity witness for `GlobalizationInput 5 1 (ZMod 5)`. -/
noncomputable def globalizationInput_witness : GlobalizationInput 5 1 (ZMod 5) where
  coprime := coprimeOddPrime_witness
  initial := {
    degFPlus := 1
    degFPlus_pos := Nat.one_pos
    unramifiedAtFinite := True
    splitsAboveP := True
    matchesLocal := True
    unramifiedOutsideP := True
    fullImage := True
    adequate := True
    cyclotomicAvoidance := True
    card_k0_gt := by simp
    hasPotDiagSeed := True
    archimedeanSign := multiplierSign 1
    archimedeanSign_eq := rfl
  }
  initial_good := ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  quadraticEnlarge G := { G with
    degFPlus := 2 * G.degFPlus
    degFPlus_pos := Nat.mul_pos (by decide) G.degFPlus_pos
  }
  enlarge_deg _ := rfl
  enlarge_preserves _ h := h

/-- Non-vacuity witness for `PrescribedComponentInput 5 1 Unit (fun _ => Unit)`. -/
def prescribedComponentInput_witness :
    PrescribedComponentInput 5 1 Unit (fun _ => Unit) where
  coprime := coprimeOddPrime_witness
  degFPlus := 4
  four_dvd_deg := dvd_refl 4
  adequate_and_avoid := True
  hasSeed := True
  seed_holds := ⟨trivial, trivial⟩
  isPstComponent _ _ := True
  isPotDiag _ _ := True
  kisin_zero_monodromy _ _ := trivial
  dieulefait_freitas_pd _ _ := trivial
  realizedByAutomorphicLift _ := True
  bellovin_gee _ _ _ _ _ _ := trivial

/-- Non-vacuity witness for `OrderedLocalizationInput 5 1 (ZMod 5) Unit`. -/
noncomputable def orderedLocalizationInput_witness :
    OrderedLocalizationInput 5 1 (ZMod 5) Unit where
  coprime := coprimeOddPrime_witness
  card_k0_gt := by simp
  q := Units.mk0 (2 : ZMod 5) (by decide)
  q_ne_one := by decide
  scale _ := 1
  goodLocalization _ _ _ := True
  descent_and_localize _ _ _ := ⟨1, fun _ => trivial⟩

/-- Non-vacuity witness for `PatchingCycleInput Unit Unit Unit Unit`. -/
noncomputable def patchingCycleInput_witness :
    PatchingCycleInput Unit Unit Unit Unit where
  localCompCycle _ := Finsupp.single () 1
  auxCompCycle _ := Finsupp.single () 1
  ringCycle := Finsupp.single () 1
  ringCycle_eq := by simp
  auxCycle := Finsupp.single () 1
  auxCycle_eq := by simp
  supported _ := True
  rank _ := 1
  rank_on_support _ _ := rfl
  rank_off_support _ h := absurd trivial h
  full_support _ _ := trivial
  patchedCycle := cycleProd (Finsupp.single () 1) (Finsupp.single () 1)
  specialization := by simp

/-- Non-vacuity witness for `CrystallineBMData` on a 1-weight, 1-component model. -/
noncomputable def crystallineBMData_witness :
    CrystallineBMData (Fin 1) (Fin 1) Unit Unit (fun _ => Unit) (fun _ => Unit) where
  p := 5
  n := 1
  coprime := coprimeOddPrime_witness
  mult _ _ := 1
  liftParam x := x
  lift_unitriangular := ⟨fun _ => rfl, fun i j h => by omega⟩
  stackCycle _ := Finsupp.single () 1
  framedCycle _ _ := Finsupp.single () 1
  auxCycle _ := Finsupp.single () 1
  auxCycle_eff _ c := by
    cases c
    simp
  auxCycle_ne_zero _ h := by
    have := congr_fun (congr_arg DFunLike.coe h) ()
    simp at this
  patchedWtCycle _ _ := cycleEmbed (Finsupp.single () 1) (Finsupp.single () 1)
  patchedWtCycle_eff _ _ c := by
    rcases c with ⟨⟨⟩, ⟨⟩⟩
    rw [cycleEmbed_apply]
    simp
  patching_identity _ _ := by simp
  pullback _ := AddMonoidHom.id _
  pullback_crys _ _ := rfl
  smooth_point_test c := ⟨(), c, fun _ => rfl⟩
  compHS _ _ := 1
  compHS_pos _ _ := Nat.one_pos

/-- Non-vacuity witness for `UnitaryWeightData (Fin 1) (fun _ => Fin 1)`. -/
def unitaryWeightData_witness :
    UnitaryWeightData (Fin 1) (fun _ => Fin 1) where
  p := 5
  n := 1
  coprime := coprimeOddPrime_witness
  localD _ := 1
  localD_unitriangular _ := ⟨fun _ => by simp, fun i j h => by omega⟩
  localMu _ _ := 1
  localMu_nonneg _ _ := zero_le_one
  inLocalSupp _ _ := True
  localMu_pos_iff _ _ := ⟨fun _ => trivial, fun _ => zero_lt_one⟩
  localRingE _ _ := 1
  local_bm_formula _ b := by
    fin_cases b
    simp [Matrix.one_apply]
  patchedE _ := 1
  spaceNonzero _ := True
  spaceNonzero_iff _ := ⟨fun _ => zero_lt_one, fun _ => trivial⟩
  global_patching_mult b := by
    have hb : b = fun _ => 0 := funext fun i => Fin.eq_zero (b i)
    subst hb
    simp [tensorMatrix, Matrix.one_apply]
    decide

/-- Non-vacuity witness for `PurePointData ℚ Unit` with genuine real log-norm `log |(x : ℝ)|`. -/
noncomputable def purePointData_witness : PurePointData ℚ Unit where
  q := Units.mk0 (2 : ℚ) (by norm_num)
  v := fun x => Real.log |((x : ℚ) : ℝ)|
  w := 0
  m := 0
  strings := Fin.elim0
  S := ∅
  pure := by
    refine ⟨?_, ?_, fun t => Fin.elim0 t⟩
    · intro x y
      simp only [Units.val_mul, Rat.cast_mul, abs_mul]
      have hx : |((x : ℚ) : ℝ)| ≠ 0 := by
        simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero]
        exact x.ne_zero
      have hy : |((y : ℚ) : ℝ)| ≠ 0 := by
        simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero]
        exact y.ne_zero
      exact Real.log_mul hx hy
    · simp only [Units.val_mk0, Rat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.log_pos (by norm_num)
  support_covers t := Fin.elim0 t
  dimInert _ := 1
  dimInert_pos _ := Nat.one_pos
  Q_x _ := []
  Q_eta _ := []
  part_x _ := ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
  part_eta _ := ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
  mult_dim_eq _ := rfl
  rankX _ := 0
  rankEta _ := 0
  gcdX _ := 0
  gcdEta _ := 0
  split_x _ := by simp [powerRanks]
  split_eta _ := by simp [powerRanks]
  semicont_inert _ _ := le_refl _
  rank_le_gcd_eta _ _ := le_refl _
  gcd_semicont _ _ := le_refl _
  pure_realizes_rank _ _ := by simp [stringRankPow]
  pure_realizes_gcd _ _ := by simp [stringGcdDeg]

/-- Non-vacuity witness for `MonodromyRankInput ℚ Unit Unit Unit`. -/
noncomputable def monodromyRankInput_witness : MonodromyRankInput ℚ Unit Unit Unit where
  H _ _ := 1
  Q_of _ := ()
  supported _ := True
  rank _ _ := 1
  toTuple _ := ()
  rank_off_support _ _ h := absurd trivial h
  augmentation_point _ _ := ⟨purePointData_witness, fun _ => 1, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Non-vacuity witness for `MonodromyBoundData (Fin 1) Unit Unit Unit`. -/
noncomputable def monodromyBoundData_witness :
    MonodromyBoundData (Fin 1) Unit Unit Unit where
  H := 1
  H_unitriangular := ⟨fun _ => by simp, fun i j h => by omega⟩
  Q_of _ := 0
  supported := {()}
  compCycle _ := cycleEmbed (Finsupp.single () 1) (Finsupp.single () 1)
  compCycle_eff _ c := by
    rcases c with ⟨⟨⟩, ⟨⟩⟩
    rw [cycleEmbed_apply]
    simp
  compCycle_ne_zero _ h := by
    have hpt := congr_fun (congr_arg DFunLike.coe h) ((), ())
    rw [cycleEmbed_apply] at hpt
    simp at hpt
  auxCycle := Finsupp.single () 1
  auxCycle_eff c := by
    cases c
    simp
  auxCycle_ne_zero h := by
    have := congr_fun (congr_arg DFunLike.coe h) ()
    simp at this
  typeCycle _ := Finsupp.single () 1
  ringCycleQ _ := Finsupp.single () 1
  patched_type_eq P := by
    fin_cases P
    simp [Matrix.one_apply]
  ring_Q_eq Q := by
    fin_cases Q
    simp

/-- Non-vacuity witness for `DivisionAlgebraData (Fin 1) Unit Unit Unit Unit Unit`. -/
noncomputable def divisionAlgebraData_witness :
    DivisionAlgebraData (Fin 1) Unit Unit Unit Unit Unit where
  monoOf _ := monodromyBoundData_witness
  qDS _ := 0
  transferModP _ := Finsupp.single () 1
  transferDS _ := Finsupp.single () 1
  dotto_transfer_eq _ Hinv hinv := by
    unfold virtualCycleB
    have h1 : Hinv = 1 := by
      simpa [monodromyBoundData_witness] using hinv
    subst h1
    simp [monodromyBoundData_witness]
  teichmuller_lift _ := ⟨(), rfl⟩

end BreuilMezard
