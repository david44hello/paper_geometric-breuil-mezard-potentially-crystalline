-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Weights
public import BreuilMezard.Defs.Cycles
public import BreuilMezard.Defs.AuxLocalization
public import BreuilMezard.Defs.WeilDeligne

/-!
# Arithmetic-geometric interfaces for Breuil–Mézard, patching, and monodromy

Structured explicit hypotheses separating two kinds of inputs (zero custom axioms):
1. Cited external theorems absent from Mathlib (EG14, EG23, GHS, CEGGPS, Kisin,
   Bellovin–Gee, Dieulefait–Freitas, Labesse, Caraiani, Shotton, Pyvovarov, Allen,
   Dotto, BLGGT, BLGHT, Thorne, DG, TY).
2. Unformalized arithmetic-geometric and patching bridge steps of the paper itself
   (such as `full_support`, `patching_identity`, `global_patching_mult`,
   `augmentation_point`, `patched_type_eq`, support identifications `hmin`/`hdet₁`/`hdet₂`,
   module finiteness in Lemma 5.3, and the number-field construction in Lemma 2.1).
-/

@[expose] public section

namespace BreuilMezard

/-! ### Section 2: Globalization, prescribed components, and auxiliary localization -/

/-- Properties of a split CM globalization `(F, F^+, r̄, r^0)` of a local residual
representation `s̄ : G_K → GL_n(F̄_p)` as in Lemma 2.1. -/
structure GlobalCMData (p n : ℕ) (k₀ : Type*) [Field k₀] [Fintype k₀] where
  degFPlus : ℕ
  degFPlus_pos : 0 < degFPlus
  unramifiedAtFinite : Prop
  splitsAboveP : Prop
  matchesLocal : Prop
  unramifiedOutsideP : Prop
  fullImage : Prop
  adequate : Prop
  cyclotomicAvoidance : Prop
  card_k0_gt : 3 * n < Fintype.card k₀
  hasPotDiagSeed : Prop
  archimedeanSign : ℤˣ
  archimedeanSign_eq : archimedeanSign = multiplierSign n

/-- Input for Lemma 2.1: initial globalization from EG23 Thm 6.4.4 + EG14 Appendix A +
DG Thm 1, together with the quadratic base-change step doubling `[F^+ : ℚ]` while
preserving splitting above `p`, image, adequacy, cyclotomic avoidance, and polarized
potentially diagonalizable cuspidal automorphy (BLGGT Thm 2.1.1(2), Caraiani Thm 1.1). -/
structure GlobalizationInput (p n : ℕ) (k₀ : Type*) [Field k₀] [Fintype k₀] where
  coprime : CoprimeOddPrime p n
  initial : GlobalCMData p n k₀
  initial_good :
    initial.unramifiedAtFinite ∧ initial.splitsAboveP ∧ initial.matchesLocal ∧
    initial.unramifiedOutsideP ∧ initial.fullImage ∧ initial.adequate ∧
    initial.cyclotomicAvoidance ∧ initial.hasPotDiagSeed
  quadraticEnlarge : GlobalCMData p n k₀ → GlobalCMData p n k₀
  enlarge_deg : ∀ G, (quadraticEnlarge G).degFPlus = 2 * G.degFPlus
  enlarge_preserves : ∀ G,
    (G.unramifiedAtFinite ∧ G.splitsAboveP ∧ G.matchesLocal ∧
      G.unramifiedOutsideP ∧ G.fullImage ∧ G.adequate ∧
      G.cyclotomicAvoidance ∧ G.hasPotDiagSeed) →
    ((quadraticEnlarge G).unramifiedAtFinite ∧ (quadraticEnlarge G).splitsAboveP ∧
      (quadraticEnlarge G).matchesLocal ∧ (quadraticEnlarge G).unramifiedOutsideP ∧
      (quadraticEnlarge G).fullImage ∧ (quadraticEnlarge G).adequate ∧
      (quadraticEnlarge G).cyclotomicAvoidance ∧ (quadraticEnlarge G).hasPotDiagSeed)

/-- Input for Lemma 2.2: Bellovin–Gee Thm 5.2.1 + Dieulefait–Freitas Thm 1.1 +
Kisin Cor 2.7.7 / Thms 3.3.4, 3.3.8 + BLGGT Thm 2.1.1(2) for a tuple of chosen
geometric generic components of regular potentially crystalline framed lifting rings. -/
structure PrescribedComponentInput (p n : ℕ) (Place : Type*) (Comp : Place → Type*) where
  coprime : CoprimeOddPrime p n
  degFPlus : ℕ
  four_dvd_deg : 4 ∣ degFPlus
  adequate_and_avoid : Prop
  hasSeed : Prop
  seed_holds : adequate_and_avoid ∧ hasSeed
  /-- Predicate that a chosen potentially crystalline component is a component
  of the potentially semistable generic fibre (Kisin). -/
  isPstComponent : ∀ v, Comp v → Prop
  /-- Predicate that a component is potentially diagonalizable (Dieulefait–Freitas). -/
  isPotDiag : ∀ v, Comp v → Prop
  kisin_zero_monodromy : ∀ v (c : Comp v), isPstComponent v c
  dieulefait_freitas_pd : ∀ v (c : Comp v), isPotDiag v c
  /-- Predicate asserting existence of a global lift `r` and RACSDC automorphic
  representation `Π` unramified outside `p` realizing the chosen component tuple. -/
  realizedByAutomorphicLift : (∀ v, Comp v) → Prop
  /-- Bellovin–Gee Thm 5.2.1 (with oddness `μ(c_v) = -1` and potential diagonalizability
  at every `v ∣ p`) + BLGGT Thm 2.1.1(2). -/
  bellovin_gee : ∀ (tuple : ∀ v, Comp v),
    multiplierSign n = -1 →
    adequate_and_avoid →
    hasSeed →
    (∀ v, isPstComponent v (tuple v)) →
    (∀ v, isPotDiag v (tuple v)) →
    realizedByAutomorphicLift tuple

/-- Input for Lemma 2.3: Chebotarev selection of `v_1 ∤ p` with prescribed
avoiding eigenvalues, Labesse definite unitary descent (Thms 5.4, 5.9),
CEGGPS Lemma 2.5 & Thm 3.7, and Bruhat Iwahori decomposition. -/
structure OrderedLocalizationInput (p n : ℕ) (k₀ : Type*) [Field k₀] [Fintype k₀]
    (Tuple : Type*) where
  coprime : CoprimeOddPrime p n
  card_k0_gt : 3 * n < Fintype.card k₀
  q : k₀ˣ
  q_ne_one : q ≠ 1
  scale : Fin n → k₀ˣ
  /-- Predicate that an auxiliary choice `(δ, w₀)` yields a localized definite unitary
  level at which every prescribed tuple occurs with characteristic-zero dimension 1. -/
  goodLocalization : (Fin n → k₀ˣ) → Equiv.Perm (Fin n) → Tuple → Prop
  /-- Chebotarev + Labesse descent + CEGGPS Thm 3.7 + distinct Iwahori eigenfunctionals:
  any avoiding residual eigenvalue tuple whose `n!` ordered Hecke tuples are distinct
  produces a localized level realizing every prescribed tuple with multiplicity 1. -/
  descent_and_localize :
    ∀ (δ : Fin n → k₀ˣ),
      AvoidingEigenvalues n q δ →
      Function.Injective (heckeTuple scale δ) →
      ∃ w₀ : Equiv.Perm (Fin n), ∀ t : Tuple, goodLocalization δ w₀ t

/-! ### Section 3: Patching, crystalline cycle calculation, and Theorem 1.1 -/

/-- Input for Proposition 3.1: patched module `M(T)` on `B = R^{crys} ⊗̂ A`,
CEGGPS Lemmas 4.17–4.18 (rank one on support), full generic support from
Lemmas 2.2–2.3, and the EG14 specialization and product formulas (4)–(5). -/
structure PatchingCycleInput
    (C₀ C_A F₀ F_A : Type*) [Fintype C₀] [Fintype C_A]
    [DecidableEq F₀] [DecidableEq F_A] where
  /-- Special-fibre cycle `[O(c₀)/ϖ]_d` of each local generic component `c₀`. -/
  localCompCycle : C₀ → Cycle F₀
  /-- Special-fibre cycle `[O(c_A)/ϖ]_a` of each auxiliary generic component `c_A`. -/
  auxCompCycle : C_A → Cycle F_A
  /-- Total local ring cycle `[R^{crys}/ϖ]_d = ∑_{c₀} [O(c₀)/ϖ]_d`. -/
  ringCycle : Cycle F₀
  ringCycle_eq : ringCycle = ∑ c₀ : C₀, localCompCycle c₀
  /-- Total auxiliary special-fibre cycle `[A_0]_a = ∑_{c_A} [O(c_A)/ϖ]_a`. -/
  auxCycle : Cycle F_A
  auxCycle_eq : auxCycle = ∑ c_A : C_A, auxCompCycle c_A
  /-- Support predicate and generic rank of `M(T)` on product components `(c₀, c_A)`. -/
  supported : C₀ × C_A → Prop
  rank : C₀ × C_A → ℕ
  /-- CEGGPS Lemmas 4.17–4.18: locally free of rank 1 on support, 0 off support. -/
  rank_on_support : ∀ d, supported d → rank d = 1
  rank_off_support : ∀ d, ¬ supported d → rank d = 0
  /-- Lemmas 2.2–2.3 + augmentation comparison: every product component is supported. -/
  full_support : ∀ c₀ c_A, supported (c₀, c_A)
  /-- Special-fibre cycle `[M(T/ϖ)]_h` of the patched module. -/
  patchedCycle : Cycle (F₀ × F_A)
  /-- Specialization (5) + product formula (4): `[M(T/ϖ)]_h = ∑_D rank_D(M(T)) • ([O(c₀)/ϖ] × [O(c_A)/ϖ])`. -/
  specialization :
    patchedCycle =
      ∑ d : C₀ × C_A, (rank d : ℤ) • cycleProd (localCompCycle d.1) (auxCompCycle d.2)

/-- Full setup for Theorem 1.1 (potentially crystalline geometric Breuil–Mézard):
finite ordered set of Serre weights `σ`, GHS unitriangular algebraic lifts `λ_b`,
exact patching functor `M` with Proposition 3.1, EG23 stack pullback & smooth
finite-type point coefficient test, and Hilbert–Samuel component multiplicities. -/
structure CrystallineBMData
    (SerreWt TypeParam Rhobar StackComp : Type*)
    (FramedComp : Rhobar → Type*)
    (AuxComp : Rhobar → Type*)
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)]
    [∀ r, DecidableEq (AuxComp r)] where
  p : ℕ
  n : ℕ
  coprime : CoprimeOddPrime p n
  /-- Multiplicity `m_σ(λ, τ)` of Serre weight `σ` in `red(L_λ ⊗ ϑ_0(τ)°)`. -/
  mult : TypeParam → SerreWt → ℤ
  /-- GHS algebraic lift family `(λ_b, 1)` indexed by Serre weights `b`. -/
  liftParam : SerreWt → TypeParam
  /-- GHS Lemma 3.3.5: the reduction matrix `D_{b,c} = m_c(λ_b, 1)` is unitriangular. -/
  lift_unitriangular : IsUnitriangular (fun b c => mult (liftParam b) c)
  /-- Stack cycles `Z^{crys}_{λ, τ}` on `X_red`. -/
  stackCycle : TypeParam → Cycle StackComp
  /-- Framed special-fibre cycles `[R^{crys}_{ρ̄}(λ, τ)/ϖ]_d`. -/
  framedCycle : ∀ (r : Rhobar), TypeParam → Cycle (FramedComp r)
  /-- Auxiliary special-fibre cycle `[A_0]_a` for each `ρ̄`: effective and nonzero. -/
  auxCycle : ∀ (r : Rhobar), Cycle (AuxComp r)
  auxCycle_eff : ∀ r, Effective (auxCycle r)
  auxCycle_ne_zero : ∀ r, auxCycle r ≠ 0
  /-- Patched weight cycles `[M(σ)]_h`, effective by module lengths. -/
  patchedWtCycle : ∀ (r : Rhobar), SerreWt → Cycle (FramedComp r × AuxComp r)
  patchedWtCycle_eff : ∀ r σ, Effective (patchedWtCycle r σ)
  /-- Proposition 3.1 + exactness of `M`: `j([R^{crys}_{ρ̄}(λ, τ)/ϖ]_d) = ∑_σ m_σ(λ, τ) • [M(σ)]_h`. -/
  patching_identity : ∀ (r : Rhobar) (t : TypeParam),
    cycleEmbed (auxCycle r) (framedCycle r t) =
      ∑ σ : SerreWt, mult t σ • patchedWtCycle r σ
  /-- EG23 §§4.8, 8.1: linear framed pullback from `X_red` to `Spec(R^□_{ρ̄}/ϖ)`. -/
  pullback : ∀ (r : Rhobar), Cycle StackComp →+ Cycle (FramedComp r)
  pullback_crys : ∀ (r : Rhobar) (t : TypeParam),
    pullback r (stackCycle t) = framedCycle r t
  /-- EG23 §8.3 smooth finite-type point coefficient test: for each component `c` of
  `X_red`, some finite-type point `ρ̄` has a smooth framed component `x` where pullback
  reads off the `c`-coefficient of every stack cycle. -/
  smooth_point_test : ∀ c : StackComp,
    ∃ (r : Rhobar) (x : FramedComp r), ∀ Z : Cycle StackComp, pullback r Z x = Z c
  /-- Component Hilbert–Samuel multiplicities at the closed point of `R^□_{ρ̄}/ϖ`. -/
  compHS : ∀ (r : Rhobar), FramedComp r → ℕ
  compHS_pos : ∀ r x, 0 < compHS r x

/-! ### Section 4: Fixed-level definite unitary Serre weights (Corollary 4.1) -/

/-- Setup for Corollary 4.1: finite set of split places `V` above `p`, local
GHS unitriangular matrices `d^{(v)}`, local Theorem 1.1(c) multiplicities
`μ_{a_v}(ρ̄_v)`, and the EG14 §5.5 filtered patching identity with factor `n!`. -/
structure UnitaryWeightData (V : Type*) [Fintype V] [DecidableEq V]
    (SerreAt : V → Type*) [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)] where
  p : ℕ
  n : ℕ
  coprime : CoprimeOddPrime p n
  /-- Local GHS reduction matrices `d^{(v)}_{b_v, a_v}`. -/
  localD : ∀ v, Matrix (SerreAt v) (SerreAt v) ℤ
  localD_unitriangular : ∀ v, IsUnitriangular (localD v)
  /-- Local Hilbert–Samuel multiplicities `μ_{a_v}(ρ̄_v) = e(Z_{σ_{a_v}}(ρ̄_v))`. -/
  localMu : ∀ v, SerreAt v → ℤ
  localMu_nonneg : ∀ v a, 0 ≤ localMu v a
  /-- Support predicate `ρ̄_v ∈ Supp Z_{σ_{a_v}}`. -/
  inLocalSupp : ∀ v, SerreAt v → Prop
  /-- Effectivity + EG23 §8.3: `μ_{a_v}(ρ̄_v) > 0 ↔ ρ̄_v ∈ Supp Z_{σ_{a_v}}`. -/
  localMu_pos_iff : ∀ v a, 0 < localMu v a ↔ inLocalSupp v a
  /-- Local crystalline ring multiplicities `e(R_{v, b_v}/ϖ)` from Theorem 1.1(c). -/
  localRingE : ∀ v, SerreAt v → ℤ
  local_bm_formula : ∀ v b,
    localRingE v b = ∑ a : SerreAt v, localD v b a * localMu v a
  /-- Patched graded piece multiplicities `e_a` and nonvanishing of `S(U, ⊠ σ_v^∨)_m`. -/
  patchedE : (∀ v, SerreAt v) → ℤ
  spaceNonzero : (∀ v, SerreAt v) → Prop
  /-- Freeness over `S_∞/ϖ` + Nakayama: `S(U, ⊠ σ_v^∨)_m ≠ 0 ↔ e_a > 0`. -/
  spaceNonzero_iff : ∀ a, spaceNonzero a ↔ 0 < patchedE a
  /-- EG14 Lemma 5.5.1(4) + full Iwahori dimension `n!`:
  `∑_a D_{b,a} e_a = n! ∏_v e(R_{v, b_v}/ϖ)`. -/
  global_patching_mult : ∀ b : (∀ v, SerreAt v),
    ∑ a : (∀ v, SerreAt v), tensorMatrix localD b a * patchedE a =
      (n.factorial : ℤ) * ∏ v : V, localRingE v (b v)

/-! ### Section 5: Monodromy bounds, ranks, existence, and division algebras -/

/-- Input for Lemma 5.3: finite patched modules `M_P` on `B = R^{pst} ⊗̂ A`,
maximal Cohen–Macaulay + Auslander–Buchsbaum local freeness at an augmentation
point `y` on each supported component `D`, multiplicity-one fibre dimension
`H_{P, Q(y)}`, and a pure Weil–Deligne specialization datum `PurePointData` at `y`
so that Lemma 5.3 derives `Q(y) = Q(D)` via Lemma 5.2. -/
structure MonodromyRankInput (K : Type*) [Field K] [DecidableEq K]
    (Inert : Type*) [Fintype Inert] (MonTuple CompB : Type*) where
  H : MonTuple → MonTuple → ℕ
  Q_of : CompB → MonTuple
  supported : CompB → Prop
  rank : MonTuple → CompB → ℕ
  /-- Map assembling per-inertia-constituent Jordan partitions into a monodromy tuple. -/
  toTuple : (Inert → List ℕ) → MonTuple
  /-- Zero rank off support. -/
  rank_off_support : ∀ P D, ¬ supported D → rank P D = 0
  /-- On any supported component `D`, lying over gives a classical pure augmentation
  point `y` with `PurePointData` `pd` whose generic tuple is `Q_of D`, such that
  local freeness gives `rank_D M_P = dim fibre_y M_P` and multiplicity one gives
  `dim fibre_y M_P = H_{P, toTuple pd.Q_x}`. -/
  augmentation_point : ∀ D, supported D →
    ∃ (pd : PurePointData K Inert) (fibreDim : MonTuple → ℕ),
      (∀ P, rank P D = fibreDim P) ∧
      (∀ P, fibreDim P = H P (toTuple pd.Q_x)) ∧
      toTuple pd.Q_eta = Q_of D

/-- Setup for Theorem 5.1 and Corollaries 5.4–5.5: finite ordered monodromy tuples,
unitriangular Kostka product matrix `H`, product components `CompB` of `B = R^{pst} ⊗̂ A`,
auxiliary embedding `j = cycleEmbed A₀`, and Lemma 5.3 specialization identities. -/
structure MonodromyBoundData
    (MonTuple CompB FramedComp AuxComp : Type*)
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp] where
  /-- Product of Kostka matrices `H_{P, Q} = dim Hom_K(ϑ_P, π_Q)`. -/
  H : Matrix MonTuple MonTuple ℤ
  H_unitriangular : IsUnitriangular H
  /-- Generic monodromy tuple `Q(D)` and set of supported components `D` of `B`. -/
  Q_of : CompB → MonTuple
  supported : Finset CompB
  /-- Special-fibre cycle `[D_0] = [O(D)/ϖ]_h` of each horizontal component `D`:
  effective and nonzero by flatness, locality, and dimension formula. -/
  compCycle : CompB → Cycle (FramedComp × AuxComp)
  compCycle_eff : ∀ D, Effective (compCycle D)
  compCycle_ne_zero : ∀ D, compCycle D ≠ 0
  /-- Auxiliary special-fibre cycle `[A_0]_a`, effective and nonzero. -/
  auxCycle : Cycle AuxComp
  auxCycle_eff : Effective auxCycle
  auxCycle_ne_zero : auxCycle ≠ 0
  /-- Local cycles `cyc_{ρ̄}(red(L_λ ⊗ ϑ_P°))` for each compact type `ϑ_P`. -/
  typeCycle : MonTuple → Cycle FramedComp
  /-- Special-fibre cycle `[R_Q/ϖ]_d` of the reduced flat closure of tuple `Q`. -/
  ringCycleQ : MonTuple → Cycle FramedComp
  /-- Specialization of `M_P` + Lemma 5.3 + eq. (7):
  `j(cyc_{ρ̄}(red(L_λ ⊗ ϑ_P°))) = ∑_{D supported} H_{P, Q(D)} • [D_0]`. -/
  patched_type_eq : ∀ P : MonTuple,
    cycleEmbed auxCycle (typeCycle P) =
      ∑ D ∈ supported, H P (Q_of D) • compCycle D
  /-- Specialization of `R_Q ⊗̂ A`: `j([R_Q/ϖ]_d) = ∑_{Q(D) = Q} [D_0]`. -/
  ring_Q_eq : ∀ Q : MonTuple,
    cycleEmbed auxCycle (ringCycleQ Q) =
      ∑ D ∈ Finset.univ.filter (fun D => Q_of D = Q), compCycle D

/-- Virtual predicted cycle `B_Q = ∑_P (H⁻¹)_{Q, P} • cyc_{ρ̄}(red(L_λ ⊗ ϑ_P°))`
associated to an explicit integral inverse `Hinv` of `H`. -/
noncomputable def virtualCycleB {MonTuple FramedComp : Type*} [Fintype MonTuple]
    (Hinv : Matrix MonTuple MonTuple ℤ) (typeCycle : MonTuple → Cycle FramedComp)
    (Q : MonTuple) : Cycle FramedComp :=
  ∑ P : MonTuple, Hinv Q P • typeCycle P

/-- Setup for Corollary 5.5 (division algebras): Dotto's transfer `JL_p` followed by
`cyc_{ρ̄}` on mod `p` weights of `O_D^×` and on discrete series types `σ_D(τ, λ)`. -/
structure DivisionAlgebraData
    (MonTuple CompB FramedComp AuxComp : Type*)
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (ModPWeight DSParam : Type*) where
  /-- For each discrete series parameter `(τ, λ)`, the corresponding Theorem 5.1 data
  and the one-part (discrete series) partition `Q_ds`. -/
  monoOf : DSParam → MonodromyBoundData MonTuple CompB FramedComp AuxComp
  qDS : DSParam → MonTuple
  /-- Transfer `cyc_{ρ̄} ∘ JL_p` on irreducible mod `p` weights of `O_D^×`. -/
  transferModP : ModPWeight → Cycle FramedComp
  /-- Transfer `cyc_{ρ̄} ∘ JL_p` on reductions `red(σ_D(τ, λ))`. -/
  transferDS : DSParam → Cycle FramedComp
  /-- Dotto Thm 5.3: for any integral inverse `Hinv` of `(monoOf param).H`,
  `cyc_{ρ̄}(JL_p(red σ_D(τ, λ))) = B_{Q_ds}`. -/
  dotto_transfer_eq : ∀ (param : DSParam) (Hinv : Matrix MonTuple MonTuple ℤ),
    Hinv * (monoOf param).H = 1 →
    transferDS param = virtualCycleB Hinv (monoOf param).typeCycle (qDS param)
  /-- Dotto Lemma 5.1 & Def 5.2: every irreducible mod `p` weight of `O_D^×`
  lifts via Teichmüller to a discrete series compact type with `λ = 0`. -/
  teichmuller_lift : ∀ w : ModPWeight, ∃ param : DSParam, transferModP w = transferDS param

end BreuilMezard
