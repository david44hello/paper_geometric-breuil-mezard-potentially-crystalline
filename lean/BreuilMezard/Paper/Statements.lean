-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
import BreuilMezard.Proofs.WeightsCycles
import BreuilMezard.Proofs.CommAlg
import BreuilMezard.Proofs.LinearAlg
import BreuilMezard.Proofs.GlobalLift
import BreuilMezard.Proofs.AuxLocalization
import BreuilMezard.Proofs.Crystalline
import BreuilMezard.Proofs.UnitaryWeights
import BreuilMezard.Proofs.WeilDeligne
import BreuilMezard.Proofs.Monodromy

@[expose] public section

namespace BreuilMezard

theorem ht_neg_twist_match (n : ℕ) (lam : Fin n → ℤ) :
    (∀ i : Fin n, htNegTwisted lam i = htPos (negWeight lam) i.rev) ∧
    (Antitone lam → Antitone (negWeight lam) ∧ StrictAnti (htPos lam)) ∧
    multiplierSign n = -1 :=
  ht_neg_twist_match_proof n lam

theorem theorem_1_1_stack
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp) :
    ∃! Z : SerreWt → Cycle StackComp,
      (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ :=
  theorem_1_1_stack_proof d

theorem theorem_1_1_framed
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ) :
    ∀ r : Rhobar,
      (∀ σ : SerreWt, Effective (d.pullback r (Z σ))) ∧
      ∀ t : TypeParam, d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z σ) :=
  theorem_1_1_framed_proof d Z hZ

theorem theorem_1_1_numerical
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ) :
    ∀ (r : Rhobar) (t : TypeParam),
      hsMult (d.compHS r) (d.framedCycle r t) =
        ∑ σ : SerreWt, d.mult t σ * hsMult (d.compHS r) (d.pullback r (Z σ)) :=
  theorem_1_1_numerical_proof d Z hZ

theorem lemma_2_1_globalization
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
      inp.polarizedSeed G :=
  lemma_2_1_globalization_proof inp

theorem lemma_2_2_prescribe
    {p n : ℕ} {Place : Type*}
    (inp : PrescribedComponentCitedInputs p n Place)
    (tuple : ∀ v : Place, Set (inp.PstSpec v))
    (htuple : ∀ v : Place,
      Maximal (fun s : Set (inp.PstSpec v) => IsIrreducible s ∧ s ⊆ inp.crysLocus v) (tuple v)) :
    (∀ v : Place, tuple v ∈ irreducibleComponents (inp.PstSpec v)) ∧
    inp.realizedByAutomorphicLift tuple :=
  lemma_2_2_prescribe_proof inp tuple htuple

theorem lemma_2_3_avoiding_eigenvalues
    {k₀ : Type*} [Field k₀] [Fintype k₀]
    (n : ℕ) (q : k₀ˣ) (hq : q ≠ 1) (hcard : 3 * n < Fintype.card k₀) :
    ∃ δ : Fin n → k₀ˣ, AvoidingEigenvalues n q δ :=
  lemma_2_3_avoiding_eigenvalues_proof n q hq hcard

theorem lemma_2_3_iwahori_coset_card
    {k₀ : Type*} [Fintype k₀] (n j : ℕ) :
    Fintype.card (Matrix (Fin j) (Fin (n - j)) k₀) = (Fintype.card k₀) ^ (j * (n - j)) :=
  lemma_2_3_iwahori_coset_card_proof n j

theorem lemma_2_3_iwahori_separation
    {F : Type*} [Field F] {n : ℕ}
    (scale α : Fin n → Fˣ) (hα : Function.Injective α) :
    Function.Injective (heckeTuple scale α) ∧
    ∀ j : ℕ, iwahoriCosetExpTwice n j = (j : ℤ) * (1 - (j : ℤ)) :=
  lemma_2_3_iwahori_separation_proof scale α hα

theorem lemma_2_3_localized_dim_one
    {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (hdim : Module.finrank F W = Nat.factorial n)
    (T : Fin n → Module.End F W)
    (lam : Equiv.Perm (Fin n) → Fin n → F)
    (hlam : Function.Injective lam)
    (φ : Equiv.Perm (Fin n) → Module.Dual F W)
    (hφ : ∀ w, IsSimEigenfunctional T (lam w) (φ w))
    (w₀ : Equiv.Perm (Fin n)) :
    LinearIndependent F φ ∧
    Module.finrank F (simEigenspace T (lam w₀)) = 1 :=
  lemma_2_3_localized_dim_one_proof hdim T lam hlam φ hφ w₀

theorem lemma_2_3_ordered_localization
    {p n : ℕ} {k₀ F : Type*} [Field k₀] [Fintype k₀] [Field F] {Tuple : Type*}
    (inp : OrderedLocalizationCitedInputs p n k₀ F Tuple) :
    ∃ (δ : Fin n → k₀ˣ) (hδ : AvoidingEigenvalues n inp.q δ) (w₀ : Equiv.Perm (Fin n)),
      Function.Injective (heckeTuple inp.scale_k0 δ) ∧
      ∀ t : Tuple,
        let dt := inp.descentData δ hδ t
        (∃ s : dt.Summand, dt.mult s * dt.localTrace s ≠ 0) ∧
        Module.finrank F
          (simEigenspace dt.T
            (fun j => (heckeTuple dt.scale
              (fun i => Units.map dt.emb.toMonoidHom (dt.alphaOE i)) w₀ j : F))) = 1 :=
  lemma_2_3_ordered_localization_proof inp

theorem cycleEmbed_injective_and_reflects_effective
    {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (heff : Effective A₀) (hne : A₀ ≠ 0) :
    Function.Injective (cycleEmbed (C₁ := C₁) A₀) ∧
    (∀ Z : Cycle C₁, Effective (cycleEmbed A₀ Z) ↔ Effective Z) ∧
    (∀ Z₁ Z₂ : Cycle C₁, CycleLE (cycleEmbed A₀ Z₁) (cycleEmbed A₀ Z₂) ↔ CycleLE Z₁ Z₂) :=
  cycleEmbed_injective_and_reflects_effective_proof A₀ heff hne

theorem inverseLimit_multi_factor_hom
    {PlaceOther : Type*}
    {R_v0 R_inf : Type*} [CommRing R_v0] [CommRing R_inf]
    {R_other : PlaceOther → Type*} [∀ v, CommRing (R_other v)]
    (locV0 : R_v0 →+* R_inf)
    (locOther : ∀ v : PlaceOther, R_other v →+* R_inf)
    {R_fin : ℕ → Type*} [∀ N, CommRing (R_fin N)]
    (trans : ∀ N : ℕ, R_fin (N + 1) →+* R_fin N)
    (phi : ∀ N : ℕ, R_inf →+* R_fin N)
    (hcompat : ∀ N : ℕ, (trans N).comp (phi (N + 1)) = phi N) :
    ∃! phiInf : R_inf →+* InverseLimitRing R_fin trans,
      (∀ (N : ℕ) (x : R_inf), (phiInf x).1 N = phi N x) ∧
      (∀ (N : ℕ) (x : R_v0), (phiInf (locV0 x)).1 N = phi N (locV0 x)) ∧
      (∀ (v : PlaceOther) (N : ℕ) (x : R_other v),
        (phiInf (locOther v x)).1 N = phi N (locOther v x)) :=
  inverseLimit_multi_factor_hom_proof locV0 locOther trans phi hcompat

theorem proposition_3_1_patch
    {PlaceOther : Type*} [Fintype PlaceOther] [DecidableEq PlaceOther]
    {C₀ : Type*} [Fintype C₀]
    {C_other : PlaceOther → Type*} [∀ v, Fintype (C_other v)]
    {F₀ F_A : Type*} [DecidableEq F₀] [DecidableEq F_A]
    (inp : PatchingCitedInputs PlaceOther C₀ C_other F₀ F_A) :
    (∀ (c₀ : C₀) (c_A : ∀ v, C_other v), inp.inModuleSupport (c₀, c_A)) ∧
    inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle :=
  proposition_3_1_patch_proof inp

theorem section_3_3_any_mod_p
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ)
    (r : Rhobar) (multV : SerreWt → ℤ) (patchedV : Cycle (FramedComp r × AuxComp r))
    (hV : patchedV = ∑ σ : SerreWt, multV σ • cycleOfLengths (d.patchedWtLen r σ)) :
    patchedV =
      cycleEmbed (cycleOfLengths (d.auxLen r)) (∑ σ : SerreWt, multV σ • d.pullback r (Z σ)) :=
  section_3_3_any_mod_p_proof d Z hZ r multV patchedV hV

theorem unitriangular_integral_inverse
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℤ) (hM : IsUnitriangular M) :
    M.det = 1 ∧ IsIntInvertible M :=
  unitriangular_integral_inverse_proof M hM

theorem corollary_4_1_tensor_invertible
    {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
    [∀ v, Fintype (ι v)] [∀ v, LinearOrder (ι v)]
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) (hd : ∀ v, IsUnitriangular (d v)) :
    IsIntInvertible (tensorMatrix d) :=
  corollary_4_1_tensor_invertible_proof d hd

theorem nakayama_quotient_nontrivial_iff
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) :
    Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) ↔ Nontrivial M :=
  nakayama_quotient_nontrivial_iff_proof I hI

theorem corollary_4_1_weights
    {V : Type*} [Fintype V] [DecidableEq V] {SerreAt : V → Type*}
    [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)]
    (d : UnitaryWeightCitedInputs V SerreAt) (a : ∀ v : V, SerreAt v) :
    (d.rankPiece a : ℤ) = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) ∧
    (Nontrivial (d.AutoSpace a) ↔ ∀ v : V, d.inLocalSupp v (a v)) :=
  corollary_4_1_weights_proof d a

theorem regular_local_mcm_free_and_rank_eq_fibre
    {R K M : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : RegularLocalMCM R M) :
    Module.Free R M ∧
    Module.finrank K (TensorProduct R K M) =
      Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) M) :=
  regular_local_mcm_free_and_rank_eq_fibre_proof h

theorem inertia_projector_rank_split
    {K V Inert : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Inert] (sys : InertiaProjectorSystem K V Inert) (i : ℕ) :
    Module.finrank K (LinearMap.range (sys.N ^ i)) =
      ∑ τ : Inert, Module.finrank K (LinearMap.range ((sys.N ^ i).comp (sys.proj τ))) :=
  inertia_projector_rank_split_proof sys i

theorem lemma_5_2_rank_le_gcd
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U N : Module.End K V) (q : Kˣ) (S : Finset K)
    (hcomm : U ∘ₗ N = ((q⁻¹ : Kˣ) : K) • (N ∘ₗ U))
    (hsplit : (⨆ α ∈ S, U.maxGenEigenspace α) = ⊤)
    (i : ℕ) (hi : 1 ≤ i) :
    Module.finrank K (LinearMap.range (N ^ i)) ≤ genEigenspaceGcd U q S i :=
  lemma_5_2_rank_le_gcd_proof U N q S hcomm hsplit i hi

theorem lemma_5_2_pure_strings_eq
    {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ) (strings : Fin m → WDString K) (S : Finset Kˣ)
    (hpure : IsPureStrings q v w strings)
    (hcov : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
      (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S)
    (i : ℕ) (hi : 1 ≤ i) :
    stringRankPow strings i = stringGcdDeg q strings S i :=
  lemma_5_2_pure_strings_eq_proof q v w strings S hpure hcov i hi

theorem lemma_5_2_pure_generic_monodromy
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    (d : PurePointCitedInputs K Keta Inert) :
    ∀ τ : Inert, d.Q_x τ = d.Q_eta τ :=
  lemma_5_2_pure_generic_monodromy_proof d

theorem lemma_5_3_ranks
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
    (∀ P D, ¬ d.supported D → d.rank P D = 0) :=
  lemma_5_3_ranks_proof d

theorem theorem_5_1_bound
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
    CycleLE (virtualCycleB Hinv d.typeCycle Q) (d.ringCycleQ Q) :=
  theorem_5_1_bound_proof d Hinv hinv Q

theorem theorem_5_1_vis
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
        cycleOfLengths (d.compLen D) :=
  theorem_5_1_vis_proof d Hinv hinv Q

theorem theorem_5_1_defect_and_equality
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
      ∀ D : CompB, d.rankData.Q_of D = Q → d.rankData.supported D) :=
  theorem_5_1_defect_and_equality_proof d Hinv hinv Q

theorem section_5_compact_type_independence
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
    virtualCycleB Hinv₁ d₁.typeCycle Q = virtualCycleB Hinv₂ d₂.typeCycle Q :=
  section_5_compact_type_independence_proof d₁ d₂ hQ hcomp haux haug Hinv₁ Hinv₂ hinv₁ hinv₂ Q

theorem corollary_5_4_exists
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
      ∃ D : CompB, d.rankData.Q_of D = Q ∧ d.hasAugPointOn D :=
  corollary_5_4_exists_proof d Hinv hinv Q

theorem divAlg_mod_p_weight_is_residue_character
    {p : ℕ} [Fact p.Prime] (w : DivAlgModPWeight p) :
    (∀ (g : w.P) (v : w.V), w.rep (g : w.G) v = v) ∧
    Module.finrank w.𝔽 w.V = 1 ∧
    ∃ χ : w.kDˣ →* w.𝔽ˣ, ∀ (g : w.G) (v : w.V),
      w.rep g v = (χ (w.quotEquiv (QuotientGroup.mk g)) : w.𝔽) • v :=
  divAlg_mod_p_weight_is_residue_character_proof w

theorem corollary_5_5_division_effective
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
    Effective (d.transferModP w) :=
  corollary_5_5_division_effective_proof d w

theorem corollary_5_5_division_bound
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
    CycleLE (d.transferDS param) ((d.monoOf param).ringCycleQ (d.qDS param)) :=
  corollary_5_5_division_bound_proof d param

end BreuilMezard
