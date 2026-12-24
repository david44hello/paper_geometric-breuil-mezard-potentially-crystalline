-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs

/-!
# Challenge statements

All 11 numbered results of *Geometric Breuil–Mézard Conjecture Proved in Every
Dimension for Potentially Crystalline Lifts at Coprime Odd Primes* (`Theorem 1.1`,
`Lemmas 2.1–2.3`, `Proposition 3.1`, `Corollary 4.1`, `Theorem 5.1`, `Lemmas 5.2–5.3`,
`Corollaries 5.4–5.5`), together with Section 1.1 Hodge–Tate normalization arithmetic,
Section 3.1 cycle embedding, Section 3.3 eq. (7), Section 5 compact-type independence,
and the unconditional Mathlib algebra, commutative-algebra, linear-algebra, and
representation-theory theorems proved directly for the paper's steps.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Section 1.1: Normalization arithmetic and Theorem 1.1 -/

/-- Section 1.1 (Hodge–Tate normalization arithmetic and multiplier sign). For every
`n : ℕ` and `lam : Fin n → ℤ`, the negative-convention twisted Hodge–Tate tuple
`htNegTwisted lam i` equals `htPos (negWeight lam) i.rev`, antitonicity of `lam`
implies antitonicity of `negWeight lam` and strict antitonicity of `htPos lam`, and
`multiplierSign n = -1`. -/
theorem ht_neg_twist_match (n : ℕ) (lam : Fin n → ℤ) :
    (∀ i : Fin n, htNegTwisted lam i = htPos (negWeight lam) i.rev) ∧
    (Antitone lam → Antitone (negWeight lam) ∧ StrictAnti (htPos lam)) ∧
    multiplierSign n = -1 := by
  sorry

/-- Theorem 1.1(a) (eq. (1)). Under the typed inputs `d : CrystallineBMCitedInputs`
(including `p ∤ 2n`, GHS unitriangular algebraic lifts, Proposition 3.1 patching data,
exactness of `M(-)`, and EG23 framed pullback with smooth finite-type atlas points),
there exist unique effective integral cycles `Z_σ` on `StackComp` such that
`stackCycle t = ∑_σ mult t σ • Z σ` for every type parameter `t`. -/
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
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ := by
  sorry

/-- Theorem 1.1(b) (eq. (2)). Under the hypotheses of `theorem_1_1_stack`, for the
effective stack cycles `Z` satisfying eq. (1) and every `r : Rhobar`, each framed
pullback `d.pullback r (Z σ)` is effective and
`d.framedCycle r t = ∑_σ d.mult t σ • d.pullback r (Z σ)`. -/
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
      ∀ t : TypeParam, d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z σ) := by
  sorry

/-- Theorem 1.1(c) (eq. (3)). Under the hypotheses of `theorem_1_1_stack`, for the
effective stack cycles `Z` satisfying eq. (1), every `r : Rhobar`, and every `t`,
the linearly extended Hilbert–Samuel multiplicity satisfies
`hsMult (d.compHS r) (d.framedCycle r t) = ∑_σ d.mult t σ * hsMult (d.compHS r) (d.pullback r (Z σ))`. -/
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
        ∑ σ : SerreWt, d.mult t σ * hsMult (d.compHS r) (d.pullback r (Z σ)) := by
  sorry

/-! ### Section 2: Globalization, prescribed components, and ordered localization -/

/-- Lemma 2.1 (Split globalization). Given `p ∤ 2n` and the typed inputs
`inp : GlobalizationCitedInputs p n k₀ Gn`, iterating two disjoint quadratic base
changes produces a state `G` with `4 ∣ G.degFPlus`, unramifiedness of `r^0` away from `p`,
component-group unramifiedness `I_v ≤ G.GF`, splitting above `p`, matching local data,
full residual image onto `GL_n(k₀)` over `G.GFZetaP` with `|k₀| > 3n`, adequacy,
`G.GFZetaP ≠ ⊤`, proved cuspidality `G.r0_automorphic_cuspidal`, norm-triviality of `δ^n`
on `G.GF`, archimedean multiplier sign `-1`, and `inp.polarizedSeed G`. -/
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
      inp.polarizedSeed G := by
  sorry

/-- Lemma 2.2 (Prescribed components). Given `p ∤ 2n`, `4 ∣ degFPlus`, and the typed
inputs `inp : PrescribedComponentCitedInputs p n Place`, every tuple of maximal
irreducible subsets of the closed pure-dimensional crystalline loci `inp.crysLocus v`
consists of irreducible components of `inp.PstSpec v` and satisfies
`inp.realizedByAutomorphicLift tuple`. -/
theorem lemma_2_2_prescribe
    {p n : ℕ} {Place : Type*}
    (inp : PrescribedComponentCitedInputs p n Place)
    (tuple : ∀ v : Place, Set (inp.PstSpec v))
    (htuple : ∀ v : Place,
      Maximal (fun s : Set (inp.PstSpec v) => IsIrreducible s ∧ s ⊆ inp.crysLocus v) (tuple v)) :
    (∀ v : Place, tuple v ∈ irreducibleComponents (inp.PstSpec v)) ∧
    inp.realizedByAutomorphicLift tuple := by
  sorry

/-- Section 2 (Lemma 2.3 eigenvalue avoidance). In any finite field `k₀` with
`3n < |k₀|` and `q ∈ k₀ˣ`, `q ≠ 1`, there exist `n` pairwise distinct nonzero
elements `δ : Fin n → k₀ˣ` with no ratio `q^{±1}`. -/
theorem lemma_2_3_avoiding_eigenvalues
    {k₀ : Type*} [Field k₀] [Fintype k₀]
    (n : ℕ) (q : k₀ˣ) (hq : q ≠ 1) (hcard : 3 * n < Fintype.card k₀) :
    ∃ δ : Fin n → k₀ˣ, AvoidingEigenvalues n q δ := by
  sorry

/-- Section 2 (Lemma 2.3 upper-right block-matrix cardinality). Over any finite
residue field `k₀`, the space of `j × (n - j)` upper-right block matrices over `k₀`
has exact cardinality `|k₀|^{j(n - j)}` (the identification with actual Iwahori
right cosets `I t_j I / I` is not formalized). -/
theorem lemma_2_3_iwahori_coset_card
    {k₀ : Type*} [Fintype k₀] (n j : ℕ) :
    Fintype.card (Matrix (Fin j) (Fin (n - j)) k₀) = (Fintype.card k₀) ^ (j * (n - j)) := by
  sorry

/-- Section 2 (Lemma 2.3 Iwahori separation). For any field `F` and injective
eigenvalues `α : Fin n → Fˣ` with nonzero scales `scale : Fin n → Fˣ`, the `n!`
ordered Iwahori Hecke tuples `heckeTuple scale α` are pairwise distinct, and the
double-coset exponent identity `iwahoriCosetExpTwice n j = j (1 - j)` holds for all `j`. -/
theorem lemma_2_3_iwahori_separation
    {F : Type*} [Field F] {n : ℕ}
    (scale α : Fin n → Fˣ) (hα : Function.Injective α) :
    Function.Injective (heckeTuple scale α) ∧
    ∀ j : ℕ, iwahoriCosetExpTwice n j = (j : ℤ) * (1 - (j : ℤ)) := by
  sorry

/-- Section 2 (Lemma 2.3 dual eigenfunctional basis & 1-dimensional simultaneous
eigenspace). On an `n!`-dimensional `F`-vector space `W` with operators
`T : Fin n → End_F(W)` and `n!` nonzero simultaneous eigenfunctionals `φ_w` (`w ∈ S_n`)
having pairwise distinct eigenvalue tuples `λ_w`, the `φ_w` are linearly independent
over `F` and for every ordering `w₀ ∈ S_n` the simultaneous eigenspace
`simEigenspace T (λ_{w₀})` over `F` has exact dimension `1` (the identification with a
common residual Hecke localization is not formalized). -/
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
    Module.finrank F (simEigenspace T (lam w₀)) = 1 := by
  sorry

/-- Lemma 2.3 (Ordered auxiliary localization). Given `p ∤ 2n`, `|k₀| > 3n`, `q ≠ 1`,
and the typed inputs `inp : OrderedLocalizationCitedInputs p n k₀ F Tuple`, there
exists an avoiding residual eigenvalue tuple `δ : Fin n → k₀ˣ` with injective Hecke
tuples and a fixed ordering `w₀ : Equiv.Perm (Fin n)` such that for every `t : Tuple`:
(1) some unitary summand survives the Labesse trace identity with nonzero trace, and
(2) for the supplied eigenfunctionals (with lifted eigenvalues reducing to `δ` via `red`),
the simultaneous eigenspace `simEigenspace` over `F` at `w₀` has exact dimension `1`
(the identification with a common residual Hecke localization is not formalized). -/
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
              (fun i => Units.map dt.emb.toMonoidHom (dt.alphaOE i)) w₀ j : F))) = 1 := by
  sorry

/-! ### Section 3: Cycle embedding, projective limit compatibility, Prop 3.1, eq. (7) -/

/-- Section 3.1. Multiplication `cycleEmbed A₀` by a nonzero effective cycle `A₀` on an
independent factor is injective and reflects both `Effective` and `CycleLE`. -/
theorem cycleEmbed_injective_and_reflects_effective
    {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (heff : Effective A₀) (hne : A₀ ≠ 0) :
    Function.Injective (cycleEmbed (C₁ := C₁) A₀) ∧
    (∀ Z : Cycle C₁, Effective (cycleEmbed A₀ Z) ↔ Effective Z) ∧
    (∀ Z₁ Z₂ : Cycle C₁, CycleLE (cycleEmbed A₀ Z₁) (cycleEmbed A₀ Z₂) ↔ CycleLE Z₁ Z₂) := by
  sorry

/-- Section 3.2 (Multi-factor projective-limit algebra homomorphism). Given any
commutative ring `R_inf`, local-factor ring homomorphisms `locV0 : R_v0 →+* R_inf`
and `locOther v : R_other v →+* R_inf`, and compatible finite-level ring homomorphisms
`phi N : R_inf →+* R_fin N` (`trans N ∘ phi (N + 1) = phi N`), there exists a unique
ring homomorphism `phiInf : R_inf →+* InverseLimitRing R_fin trans` whose `N`-th
projection equals `phi N` and which commutes with every local factor `locV0` and
`locOther v` at every level `N`. -/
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
        (phiInf (locOther v x)).1 N = phi N (locOther v x)) := by
  sorry

/-- Proposition 3.1 (eq. (6)). Given the typed inverse-system patching inputs
`inp : PatchingCitedInputs`, the induced multi-factor projective-limit homomorphism
yields full generic support on every product component `(c₀, c_A)` and proves
`inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle`. -/
theorem proposition_3_1_patch
    {PlaceOther : Type*} [Fintype PlaceOther] [DecidableEq PlaceOther]
    {C₀ : Type*} [Fintype C₀]
    {C_other : PlaceOther → Type*} [∀ v, Fintype (C_other v)]
    {F₀ F_A : Type*} [DecidableEq F₀] [DecidableEq F_A]
    (inp : PatchingCitedInputs PlaceOther C₀ C_other F₀ F_A) :
    (∀ (c₀ : C₀) (c_A : ∀ v, C_other v), inp.inModuleSupport (c₀, c_A)) ∧
    inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle := by
  sorry

/-- Section 3.3 (eq. (7)). Under the hypotheses of `theorem_1_1_stack`, for effective
stack cycles `Z` satisfying eq. (1) (`hZ`), any integer weight-multiplicity tuple
`multV : SerreWt → ℤ`, and patched cycle
`patchedV = ∑_σ multV σ • cycleOfLengths (d.patchedWtLen r σ)`, one has
`patchedV = cycleEmbed (cycleOfLengths (d.auxLen r)) (∑_σ multV σ • d.pullback r (Z σ))`. -/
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
      cycleEmbed (cycleOfLengths (d.auxLen r)) (∑ σ : SerreWt, multV σ • d.pullback r (Z σ)) := by
  sorry

/-- Section 3.3. Every upper unitriangular integer matrix over a finite linearly
ordered index type has determinant `1` and an integral inverse over `ℤ`. -/
theorem unitriangular_integral_inverse
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℤ) (hM : IsUnitriangular M) :
    M.det = 1 ∧ IsIntInvertible M := by
  sorry

/-! ### Section 4: Kronecker unimodularity, Nakayama, and Corollary 4.1 -/

/-- Section 4 (Corollary 4.1 unimodularity). Any finite Kronecker (tensor) product
of upper unitriangular integer matrices is invertible over `ℤ`. -/
theorem corollary_4_1_tensor_invertible
    {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
    [∀ v, Fintype (ι v)] [∀ v, LinearOrder (ι v)]
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) (hd : ∀ v, IsUnitriangular (d v)) :
    IsIntInvertible (tensorMatrix d) := by
  sorry

/-- Section 4 (Nakayama nonvanishing over a local ring). For a finitely generated
module `M` over a commutative local ring `R` and any ideal `I ≤ m_R`, the quotient
`M / I M` is nontrivial if and only if `M` is nontrivial. -/
theorem nakayama_quotient_nontrivial_iff
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) :
    Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) ↔ Nontrivial M := by
  sorry

/-- Corollary 4.1 (Fixed-level Serre weight criterion). Under `p ∤ 2n` and the typed
inputs `d : UnitaryWeightCitedInputs V SerreAt` (Noetherian char-`p` local ring `S₀`,
finite free graded pieces `PatchedPiece a` with augmentation quotient `AutoSpace a`,
scalar residual Frobenius with `q_red ≠ 1`, local GHS matrices, and local multiplicity
formulas), for every tuple `a = (a_v)_{v ∣ p}` the patched multiplicity satisfies the
exact integer identity `(d.rankPiece a : ℤ) = (d.n.factorial : ℤ) * ∏ v, d.localMu v (a v)`
(retaining `n!` in `ℤ`, with no division by `n!` mod `p`) and
`Nontrivial (d.AutoSpace a) ↔ ∀ v, d.inLocalSupp v (a v)`. -/
theorem corollary_4_1_weights
    {V : Type*} [Fintype V] [DecidableEq V] {SerreAt : V → Type*}
    [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)]
    (d : UnitaryWeightCitedInputs V SerreAt) (a : ∀ v : V, SerreAt v) :
    (d.rankPiece a : ℤ) = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) ∧
    (Nontrivial (d.AutoSpace a) ↔ ∀ v : V, d.inLocalSupp v (a v)) := by
  sorry

/-! ### Section 5: Regular-MCM freeness, Weil–Deligne purity, Lemmas 5.2–5.3,
    Theorem 5.1, compact-type independence, and Corollaries 5.4–5.5 -/

/-- Section 5 (Stacks Tag 00NT / Auslander–Buchsbaum for Lemma 5.3). Let `R` be a
Noetherian local domain with fraction field `K` and a regular system of parameters
`xs : Fin d → R` generating `m_R`, and let `M` be a finitely generated `R`-module
for which `xs` is an `M`-regular sequence (`RegularLocalMCM R M`). Then `M` is free
over `R`, and `finrank_K (K ⊗_R M) = finrank_{k_R} (k_R ⊗_R M)`. -/
theorem regular_local_mcm_free_and_rank_eq_fibre
    {R K M : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : RegularLocalMCM R M) :
    Module.Free R M ∧
    Module.finrank K (TensorProduct R K M) =
      Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) M) := by
  sorry

/-- Section 5 (Lemma 5.2 inertia-projector rank splitting). For any finite-dimensional
vector space `V` with pairwise orthogonal idempotent projectors `proj τ` summing to
`1` and commuting with `N : End_K(V)`,
`finrank (range (N^i)) = ∑_τ finrank (range (N^i ∘ proj τ))`. -/
theorem inertia_projector_rank_split
    {K V Inert : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Inert] (sys : InertiaProjectorSystem K V Inert) (i : ℕ) :
    Module.finrank K (LinearMap.range (sys.N ^ i)) =
      ∑ τ : Inert, Module.finrank K (LinearMap.range ((sys.N ^ i).comp (sys.proj τ))) := by
  sorry

/-- Section 5 (Lemma 5.2 linear-algebra bound). For `U N = q⁻¹ N U` on a
finite-dimensional `K`-vector space where `U` splits over `S`, `rank(N^i) ≤ g_i(U)`
for every `i ≥ 1`. -/
theorem lemma_5_2_rank_le_gcd
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U N : Module.End K V) (q : Kˣ) (S : Finset K)
    (hcomm : U ∘ₗ N = ((q⁻¹ : Kˣ) : K) • (N ∘ₗ U))
    (hsplit : (⨆ α ∈ S, U.maxGenEigenspace α) = ⊤)
    (i : ℕ) (hi : 1 ≤ i) :
    Module.finrank K (LinearMap.range (N ^ i)) ≤ genEigenspaceGcd U q S i := by
  sorry

/-- Section 5 (Lemma 5.2 pure nested-interval strings). For a pure family of
Weil–Deligne `q`-strings with additive log-norm `v` satisfying `0 < v q` and common
logarithmic endpoint sum `w` (midpoint `w / 2`), covered by `S`,
`stringRankPow strings i = stringGcdDeg q strings S i` for every `i ≥ 1`. -/
theorem lemma_5_2_pure_strings_eq
    {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ) (strings : Fin m → WDString K) (S : Finset Kˣ)
    (hpure : IsPureStrings q v w strings)
    (hcov : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
      (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S)
    (i : ℕ) (hi : 1 ≤ i) :
    stringRankPow strings i = stringGcdDeg q strings S i := by
  sorry

/-- Lemma 5.2 (Purity forces generic monodromy). Given `d : PurePointCitedInputs`,
the pure point `x` has the same Jordan partition as the generic point `η` on every
inertia constituent `τ`. -/
theorem lemma_5_2_pure_generic_monodromy
    {K Keta : Type*} [Field K] [DecidableEq K] [Field Keta]
    {Inert : Type*} [Fintype Inert]
    (d : PurePointCitedInputs K Keta Inert) :
    ∀ τ : Inert, d.Q_x τ = d.Q_eta τ := by
  sorry

/-- Lemma 5.3 (Module finiteness, lying-over prime, and common componentwise rank
formula). Given `d : MonodromyRankCitedInputs`, every patched module `M_P` is finite
over `B`, every supported component quotient `B ⧸ primeOf D` is finite over `S_∞` and
possesses a prime ideal `y` lying over `augPrime`, and the generic ranks satisfy
`rank P D = H_{P, Q(D)}` if `D` is supported and `0` otherwise (derived using
`Localization.AtPrime q_y`, `LocalizedModule q_y.primeCompl (MP P)`, Stacks Tag 00NT,
and Lemma 5.2). -/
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
    (∀ P D, ¬ d.supported D → d.rank P D = 0) := by
  sorry

/-- Theorem 5.1(a) (eq. (8)). Under `d : MonodromyBoundCitedInputs` and any integral
left inverse `Hinv` of `H`, for every monodromy tuple `Q` the virtual cycle `B_Q`
satisfies `0 ≤ B_Q ≤ [R_Q/ϖ]_d` coefficient by coefficient on the framed special fibre. -/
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
    CycleLE (virtualCycleB Hinv d.typeCycle Q) (d.ringCycleQ Q) := by
  sorry

/-- Theorem 5.1(b) (eq. (9)). Under `d : MonodromyBoundCitedInputs` and any integral
left inverse `Hinv` of `H`, `j(B_Q)` equals the sum of `[D_0]` over supported
product components `D` with `Q(D) = Q`. -/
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
        cycleOfLengths (d.compLen D) := by
  sorry

/-- Theorem 5.1(c) (eq. (10) and equality criterion). Under `d : MonodromyBoundCitedInputs`
and any integral left inverse `Hinv` of `H`, `j([R_Q/ϖ]_d - B_Q)` equals the sum of
`[D_0]` over unsupported product components `D` with `Q(D) = Q`, and `B_Q = [R_Q/ϖ]_d`
if and only if every product component `D` with `Q(D) = Q` is supported. -/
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
      ∀ D : CompB, d.rankData.Q_of D = Q → d.rankData.supported D) := by
  sorry

/-- Section 5 (Compact-type family independence). Two admissible `MonodromyBoundCitedInputs`
sharing the same component-tuple map `Q_of`, component lengths `compLen`, auxiliary
lengths `auxLen`, and augmentation-point predicate `hasAugPointOn` produce the exact same
predicted cycle `B_Q`, without identifying their compact types. -/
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
    virtualCycleB Hinv₁ d₁.typeCycle Q = virtualCycleB Hinv₂ d₂.typeCycle Q := by
  sorry

/-- Corollary 5.4 (Automorphic existence criterion). Under `d : MonodromyBoundCitedInputs`
and any integral left inverse `Hinv` of `H`, `B_Q ≠ 0` if and only if there exists a
component `D : CompB` with `Q(D) = Q` satisfying `d.hasAugPointOn D`. -/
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
      ∃ D : CompB, d.rankData.Q_of D = Q ∧ d.hasAugPointOn D := by
  sorry

/-- Section 5 (Corollary 5.5 pro-`p` principal units triviality and 1-dim character
factorization). On any irreducible mod `p` division-algebra weight `w : DivAlgModPWeight p`
(with normal `p`-subgroup `P ≤ G`, residue-field quotient `G ⧸ P ≃* kDˣ`, and splitting
coefficient field `𝔽` of char `p`): (1) `P` acts trivially on `V`, (2) `dim_𝔽 V = 1`, and
(3) there exists a character `χ : kDˣ →* 𝔽ˣ` through which `w.rep` acts by scalar
multiplication. -/
theorem divAlg_mod_p_weight_is_residue_character
    {p : ℕ} [Fact p.Prime] (w : DivAlgModPWeight p) :
    (∀ (g : w.P) (v : w.V), w.rep (g : w.G) v = v) ∧
    Module.finrank w.𝔽 w.V = 1 ∧
    ∃ χ : w.kDˣ →* w.𝔽ˣ, ∀ (g : w.G) (v : w.V),
      w.rep g v = (χ (w.quotEquiv (QuotientGroup.mk g)) : w.𝔽) • v := by
  sorry

/-- Corollary 5.5(a) (Division-algebra effectivity). Under `d : DivisionAlgebraCitedInputs`,
Dotto's transfer `JL_p` followed by `cyc_{ρ̄}` is effective on every irreducible
mod `p` weight `w : DivAlgModPWeight p`. -/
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
    Effective (d.transferModP w) := by
  sorry

/-- Corollary 5.5(b) (Division-algebra discrete-series bound). Under
`d : DivisionAlgebraCitedInputs`, for every discrete series parameter `param`,
`d.transferDS param` is effective and bounded above by `(d.monoOf param).ringCycleQ (d.qDS param)`. -/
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
    CycleLE (d.transferDS param) ((d.monoOf param).ringCycleQ (d.qDS param)) := by
  sorry

end BreuilMezard
