-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Weights
public import BreuilMezard.Defs.Cycles
public import BreuilMezard.Defs.AuxLocalization
public import BreuilMezard.Defs.WeilDeligne
public import BreuilMezard.Defs.Patching
import BreuilMezard.Proofs.WeightsCycles
import BreuilMezard.Proofs.Crystalline
import BreuilMezard.Proofs.UnitaryWeights
import BreuilMezard.Proofs.AuxLocalization
import BreuilMezard.Proofs.WeilDeligne
import BreuilMezard.Proofs.Monodromy

@[expose] public section

namespace BreuilMezard

/-- Section 1.1. Comparison of positive and negative cyclotomic Hodge–Tate
normalizations (`ξ = -w_0 λ`) and oddness of the multiplier sign `μ(c_v) = -1`. -/
theorem ht_neg_twist_match (n : ℕ) (lam : Fin n → ℤ) :
    (∀ i : Fin n, htNegTwisted lam i = htPos (negWeight lam) i.rev) ∧
    (Antitone lam → Antitone (negWeight lam) ∧ StrictAnti (htPos lam)) ∧
    multiplierSign n = -1 :=
  ht_neg_twist_match_proof n lam

/-- Theorem 1.1(a) (eq. (1)). Existence and uniqueness of effective integral
cycles `Z_σ` on `X_red` giving the potentially crystalline stack cycle formula. -/
theorem theorem_1_1_stack
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, DecidableEq (FramedComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMData SerreWt TypeParam Rhobar StackComp FramedComp AuxComp) :
    ∃! Z : SerreWt → Cycle StackComp,
      (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ :=
  theorem_1_1_stack_proof d

/-- Theorem 1.1(b) (eq. (2)). Framed special-fibre cycle formula and effectivity
of the framed pullbacks `Z_σ(ρ̄)` for every residual representation `ρ̄`. -/
theorem theorem_1_1_framed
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
      ∀ t : TypeParam, d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z σ) :=
  theorem_1_1_framed_proof d Z hZ

/-- Theorem 1.1(c) (eq. (3)). Numerical Hilbert–Samuel multiplicity formula
for every residual representation `ρ̄`. -/
theorem theorem_1_1_numerical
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
        ∑ σ : SerreWt, d.mult t σ * hsMult (d.compHS r) (d.pullback r (Z σ)) :=
  theorem_1_1_numerical_proof d Z hZ

/-- Lemma 2.1. Propagation of split-globalization properties through the two
supplied quadratic base changes (`G = quadraticEnlarge² initial`), yielding
`4 ∣ [F^+ : ℚ]` and archimedean sign `μ(c_v) = -1`. -/
theorem lemma_2_1_globalization
    {p n : ℕ} {k₀ : Type*} [Field k₀] [Fintype k₀]
    (inp : GlobalizationInput p n k₀) :
    let G := inp.quadraticEnlarge (inp.quadraticEnlarge inp.initial)
    4 ∣ G.degFPlus ∧ G.unramifiedAtFinite ∧ G.splitsAboveP ∧ G.matchesLocal ∧
      G.unramifiedOutsideP ∧ G.fullImage ∧ G.adequate ∧ G.cyclotomicAvoidance ∧
      3 * n < Fintype.card k₀ ∧ G.hasPotDiagSeed ∧ G.archimedeanSign = -1 :=
  lemma_2_1_globalization_proof inp

/-- Lemma 2.2. Automorphic lift realizing any chosen tuple of geometric generic
components of regular potentially crystalline framed lifting rings at `v ∣ p`. -/
theorem lemma_2_2_prescribe
    {p n : ℕ} {Place : Type*} {Comp : Place → Type*}
    (inp : PrescribedComponentInput p n Place Comp)
    (tuple : ∀ v : Place, Comp v) :
    inp.realizedByAutomorphicLift tuple :=
  lemma_2_2_prescribe_proof inp tuple

/-- Section 2 (Lemma 2.3 eigenvalue avoidance). In any finite field `k_0` of
cardinality `> 3n` with `q ∈ k_0^×`, `q ≠ 1`, there exist `n` pairwise distinct
nonzero elements with no ratio equal to `q^{±1}`. -/
theorem lemma_2_3_avoiding_eigenvalues
    {k₀ : Type*} [Field k₀] [Fintype k₀]
    (n : ℕ) (q : k₀ˣ) (hq : q ≠ 1) (hcard : 3 * n < Fintype.card k₀) :
    ∃ δ : Fin n → k₀ˣ, AvoidingEigenvalues n q δ :=
  lemma_2_3_avoiding_eigenvalues_proof n q hq hcard

/-- Section 2 (Lemma 2.3 Iwahori separation). Distinct eigenvalues yield `n!`
distinct ordered Iwahori Hecke eigenvalue tuples, and the coset exponent identity holds. -/
theorem lemma_2_3_iwahori_separation
    {F : Type*} [Field F] {n : ℕ}
    (scale α : Fin n → Fˣ) (hα : Function.Injective α) :
    Function.Injective (heckeTuple scale α) ∧
    ∀ j : ℕ, iwahoriCosetExpTwice n j = (j : ℤ) * (1 - (j : ℤ)) :=
  lemma_2_3_iwahori_separation_proof scale α hα

/-- Lemma 2.3. Single ordered auxiliary localization at `v_1 ∤ p` realizing every
prescribed component tuple with characteristic-zero dimension one. -/
theorem lemma_2_3_ordered_localization
    {p n : ℕ} {k₀ : Type*} [Field k₀] [Fintype k₀] {Tuple : Type*}
    (inp : OrderedLocalizationInput p n k₀ Tuple) :
    ∃ (δ : Fin n → k₀ˣ) (w₀ : Equiv.Perm (Fin n)),
      AvoidingEigenvalues n inp.q δ ∧
      Function.Injective (heckeTuple inp.scale δ) ∧
      ∀ t : Tuple, inp.goodLocalization δ w₀ t :=
  lemma_2_3_ordered_localization_proof inp

/-- Section 3.1. Multiplication by a nonzero effective cycle on an independent
factor is injective and reflects effectivity and coefficientwise inequalities. -/
theorem cycleEmbed_injective_and_reflects_effective
    {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) (heff : Effective A₀) (hne : A₀ ≠ 0) :
    Function.Injective (cycleEmbed (C₁ := C₁) A₀) ∧
    (∀ Z : Cycle C₁, Effective (cycleEmbed A₀ Z) ↔ Effective Z) ∧
    (∀ Z₁ Z₂ : Cycle C₁, CycleLE (cycleEmbed A₀ Z₁) (cycleEmbed A₀ Z₂) ↔ CycleLE Z₁ Z₂) :=
  cycleEmbed_injective_and_reflects_effective_proof A₀ heff hne

/-- Proposition 3.1 (eq. (6)). The special-fibre cycle of the patched module
`M(T/ϖ)` equals `j([R^{crys}_{ρ̄}(λ, τ)/ϖ]_d)`. -/
theorem proposition_3_1_patch
    {C₀ C_A F₀ F_A : Type*} [Fintype C₀] [Fintype C_A]
    [DecidableEq F₀] [DecidableEq F_A]
    (inp : PatchingCycleInput C₀ C_A F₀ F_A) :
    inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle :=
  proposition_3_1_patch_proof inp

/-- Section 3.3 (eq. (7)). Extension of the patching-cycle identity `[M(V)]_h = j(cyc_{ρ̄}([V]))`
to every finite-dimensional mod `p` representation `V` with Jordan–Hölder multiplicities `multV`. -/
theorem section_3_3_any_mod_p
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
    patchedV = cycleEmbed (d.auxCycle r) (∑ σ : SerreWt, multV σ • d.pullback r (Z σ)) :=
  section_3_3_any_mod_p_proof d Z hZ r multV patchedV hV

/-- Section 3.3. Every upper unitriangular integer matrix has determinant 1 and
an integral inverse over `ℤ`. -/
theorem unitriangular_integral_inverse
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix ι ι ℤ) (hM : IsUnitriangular M) :
    M.det = 1 ∧ IsIntInvertible M :=
  unitriangular_integral_inverse_proof M hM

/-- Section 4 (Corollary 4.1 unimodularity). Any finite tensor (Kronecker)
product of unitriangular integer matrices is invertible over `ℤ`. -/
theorem corollary_4_1_tensor_invertible
    {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
    [∀ v, Fintype (ι v)] [∀ v, LinearOrder (ι v)]
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) (hd : ∀ v, IsUnitriangular (d v)) :
    IsIntInvertible (tensorMatrix d) :=
  corollary_4_1_tensor_invertible_proof d hd

/-- Corollary 4.1. Fixed-level Serre weight support criterion on a definite
unitary group, together with the exact multiplicity formula `e_a = n! ∏_v μ_{a_v}(ρ̄_v)`. -/
theorem corollary_4_1_weights
    {V : Type*} [Fintype V] [DecidableEq V] {SerreAt : V → Type*}
    [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)]
    (d : UnitaryWeightData V SerreAt) (a : ∀ v : V, SerreAt v) :
    d.patchedE a = (d.n.factorial : ℤ) * ∏ v : V, d.localMu v (a v) ∧
    (d.spaceNonzero a ↔ ∀ v : V, d.inLocalSupp v (a v)) :=
  corollary_4_1_weights_proof d a

/-- Theorem 5.1(a) (eq. (8)). Two-sided coefficientwise bound `0 ≤ B_Q ≤ [R_Q/ϖ]_d`
for each generic monodromy tuple `Q`. -/
theorem theorem_5_1_bound
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    Effective (virtualCycleB Hinv d.typeCycle Q) ∧
    CycleLE (virtualCycleB Hinv d.typeCycle Q) (d.ringCycleQ Q) :=
  theorem_5_1_bound_proof d Hinv hinv Q

/-- Theorem 5.1(b) (eq. (9)). Identification of `j(B_Q)` as the sum of `[D_0]`
over supported product components `D` with `Q(D) = Q`. -/
theorem theorem_5_1_vis
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    cycleEmbed d.auxCycle (virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∈ d.supported),
        d.compCycle D :=
  theorem_5_1_vis_proof d Hinv hinv Q

/-- Theorem 5.1(c) (eq. (10) and equality criterion). Identification of the
auxiliary defect `j([R_Q/ϖ]_d - B_Q)` over unsupported components and exact
characterization of equality `B_Q = [R_Q/ϖ]_d`. -/
theorem theorem_5_1_defect_and_equality
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1) (Q : MonTuple) :
    cycleEmbed d.auxCycle (d.ringCycleQ Q - virtualCycleB Hinv d.typeCycle Q) =
      ∑ D ∈ Finset.univ.filter (fun D => d.Q_of D = Q ∧ D ∉ d.supported),
        d.compCycle D ∧
    (virtualCycleB Hinv d.typeCycle Q = d.ringCycleQ Q ↔
      ∀ D : CompB, d.Q_of D = Q → D ∈ d.supported) :=
  theorem_5_1_defect_and_equality_proof d Hinv hinv Q

/-- Section 5 (compact-type family independence). Two admissible families of
compact types on the same geometric patching base, each detecting the components
that carry a characteristic-zero augmentation point, produce the exact same
predicted cycle `B_Q` without identifying the compact types themselves. -/
theorem section_5_compact_type_independence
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
    virtualCycleB Hinv₁ d₁.typeCycle Q = virtualCycleB Hinv₂ d₂.typeCycle Q :=
  section_5_compact_type_independence_proof d₁ d₂ hQ hcomp haux hasAugPoint hdet₁ hdet₂
    Hinv₁ Hinv₂ hinv₁ hinv₂ Q

/-- Section 5 (Lemma 5.2 linear-algebra bound). For `U N = q^{-1} N U` on a
finite-dimensional space where `U` splits over `S`, `rank(N^i) ≤ g_i(U)`. -/
theorem lemma_5_2_rank_le_gcd
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U N : Module.End K V) (q : Kˣ) (S : Finset K)
    (hcomm : U ∘ₗ N = ((q⁻¹ : Kˣ) : K) • (N ∘ₗ U))
    (hsplit : (⨆ α ∈ S, U.maxGenEigenspace α) = ⊤)
    (i : ℕ) (hi : 1 ≤ i) :
    Module.finrank K (LinearMap.range (N ^ i)) ≤ genEigenspaceGcd U q S i :=
  lemma_5_2_rank_le_gcd_proof U N q S hcomm hsplit i hi

/-- Section 5 (Lemma 5.2 pure nested-interval strings). For a pure family of
Weil–Deligne `q`-strings with common logarithmic midpoint, `rank(N^i) = g_i`. -/
theorem lemma_5_2_pure_strings_eq
    {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ) (strings : Fin m → WDString K) (S : Finset Kˣ)
    (hpure : IsPureStrings q v w strings)
    (hcov : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
      (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S)
    (i : ℕ) (hi : 1 ≤ i) :
    stringRankPow strings i = stringGcdDeg q strings S i :=
  lemma_5_2_pure_strings_eq_proof q v w strings S hpure hcov i hi

/-- Lemma 5.2. A pure Weil–Deligne point on a component of the local generic
fibre has the generic monodromy tuple of that component on every inertia constituent. -/
theorem lemma_5_2_pure_generic_monodromy
    {K : Type*} [Field K] [DecidableEq K] {Inert : Type*} [Fintype Inert]
    (d : PurePointData K Inert) :
    ∀ τ : Inert, d.Q_x τ = d.Q_eta τ :=
  lemma_5_2_pure_generic_monodromy_proof d

/-- Lemma 5.3. Generic rank formula for `M_P` on each component `D` of `B`:
`rank_D M_P = H_{P, Q(D)}` if `D` is supported and `0` otherwise. -/
theorem lemma_5_3_ranks
    {K : Type*} [Field K] [DecidableEq K] {Inert : Type*} [Fintype Inert]
    {MonTuple CompB : Type*}
    (d : MonodromyRankInput K Inert MonTuple CompB) :
    (∀ P D, d.supported D → d.rank P D = d.H P (d.Q_of D)) ∧
    (∀ P D, ¬ d.supported D → d.rank P D = 0) :=
  lemma_5_3_ranks_proof d

/-- Corollary 5.4. Nonvanishing of `B_Q` is equivalent to the existence of a
characteristic-zero localized automorphic eigensystem with monodromy tuple `Q`. -/
theorem corollary_5_4_exists
    {MonTuple CompB FramedComp AuxComp : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : MonodromyBoundData MonTuple CompB FramedComp AuxComp)
    (Hinv : Matrix MonTuple MonTuple ℤ) (hinv : Hinv * d.H = 1)
    (hasAutomorphicPoint : MonTuple → Prop)
    (hmin : ∀ Q, hasAutomorphicPoint Q ↔ ∃ D : CompB, d.Q_of D = Q ∧ D ∈ d.supported)
    (Q : MonTuple) :
    virtualCycleB Hinv d.typeCycle Q ≠ 0 ↔ hasAutomorphicPoint Q :=
  corollary_5_4_exists_proof d Hinv hinv hasAutomorphicPoint hmin Q

/-- Corollary 5.5(a). Dotto's transfer `JL_p` followed by `cyc_{ρ̄}` is effective
on every irreducible mod `p` weight of `O_D^×`. -/
theorem corollary_5_5_division_effective
    {MonTuple CompB FramedComp AuxComp ModPWeight DSParam : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : DivisionAlgebraData MonTuple CompB FramedComp AuxComp ModPWeight DSParam)
    (w : ModPWeight) :
    Effective (d.transferModP w) :=
  corollary_5_5_division_effective_proof d w

/-- Corollary 5.5(b). For a discrete series inertial type `τ` and labelled weight
`λ`, `cyc_{ρ̄}(JL_p(red σ_D(τ, λ)))` is effective and bounded above by the special
cycle of the generically discrete series locus. -/
theorem corollary_5_5_division_bound
    {MonTuple CompB FramedComp AuxComp ModPWeight DSParam : Type*}
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB] [DecidableEq FramedComp] [DecidableEq AuxComp]
    (d : DivisionAlgebraData MonTuple CompB FramedComp AuxComp ModPWeight DSParam)
    (param : DSParam) :
    Effective (d.transferDS param) ∧
    CycleLE (d.transferDS param) ((d.monoOf param).ringCycleQ (d.qDS param)) :=
  corollary_5_5_division_bound_proof d param

end BreuilMezard
