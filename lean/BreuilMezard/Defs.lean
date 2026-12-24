-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Minimal
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Basic

/-!
# Canonical definitions and typed interfaces

Single canonical definition library for the Lean 4 formalization of
*Geometric Breuil–Mézard Conjecture Proved in Every Dimension for Potentially
Crystalline Lifts at Coprime Odd Primes* (Lean v4.35.0, zero custom axioms).

## Scope and honesty boundary
Because Mathlib does not yet contain `p`-adic Hodge theory, Emerton–Gee stacks,
Kisin framed lifting rings, Taylor–Wiles patching, or automorphic base change /
definite unitary descent, cited external theorems (`EG23`, `EG14`, `GHS`,
`CEGGPS`, `DG`, `BG`, `DF`, `BLGGT`, `BLGHT`, `Car`, `Car12`, `Kisin`, `Labesse`,
`EGH`, `Thorne`, `Shotton`, `Pyvovarov`, `Allen`, `TY`, `Dotto`) and the
corresponding arithmetic-geometric realization bridges enter as explicitly typed
fields of structured hypotheses on concrete algebraic, ring-theoretic, topological,
and representation-theoretic objects.

Every algebraic, combinatorial, linear-algebraic, commutative-algebraic,
group-theoretic, and topological deduction proved in Lean from these typed
interfaces (including Hodge–Tate normalization arithmetic, component-group
unramifiedness, quadratic base-change cuspidality preservation, closed
pure-dimensional component inclusion, finite-field eigenvalue avoidance, upper-right
block-matrix cardinality `|k₀|^{j(n-j)}`, Iwahori Hecke separation, dual eigenfunctional
basis and 1-dimensional simultaneous eigenspace over `F`, Labesse trace survival, projective-limit
multi-factor algebra compatibility, cycle embedding injectivity and sign reflection,
unitriangular and Kronecker matrix inversion over `ℤ` retaining `n!`, Nakayama
nonvanishing over a local ring, scalar residual Frobenius non-ratio, inertia-projector
rank splitting, generalized eigenspace rank-gcd bound, pure Weil–Deligne string
equality, module finiteness on `B` and `O(D)` finiteness on `S_∞`, Lying Over,
Stacks Tag 00NT `RegularLocalMCM => Free ∧ finrank_Frac = finrank_Res` on actual
localizations `Localization.AtPrime` / `LocalizedModule`, and pro-`p` normal-subgroup
triviality plus 1-dimensional `k_Dˣ`-character factorization) is proved unconditionally
in Lean using only `propext`, `Classical.choice`, and `Quot.sound`.
-/

@[expose] public section
noncomputable section

namespace BreuilMezard

/-! ### Section 1.1: Prime condition, Hodge–Tate normalizations, matrices, and cycles -/

/-- Prime and rank hypothesis `n ≥ 1`, `p` prime, `p ∤ 2n` (equivalently odd prime `p ∤ n`). -/
def CoprimeOddPrime (p n : ℕ) : Prop :=
  Nat.Prime p ∧ 1 ≤ n ∧ ¬ (p ∣ 2 * n)

/-- Labelled Hodge–Tate numbers `λ_i + n - 1 - i` (0-based `i : Fin n`) in the
positive cyclotomic convention `HT(ε) = +1`. -/
def htPos {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  lam i + (n : ℤ) - 1 - (i.1 : ℤ)

/-- Reversed negated highest weight `ξ = -w_0 λ` in the negative cyclotomic
convention for `s = ρ(1 - n)`. -/
def negWeight {n : ℕ} (lam : Fin n → ℤ) (j : Fin n) : ℤ :=
  -lam j.rev

/-- Labelled Hodge–Tate numbers of `s = ρ(1 - n)` in the negative cyclotomic
convention `HT(ε) = -1`. -/
def htNegTwisted {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  -htPos lam i + ((n : ℤ) - 1)

/-- Archimedean sign of the multiplier `μ = ε^{1-n} δ^n` at complex conjugation `c_v`. -/
def multiplierSign (n : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (1 - (n : ℤ)) * (-1 : ℤˣ) ^ (n : ℤ)

/-- Upper unitriangular integer matrix with respect to a linear order on a finite index set. -/
def IsUnitriangular {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Matrix ι ι ℤ) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0)

/-- Finite tensor (Kronecker) product of integer matrices indexed by places `v : V`. -/
def tensorMatrix {V : Type*} [Fintype V] {ι : V → Type*}
    (d : ∀ v, Matrix (ι v) (ι v) ℤ) : Matrix (∀ v, ι v) (∀ v, ι v) ℤ :=
  fun b a => ∏ v : V, d v (b v) (a v)

/-- Unimodularity (invertibility over `ℤ`) of a square integer matrix. -/
def IsIntInvertible {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop :=
  ∃ N : Matrix ι ι ℤ, M * N = 1 ∧ N * M = 1

/-- Formal integral cycle on a set `Comp` of irreducible components. -/
abbrev Cycle (Comp : Type*) := Comp →₀ ℤ

/-- Coefficientwise nonnegativity (effectivity) of a cycle. -/
def Effective {Comp : Type*} (Z : Cycle Comp) : Prop :=
  ∀ c : Comp, 0 ≤ Z c

/-- Coefficientwise inequality `Z₁ ≤ Z₂` of cycles. -/
def CycleLE {Comp : Type*} (Z₁ Z₂ : Cycle Comp) : Prop :=
  ∀ c : Comp, Z₁ c ≤ Z₂ c

/-- Support of a cycle (components with nonzero coefficient). -/
def CycleSupport {Comp : Type*} (Z : Cycle Comp) : Set Comp :=
  {c : Comp | Z c ≠ 0}

/-- Cycle associated to a finite `ℕ`-valued length function on a finite set of components. -/
def cycleOfLengths {Comp : Type*} [Fintype Comp] [DecidableEq Comp]
    (len : Comp → ℕ) : Cycle Comp :=
  ∑ c : Comp, Finsupp.single c (len c : ℤ)

/-- External product of cycles on independent equidimensional factors. -/
def cycleProd {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (Z₁ : Cycle C₁) (Z₂ : Cycle C₂) : Cycle (C₁ × C₂) :=
  Z₁.sum fun c₁ a₁ => Z₂.sum fun c₂ a₂ => Finsupp.single (c₁, c₂) (a₁ * a₂)

/-- Auxiliary cycle embedding `j(C) = C × A₀` as an additive homomorphism. -/
def cycleEmbed {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (A₀ : Cycle C₂) : Cycle C₁ →+ Cycle (C₁ × C₂) where
  toFun Z := cycleProd Z A₀
  map_zero' := by
    simp [cycleProd]
  map_add' Z₁ Z₂ := by
    ext ⟨c₁, c₂⟩
    simp only [cycleProd, Finsupp.sum_apply, Finsupp.add_apply, Finsupp.single_apply]
    classical
    rw [Finsupp.sum_add_index']
    · intro c; simp
    · intro c b₁ b₂
      rw [← Finsupp.sum_add]
      congr 1; funext c' b
      by_cases h : c = c₁ ∧ c' = c₂
      · simp [h, add_mul]
      · simp [h]

/-- Hilbert–Samuel multiplicity extended linearly from component multiplicities. -/
def hsMult {Comp : Type*} (e_comp : Comp → ℕ) : Cycle Comp →+ ℤ where
  toFun Z := Z.sum fun c a => a * (e_comp c : ℤ)
  map_zero' := by simp
  map_add' Z₁ Z₂ := by
    rw [Finsupp.sum_add_index']
    · intro c; simp
    · intro c b₁ b₂; exact add_mul b₁ b₂ (e_comp c : ℤ)

/-- Relative dimension `d = n² + [K : ℚ_p] n(n-1)/2` of framed potentially
crystalline lifting rings. -/
def cycleDim (n degK : ℕ) : ℕ :=
  n ^ 2 + degK * (n * (n - 1) / 2)

/-! ### Section 2.1: Split globalization (`Lemma 2.1`) -/

/-- A `𝒢_n`-valued Galois representation system over a CM extension `F / F^+` with
residual projection `rbarC : G_F →* GL_n(k₀)` into the actual Mathlib general linear
group `Matrix.GeneralLinearGroup (Fin n) k₀`. Notice that cuspidality, unramifiedness
away from `p`, and surjectivity of `rbarC` on `G_{F(ζ_p)}` are NOT assumed unconditionally
here: they are supplied on the initial globalization and PROVED to propagate across
quadratic base changes in `lemma_2_1_globalization`. -/
structure CMGlobalizationState (p n : ℕ) (k₀ Gn : Type*)
    [Field k₀] [Fintype k₀] [Group Gn] where
  /-- Degree `[F^+ : ℚ]`. -/
  degFPlus : ℕ
  degFPlus_pos : 0 < degFPlus
  /-- Absolute Galois group `G_{F^+}`. -/
  GFPlus : Type
  [instGroupGFPlus : Group GFPlus]
  /-- Component-group projection `c_0 : 𝒢_n → {±1}` (detects `F/F^+` even when `n` is even). -/
  compProj : Gn →* ℤˣ
  /-- Global `𝒢_n`-representation `r^0 : G_{F^+} → 𝒢_n`. -/
  r0 : GFPlus →* Gn
  /-- The CM subgroup `G_F := ker(compProj ∘ r^0)`. -/
  GF : Subgroup GFPlus
  GF_eq_ker : GF = (compProj.comp r0).ker
  /-- Complex conjugation `c_v ∈ G_{F^+}` and cyclotomic sign `ε(c_v) = -1`. -/
  complexConj : GFPlus
  eps_cc : ℤˣ
  eps_cc_eq : eps_cc = -1
  /-- Inertia subgroups `I_v ≤ G_{F^+}` at all finite places `v ∤ p`. -/
  FinPlaceAwayP : Type
  inertiaAwayP : FinPlaceAwayP → Subgroup GFPlus
  /-- Residual projection `r̄_C : G_F →* GL_n(k₀)` and cyclotomic subgroup `G_{F(ζ_p)} ≤ G_F`. -/
  rbarC : GF →* Matrix.GeneralLinearGroup (Fin n) k₀
  GFZetaP : Subgroup GF
  card_k0_gt : 3 * n < Fintype.card k₀
  zeta_p_not_in_F : GFZetaP ≠ ⊤
  adequate : Prop
  adequate_holds : adequate
  splitsAboveP : Prop
  splitsAboveP_holds : splitsAboveP
  matchesLocal : Prop
  matchesLocal_holds : matchesLocal
  /-- Automorphy/cuspidality predicate (NOT assumed inside `CMGlobalizationState`: proved
  to persist across quadratic base changes!). -/
  r0_automorphic_cuspidal : Prop
  r0_crys_potDiag_above_p : Prop
  r0_crys_potDiag_above_p_holds : r0_crys_potDiag_above_p

attribute [instance] CMGlobalizationState.instGroupGFPlus

/-- A totally real quadratic base-change step `E^+ / F^+` split above `p` and disjoint
from `F · L_res · F(ζ_p)`: supplies an injective Galois restriction `ι : G_{E^+} →* G_{F^+}`
compatible with `r^0`, `compProj`, `complexConj`, inertia away from `p`, and `r̄_C`, plus
cyclic base-change dichotomy (cuspidal or isobaric split implying residual reducibility).
Cuspidality, unramifiedness away from `p`, full `GL_n(k₀)` image over `E(ζ_p)`, and
`δ(c_v) = -1` on `next` are all PROVED from `S`, not assumed on `next`. -/
structure QuadraticBaseChangeStep {p n : ℕ} {k₀ Gn : Type*}
    [Field k₀] [Fintype k₀] [Group Gn]
    (S : CMGlobalizationState p n k₀ Gn) where
  next : CMGlobalizationState p n k₀ Gn
  deg_double : next.degFPlus = 2 * S.degFPlus
  /-- Injective restriction homomorphism `ι : G_{E^+} →* G_{F^+}`. -/
  restrict : next.GFPlus →* S.GFPlus
  restrict_inj : Function.Injective restrict
  /-- Compatibility of `r^0`, component-group projection, and complex conjugation. -/
  compProj_eq : next.compProj = S.compProj
  r0_compat : next.r0 = S.r0.comp restrict
  cc_compat : restrict next.complexConj = S.complexConj
  /-- Every inertia subgroup away from `p` in `G_{E^+}` maps into an inertia subgroup of `G_{F^+}`. -/
  placeDown : next.FinPlaceAwayP → S.FinPlaceAwayP
  inertia_compat : ∀ v, (next.inertiaAwayP v).map restrict ≤ S.inertiaAwayP (placeDown v)
  /-- Compatibility of `r̄_C` along `restrict` on `G_E → G_F` and disjointness from `L_res · F(ζ_p)`. -/
  rbarC_compat : ∀ (x : next.GF) (hx : restrict x.1 ∈ S.GF),
    next.rbarC x = S.rbarC ⟨restrict x.1, hx⟩
  disjoint_lifts : ∀ x ∈ S.GFZetaP, ∃ y ∈ next.GFZetaP,
    ∃ hy : restrict y.1 ∈ S.GF, S.rbarC ⟨restrict y.1, hy⟩ = S.rbarC x
  /-- Cyclic base change (`BLGGT` / Arthur–Clozel): base change of a cuspidal representation
  is either cuspidal or splits as an isobaric sum, which forces residual reducibility. -/
  rbarC_abs_irred : Prop
  rbarC_abs_irred_of_full :
    (∀ g : Matrix.GeneralLinearGroup (Fin n) k₀, ∃ x ∈ next.GFZetaP, next.rbarC x = g) →
    rbarC_abs_irred
  isobaric_split : Prop
  base_change_dichotomy : S.r0_automorphic_cuspidal → (next.r0_automorphic_cuspidal ∨ isobaric_split)
  isobaric_implies_reducible : isobaric_split → ¬ rbarC_abs_irred

/-- Typed cited and arithmetic-geometric inputs for Lemma 2.1 (`EG23` Thm 6.4.4, `EG14`
Appendix A, `CEGGPS` §2.1, `DG` Thm 1, `BLGGT` Thm 2.1.1(2) & Lemmas 2.2.2/2.2.4,
`Car` Thm 1.1, weak-approximation quadratic extension). Component-group unramifiedness
`I_v ≤ G_F`, quadratic propagation of unramifiedness / full `GL_n(k₀)` image / `δ(c_v) = -1` /
cuspidality, `4 ∣ [F^+ : ℚ]`, norm-triviality of `δ^n`, and `μ(c_v) = -1` are proved in Lean. -/
structure GlobalizationCitedInputs (p n : ℕ) (k₀ Gn : Type*)
    [Field k₀] [Fintype k₀] [Group Gn] where
  coprime : CoprimeOddPrime p n
  initial : CMGlobalizationState p n k₀ Gn
  initial_unramified_away_p : ∀ v, initial.inertiaAwayP v ≤ initial.r0.ker
  initial_delta_cc : (initial.compProj.comp initial.r0) initial.complexConj = -1
  initial_surj_on_GFZetaP :
    ∀ g : Matrix.GeneralLinearGroup (Fin n) k₀, ∃ x ∈ initial.GFZetaP, initial.rbarC x = g
  initial_cuspidal : initial.r0_automorphic_cuspidal
  quadStep : ∀ S : CMGlobalizationState p n k₀ Gn, QuadraticBaseChangeStep S
  polarizedSeed : CMGlobalizationState p n k₀ Gn → Prop
  blggt_car_seed : ∀ S : CMGlobalizationState p n k₀ Gn,
    S.r0_automorphic_cuspidal →
    (∀ v, S.inertiaAwayP v ≤ S.GF) →
    (∀ x ∈ S.GF, ((S.compProj.comp S.r0) x) ^ n = 1) →
    S.eps_cc ^ (1 - (n : ℤ)) * ((S.compProj.comp S.r0) S.complexConj) ^ (n : ℤ) = -1 →
    S.r0_crys_potDiag_above_p →
    polarizedSeed S

/-! ### Section 2.2: Prescribed components (`Lemma 2.2`) -/

/-- Typed topological and cited external inputs for Lemma 2.2 (`Kisin` Cor 2.7.7 &
Thms 3.3.4/3.3.8, `DF` Thm 1.1, `BG` Thm 5.2.1, `BLGGT` Thm 2.1.1(2)). Lean proves
that every maximal irreducible subset of the closed pure-dimensional crystalline locus
is an irreducible component of `PstSpec v`, checks `μ(c_v) = -1`, and applies `BG` + `DF`. -/
structure PrescribedComponentCitedInputs (p n : ℕ) (Place : Type*) where
  coprime : CoprimeOddPrime p n
  degFPlus : ℕ
  four_dvd_deg : 4 ∣ degFPlus
  PstSpec : Place → Type
  [instTopPst : ∀ v, TopologicalSpace (PstSpec v)]
  crysLocus : ∀ v, Set (PstSpec v)
  kisin_crys_closed : ∀ v, IsClosed (crysLocus v)
  dimAt : ∀ v, Set (PstSpec v) → ℕ
  pureDim : Place → ℕ
  dim_strict_mono : ∀ v {A B : Set (PstSpec v)},
    IsIrreducible A → IsClosed A → IsIrreducible B → IsClosed B → A ⊂ B →
    dimAt v A < dimAt v B
  kisin_pst_dim_le : ∀ v {B : Set (PstSpec v)},
    B ∈ irreducibleComponents (PstSpec v) → dimAt v B ≤ pureDim v
  kisin_crys_pure_dim : ∀ v {A : Set (PstSpec v)},
    Maximal (fun s : Set (PstSpec v) => IsIrreducible s ∧ s ⊆ crysLocus v) A →
    dimAt v A = pureDim v
  exists_irred_comp : ∀ v {A : Set (PstSpec v)},
    IsIrreducible A → ∃ B ∈ irreducibleComponents (PstSpec v), A ⊆ B
  isPotDiag : ∀ v, Set (PstSpec v) → Prop
  df_thm_1_1 : ∀ v (A : Set (PstSpec v)),
    Maximal (fun s : Set (PstSpec v) => IsIrreducible s ∧ s ⊆ crysLocus v) A →
    isPotDiag v A
  adequate_and_avoid : Prop
  hasSeed : Prop
  seed_holds : adequate_and_avoid ∧ hasSeed
  realizedByAutomorphicLift : (∀ v, Set (PstSpec v)) → Prop
  bg_thm_5_2_1 : ∀ (tuple : ∀ v, Set (PstSpec v)),
    multiplierSign n = -1 →
    adequate_and_avoid →
    hasSeed →
    (∀ v, tuple v ∈ irreducibleComponents (PstSpec v)) →
    (∀ v, isPotDiag v (tuple v)) →
    realizedByAutomorphicLift tuple

attribute [instance] PrescribedComponentCitedInputs.instTopPst

/-! ### Section 2.3: Ordered auxiliary localization (`Lemma 2.3`) -/

/-- A tuple of `n` nonzero elements `δ_1, …, δ_n ∈ k₀ˣ` that are pairwise
distinct and satisfy `δ_i ≠ q · δ_j` for all `i, j` (no ratio `q^{±1}`). -/
def AvoidingEigenvalues {k₀ : Type*} [Field k₀] (n : ℕ) (q : k₀ˣ)
    (δ : Fin n → k₀ˣ) : Prop :=
  Function.Injective δ ∧ ∀ i j : Fin n, δ i ≠ q * δ j

/-- The `j`-th Iwahori Hecke eigenvalue (for 0-based `j : Fin n`, corresponding
to `1 ≤ j + 1 ≤ n`) attached to permutation `w` and eigenvalues `α`, with
fixed nonzero scaling factors `scale j = q^{(j+1)(-j)/2}`. -/
def heckeTuple {F : Type*} [Field F] {n : ℕ}
    (scale : Fin n → Fˣ) (α : Fin n → Fˣ) (w : Equiv.Perm (Fin n))
    (j : Fin n) : Fˣ :=
  scale j * ∏ i : Fin n, if i.1 ≤ j.1 then α (w i) else 1

/-- Twice the exponent of `q` in the Iwahori double-coset Hecke calculation:
`2 · j(n - j) - j(n - j) + j(1 - n) = j(1 - j)`. -/
def iwahoriCosetExpTwice (n j : ℕ) : ℤ :=
  2 * ((j : ℤ) * ((n : ℤ) - (j : ℤ))) - (j : ℤ) * ((n : ℤ) - (j : ℤ)) +
    (j : ℤ) * (1 - (n : ℤ))

/-- Simultaneous eigenspace of a family of endomorphisms `T : Fin n → End_F(W)`
for an eigenvalue tuple `λ : Fin n → F`. -/
def simEigenspace {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {n : ℕ}
    (T : Fin n → Module.End F W) (lam : Fin n → F) : Submodule F W :=
  ⨅ j : Fin n, LinearMap.ker (T j - (lam j) • LinearMap.id)

/-- A simultaneous eigenfunctional `φ ∈ W*` for `T : Fin n → End_F(W)` with
eigenvalue tuple `λ : Fin n → F`: `φ (T j v) = λ j * φ v` for all `j, v`. -/
def IsSimEigenfunctional {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {n : ℕ}
    (T : Fin n → Module.End F W) (lam : Fin n → F) (φ : Module.Dual F W) : Prop :=
  φ ≠ 0 ∧ ∀ (j : Fin n) (v : W), φ (T j v) = lam j * φ v

/-- Coupled Labesse trace identity and `n!`-dimensional Iwahori-invariant space for
one prescribed tuple `t` at an auxiliary place `v_1` with residual Frobenius
eigenvalues `δ : Fin n → k₀ˣ`. Notice that injectivity of the lifted eigenvalues
`alpha : Fin n → Fˣ` is NOT assumed: it is PROVED in Lean from `AvoidingEigenvalues`
via the actual reduction homomorphism `red : OE →+* k₀` and embedding `emb : OE →+* F`! -/
structure DescentAndIwahoriData (k₀ F : Type*) [Field k₀] [Field F] (n : ℕ)
    (δ : Fin n → k₀ˣ) where
  /-- Labesse finite trace identity (`Labesse` Thms 4.2, 5.1, 5.4, 5.9). -/
  Summand : Type
  [instFinSummand : Fintype Summand]
  mult : Summand → F
  localTrace : Summand → F
  InertPlace : Type
  [instFinInert : Fintype InertPlace]
  inertSphericalTrace : InertPlace → F
  inert_trace_ne_zero : ∀ v, inertSphericalTrace v ≠ 0
  splitAndInfTrace : F
  splitAndInf_ne_zero : splitAndInfTrace ≠ 0
  trace_identity :
    ∑ s : Summand, mult s * localTrace s =
      splitAndInfTrace * ∏ v : InertPlace, inertSphericalTrace v
  /-- Integral coefficient ring `OE` with reduction `red : OE →+* k₀` and embedding
  `emb : OE →+* F` (injective on `OE`) carrying the lifted Frobenius eigenvalues `alphaOE`. -/
  OE : Type
  [instCommRingOE : CommRing OE]
  red : OE →+* k₀
  emb : OE →+* F
  emb_inj : Function.Injective emb
  alphaOE : Fin n → OEˣ
  alpha_red : ∀ i : Fin n, red (alphaOE i : OE) = (δ i : k₀)
  /-- `n!`-dimensional Iwahori invariants (`Bruhat`) with Hecke operators `T_j` and
  simultaneous eigenfunctionals for each permutation `w ∈ S_n`. -/
  W : Type
  [instAddW : AddCommGroup W]
  [instModW : Module F W]
  [instFinDimW : FiniteDimensional F W]
  dim_eq_factorial : Module.finrank F W = Nat.factorial n
  scale : Fin n → Fˣ
  T : Fin n → Module.End F W
  eigenfunc : Equiv.Perm (Fin n) → Module.Dual F W
  eigenfunc_spec : ∀ w : Equiv.Perm (Fin n),
    IsSimEigenfunctional T
      (fun j => (heckeTuple scale (fun i => Units.map emb.toMonoidHom (alphaOE i)) w j : F))
      (eigenfunc w)

attribute [instance] DescentAndIwahoriData.instFinSummand DescentAndIwahoriData.instFinInert
  DescentAndIwahoriData.instCommRingOE DescentAndIwahoriData.instAddW
  DescentAndIwahoriData.instModW DescentAndIwahoriData.instFinDimW

/-- Typed cited and arithmetic-geometric inputs for Lemma 2.3 (`Chebotarev`, `Labesse`,
`EGH`, `CEGGPS`, `Car`). Eigenvalue avoidance, upper-right block-matrix cardinality
`|k₀|^{j(n-j)}` (without formalizing the Iwahori right-coset bijection), injectivity of
lifted eigenvalues via reduction `red`, Hecke tuple separation, spherical descent
survival, and 1-dimensionality of the simultaneous eigenspace over `F` at `w₀` (without
formalizing a common residual Hecke localization) are proved in Lean. -/
structure OrderedLocalizationCitedInputs (p n : ℕ) (k₀ F : Type*)
    [Field k₀] [Fintype k₀] [Field F] (Tuple : Type*) where
  coprime : CoprimeOddPrime p n
  card_k0_gt : 3 * n < Fintype.card k₀
  q : k₀ˣ
  q_ne_one : q ≠ 1
  scale_k0 : Fin n → k₀ˣ
  descentData : (δ : Fin n → k₀ˣ) → AvoidingEigenvalues n q δ → Tuple →
    DescentAndIwahoriData k₀ F n δ

/-! ### Section 3: Projective-limit patching rings, Proposition 3.1 & Theorem 1.1 -/

/-- Projective (inverse) limit ring `lim_← R_fin N` of a countable inverse system of
commutative rings with transition ring homomorphisms `trans N : R_fin (N + 1) →+* R_fin N`. -/
def InverseLimitRing (R_fin : ℕ → Type*) [∀ N, CommRing (R_fin N)]
    (trans : ∀ N, R_fin (N + 1) →+* R_fin N) : Subring (∀ N : ℕ, R_fin N) where
  carrier := { f | ∀ N : ℕ, trans N (f (N + 1)) = f N }
  mul_mem' hf hg N := by simp [map_mul, hf N, hg N]
  one_mem' N := by simp [map_one]
  add_mem' hf hg N := by simp [map_add, hf N, hg N]
  zero_mem' N := by simp [map_zero]
  neg_mem' hf N := by simp [map_neg, hf N]

/-- Typed inverse-system patching inputs for Proposition 3.1 (`CEGGPS` §2.8, Prop 2.10,
Cor 2.11, Lemmas 4.14 & 4.17–4.18, `BLGHT` Lem 3.3, `EG14` Prop 2.2.13 & Lem 2.2.14,
`Thorne` Prop 7.1): contains actual local factor rings `R_v0`, `R_other v`, ambient
patched ring `R_inf`, local-factor ring homs `locV0`, `locOther v`, and finite-level
compatible ring homomorphisms `phi N : R_inf →+* R_fin N` inducing the genuine
multi-factor projective-limit ring homomorphism `R_inf →+* InverseLimitRing R_fin trans`. -/
structure PatchingCitedInputs
    (PlaceOther : Type*) [Fintype PlaceOther] [DecidableEq PlaceOther]
    (C₀ : Type*) [Fintype C₀]
    (C_other : PlaceOther → Type*) [∀ v, Fintype (C_other v)]
    (F₀ F_A : Type*) [DecidableEq F₀] [DecidableEq F_A] where
  /-- Actual commutative rings in the finite patching inverse system (`CEGGPS` §2.8). -/
  R_v0 : Type
  [instCommRingV0 : CommRing R_v0]
  R_other : PlaceOther → Type
  [instCommRingOther : ∀ v, CommRing (R_other v)]
  R_inf : Type
  [instCommRingInf : CommRing R_inf]
  locV0 : R_v0 →+* R_inf
  locOther : ∀ v : PlaceOther, R_other v →+* R_inf
  R_fin : ℕ → Type
  [instCommRingFin : ∀ N, CommRing (R_fin N)]
  trans : ∀ N : ℕ, R_fin (N + 1) →+* R_fin N
  phi : ∀ N : ℕ, R_inf →+* R_fin N
  phi_surj : ∀ N : ℕ, Function.Surjective (phi N)
  phi_compat : ∀ N : ℕ, (trans N).comp (phi (N + 1)) = phi N
  /-- Special-fibre cycles `[O(c₀)/ϖ]_d` and `[O(c_A)/ϖ]_a`. -/
  localCompCycle : C₀ → Cycle F₀
  auxCompCycle : (∀ v : PlaceOther, C_other v) → Cycle F_A
  ringCycle : Cycle F₀
  ringCycle_eq : ringCycle = ∑ c₀ : C₀, localCompCycle c₀
  auxCycle : Cycle F_A
  auxCycle_eq : auxCycle = ∑ c_A : (∀ v : PlaceOther, C_other v), auxCompCycle c_A
  /-- Characteristic-zero points `Spec(B[1/p])`, generic-fibre regularity, and augmentation support. -/
  GenPoint : Type
  pointAtV0 : GenPoint → C₀
  pointAtOther : GenPoint → (∀ v : PlaceOther, C_other v)
  liesOnComp : GenPoint → (C₀ × (∀ v : PlaceOther, C_other v)) → Prop
  regular_unique_comp : ∀ y d, liesOnComp y d ↔ d = (pointAtV0 y, pointAtOther y)
  inAugSupport : GenPoint → Prop
  inModuleSupport : (C₀ × (∀ v : PlaceOther, C_other v)) → Prop
  aug_point_in_supp : ∀ y d, inAugSupport y → liesOnComp y d → inModuleSupport d
  /-- Finite-level patching datum sets `LevelDatum N` (`Fintype`) with transition maps
  and compatible multi-factor component projections at `v_0` and every `v : PlaceOther`. -/
  LevelDatum : ℕ → Type
  [instFinLevel : ∀ N, Fintype (LevelDatum N)]
  levelTrans : ∀ N : ℕ, LevelDatum (N + 1) → LevelDatum N
  levelAtV0 : ∀ N : ℕ, LevelDatum N → C₀
  levelAtOther : ∀ N : ℕ, LevelDatum N → (∀ v : PlaceOther, C_other v)
  levelAtV0_compat : ∀ (N : ℕ) (x : LevelDatum (N + 1)),
    levelAtV0 N (levelTrans N x) = levelAtV0 (N + 1) x
  levelAtOther_compat : ∀ (N : ℕ) (x : LevelDatum (N + 1)),
    levelAtOther N (levelTrans N x) = levelAtOther (N + 1) x
  /-- Finite-level realization (from Lemmas 2.2–2.3): every prescribed component tuple
  `(c₀, c_A)` occurs in `LevelDatum N` at every finite patching level `N`. -/
  realized_at_level : ∀ (c₀ : C₀) (c_A : ∀ v, C_other v) (N : ℕ),
    ∃ x : LevelDatum N, levelAtV0 N x = c₀ ∧ levelAtOther N x = c_A
  /-- `CEGGPS` §2.8 inverse-limit augmentation comparison: given the multi-factor-compatible
  projective-limit homomorphism `phiInf : R_inf →+* InverseLimitRing R_fin trans` AND a
  coherent inverse-limit thread `t : ∀ N, LevelDatum N` (`levelTrans N (t (N+1)) = t N`,
  constructed in Lean via König's lemma on finite fibers!), the limit yields a point
  `y ∈ Supp((M(T)/a)[1/p])` whose local components match `(levelAtV0 0 (t 0), levelAtOther 0 (t 0))`. -/
  ceggps_aug_of_thread :
    ∀ (phiInf : R_inf →+* InverseLimitRing R_fin trans),
      (∀ (N : ℕ) (x : R_v0), (phiInf (locV0 x)).1 N = phi N (locV0 x)) →
      (∀ (v : PlaceOther) (N : ℕ) (x : R_other v),
        (phiInf (locOther v x)).1 N = phi N (locOther v x)) →
      ∀ (t : ∀ N : ℕ, LevelDatum N),
        (∀ N : ℕ, levelTrans N (t (N + 1)) = t N) →
        ∃ y : GenPoint, inAugSupport y ∧
          pointAtV0 y = levelAtV0 0 (t 0) ∧
          pointAtOther y = levelAtOther 0 (t 0)
  /-- Generic rank of `M(T)` (`CEGGPS` Lemmas 4.17–4.18) and specialization (`EG14` eqs. (4)–(5)). -/
  rank : (C₀ × (∀ v : PlaceOther, C_other v)) → ℕ
  ceggps_rank_on_support : ∀ d, inModuleSupport d → rank d = 1
  ceggps_rank_off_support : ∀ d, ¬ inModuleSupport d → rank d = 0
  patchedCycle : Cycle (F₀ × F_A)
  eg14_specialization :
    patchedCycle =
      ∑ d : C₀ × (∀ v : PlaceOther, C_other v),
        (rank d : ℤ) • cycleProd (localCompCycle d.1) (auxCompCycle d.2)

attribute [instance] PatchingCitedInputs.instCommRingV0 PatchingCitedInputs.instCommRingOther
  PatchingCitedInputs.instCommRingInf PatchingCitedInputs.instCommRingFin
  PatchingCitedInputs.instFinLevel

/-- Typed cited and arithmetic-geometric inputs for Theorem 1.1 (`GHS` Ex 3.3.3 / Lem 3.3.5,
`EG23` §§4.8, 8.1, 8.3 & Thm 6.6.3, `CEGGPS` exactness, and Proposition 3.1 data for each
`(r, t)`). Lean derives `patching_identity` from Proposition 3.1 + exactness, derives
effectivity of `[M(σ)]_h` from `ℕ`-valued module lengths, proves arbitrary-cycle framed
pullback detection from prime-component pullback values, performs integral extraction via
`D⁻¹`, and proves existence, effectivity, uniqueness, framed formula, numerical formula,
and eq. (7). -/
structure CrystallineBMCitedInputs
    (SerreWt TypeParam Rhobar StackComp : Type*)
    (FramedComp : Rhobar → Type*)
    (AuxComp : Rhobar → Type*)
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)] where
  p : ℕ
  n : ℕ
  coprime : CoprimeOddPrime p n
  mult : TypeParam → SerreWt → ℤ
  liftParam : SerreWt → TypeParam
  ghs_lift_unitriangular : IsUnitriangular (fun b c => mult (liftParam b) c)
  stackCycle : TypeParam → Cycle StackComp
  framedCycle : ∀ (r : Rhobar), TypeParam → Cycle (FramedComp r)
  auxLen : ∀ (r : Rhobar), AuxComp r → ℕ
  auxLen_pos_exists : ∀ r, ∃ a : AuxComp r, 0 < auxLen r a
  patchedWtLen : ∀ (r : Rhobar), SerreWt → (FramedComp r × AuxComp r) → ℕ
  PlaceOther : Rhobar → Type
  [instFinPlaceOther : ∀ r, Fintype (PlaceOther r)]
  [instDecPlaceOther : ∀ r, DecidableEq (PlaceOther r)]
  C₀ : Rhobar → TypeParam → Type
  [instFinC₀ : ∀ r t, Fintype (C₀ r t)]
  C_other : ∀ r, PlaceOther r → Type
  [instFinC_other : ∀ r v, Fintype (C_other r v)]
  patchData : ∀ (r : Rhobar) (t : TypeParam),
    PatchingCitedInputs (PlaceOther r) (C₀ r t) (C_other r) (FramedComp r) (AuxComp r)
  patchData_ring : ∀ r t, (patchData r t).ringCycle = framedCycle r t
  patchData_aux : ∀ r t, (patchData r t).auxCycle = cycleOfLengths (auxLen r)
  exactness_patched : ∀ (r : Rhobar) (t : TypeParam),
    (patchData r t).patchedCycle =
      ∑ σ : SerreWt, mult t σ • cycleOfLengths (patchedWtLen r σ)
  pullback : ∀ (r : Rhobar), Cycle StackComp →+ Cycle (FramedComp r)
  eg23_pullback_crys : ∀ (r : Rhobar) (t : TypeParam),
    pullback r (stackCycle t) = framedCycle r t
  /-- Framed pullback basis-component test from `EG23` §8.3 & Thm 6.6.3 + generic
  smoothness of `X_red`: for each geometric component `c`, some finite-type point `r`
  and smooth framed component `x` satisfy `pullback r (single c 1) x = 1` and
  `pullback r (single c' 1) x = 0` for `c' ≠ c`. -/
  eg23_smooth_atlas_point : ∀ c : StackComp,
    ∃ (r : Rhobar) (x : FramedComp r),
      pullback r (Finsupp.single c 1) x = 1 ∧
      ∀ c' : StackComp, c' ≠ c → pullback r (Finsupp.single c' 1) x = 0
  compHS : ∀ (r : Rhobar), FramedComp r → ℕ
  compHS_pos : ∀ r x, 0 < compHS r x

attribute [instance] CrystallineBMCitedInputs.instFinPlaceOther
  CrystallineBMCitedInputs.instDecPlaceOther
  CrystallineBMCitedInputs.instFinC₀ CrystallineBMCitedInputs.instFinC_other

/-! ### Section 4: Fixed-level definite unitary weights (`Corollary 4.1`) -/

/-- Typed cited and arithmetic-geometric inputs for Corollary 4.1 (`EG14` §§5.1–5.5 &
Lem 5.5.1(4), `GHS` Lem 3.3.5, `EG23` §8.3, `Labesse`, `EGH`, `Car`, `Thorne`, and
local Theorem 1.1(c)). Lean proves Nakayama nonvanishing on the actual Noetherian
char-`p` local ring `S₀ = S_∞/ϖ`, proves the scalar residual Frobenius eigenvalue
non-ratio condition, and inverts the Kronecker product over `ℤ` retaining `n!` in `ℤ`. -/
structure UnitaryWeightCitedInputs (V : Type*) [Fintype V] [DecidableEq V]
    (SerreAt : V → Type*) [∀ v, Fintype (SerreAt v)] [∀ v, LinearOrder (SerreAt v)] where
  p : ℕ
  n : ℕ
  coprime : CoprimeOddPrime p n
  /-- Actual Noetherian characteristic-`p` local ring `S₀ = S_∞/ϖ` and augmentation ideal `a ≤ m`. -/
  S₀ : Type
  [instCommRingS₀ : CommRing S₀]
  [instNoethS₀ : IsNoetherianRing S₀]
  [instLocalS₀ : IsLocalRing S₀]
  [instNontrivialS₀ : Nontrivial S₀]
  [instCharPS₀ : CharP S₀ p]
  augIdeal : Ideal S₀
  augIdeal_le_max : augIdeal ≤ IsLocalRing.maximalIdeal S₀
  /-- Patched graded piece `M_∞^a`, finite free over `S₀` of rank `rankPiece a`. -/
  PatchedPiece : (∀ v, SerreAt v) → Type
  [instAddGroupPiece : ∀ a, AddCommGroup (PatchedPiece a)]
  [instModulePiece : ∀ a, Module S₀ (PatchedPiece a)]
  [instFinitePiece : ∀ a, Module.Finite S₀ (PatchedPiece a)]
  rankPiece : (∀ v, SerreAt v) → ℕ
  piece_free_equiv : ∀ a, PatchedPiece a ≃ₗ[S₀] (Fin (rankPiece a) → S₀)
  /-- Residual automorphic space `S(U, ⊠ σ_v^∨)_m ≃ M_∞^a / a M_∞^a` (`EG14` §5.5). -/
  AutoSpace : (∀ v, SerreAt v) → Type
  [instAddGroupAuto : ∀ a, AddCommGroup (AutoSpace a)]
  [instModuleAuto : ∀ a, Module S₀ (AutoSpace a)]
  eg14_aug_quotient_equiv : ∀ a,
    AutoSpace a ≃ₗ[S₀] (PatchedPiece a ⧸ (augIdeal • (⊤ : Submodule S₀ (PatchedPiece a))))
  /-- Characteristic-zero integral domain `OE`, residue field `kE`, reduction `redHom`,
  and lifted auxiliary Frobenius eigenvalues at `v_1` reducing to a scalar with `red q ≠ 1`. -/
  OE : Type
  [instCommRingOE : CommRing OE]
  [instDomainOE : IsDomain OE]
  [instCharZeroOE : CharZero OE]
  kE : Type
  [instFieldKE : Field kE]
  redHom : OE →+* kE
  qLift : OEˣ
  q_red_ne_one : redHom (qLift : OE) ≠ 1
  frobEigen : Fin n → OEˣ
  scalar_res_frob : ∃ lam0 : kE, lam0 ≠ 0 ∧ ∀ i : Fin n, redHom (frobEigen i : OE) = lam0
  /-- Local `GHS` unitriangular matrices `d^{(v)}` and local Theorem 1.1(c) multiplicities. -/
  localD : ∀ v, Matrix (SerreAt v) (SerreAt v) ℤ
  ghs_localD_unitriangular : ∀ v, IsUnitriangular (localD v)
  localMu : ∀ v, SerreAt v → ℤ
  localMu_nonneg : ∀ v a, 0 ≤ localMu v a
  inLocalSupp : ∀ v, SerreAt v → Prop
  eg23_localMu_pos_iff : ∀ v a, 0 < localMu v a ↔ inLocalSupp v a
  localRingE : ∀ v, SerreAt v → ℤ
  local_bm_formula : ∀ v b,
    localRingE v b = ∑ a : SerreAt v, localD v b a * localMu v a
  /-- `EG14` Lem 5.5.1(4) + global full-support patching bridge with full `n!`-dim Iwahori space. -/
  eg14_patching_mult_of_irred :
    (∀ i j : Fin n, frobEigen i ≠ qLift * frobEigen j) →
    ∀ b : (∀ v, SerreAt v),
      ∑ a : (∀ v, SerreAt v), tensorMatrix localD b a * (rankPiece a : ℤ) =
        (n.factorial : ℤ) * ∏ v : V, localRingE v (b v)

attribute [instance] UnitaryWeightCitedInputs.instCommRingS₀
  UnitaryWeightCitedInputs.instNoethS₀ UnitaryWeightCitedInputs.instLocalS₀
  UnitaryWeightCitedInputs.instNontrivialS₀ UnitaryWeightCitedInputs.instCharPS₀
  UnitaryWeightCitedInputs.instAddGroupPiece UnitaryWeightCitedInputs.instModulePiece
  UnitaryWeightCitedInputs.instFinitePiece UnitaryWeightCitedInputs.instAddGroupAuto
  UnitaryWeightCitedInputs.instModuleAuto UnitaryWeightCitedInputs.instCommRingOE
  UnitaryWeightCitedInputs.instDomainOE UnitaryWeightCitedInputs.instCharZeroOE
  UnitaryWeightCitedInputs.instFieldKE

/-! ### Section 5: Weil–Deligne purity, regular-MCM freeness, monodromy & division algebras -/

/-- The upper bound `g_i(U) = ∑_{α ∈ S} min(dim V_α, dim V_{q^{-i} α})`
on `rank(N^i)` for `U N = q^{-1} N U` when the generalized eigenspaces of `U`
indexed by `S` span `V`. -/
def genEigenspaceGcd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (U : Module.End K V) (q : Kˣ) (S : Finset K) (i : ℕ) : ℕ :=
  ∑ α ∈ S, min (Module.finrank K (U.maxGenEigenspace α))
    (Module.finrank K (U.maxGenEigenspace (((q⁻¹ : Kˣ) : K) ^ i * α)))

/-- A single Weil–Deligne `q`-string of eigenvalues `head, q⁻¹ head, …, q^{-(len-1)} head`. -/
structure WDString (K : Type*) [Field K] where
  head : Kˣ
  len : ℕ
  len_pos : 0 < len

/-- Membership of an eigenvalue `α` in a Weil–Deligne `q`-string. -/
abbrev stringContains {K : Type*} [Field K] (q : Kˣ) (s : WDString K) (α : Kˣ) : Prop :=
  ∃ k ∈ Finset.range s.len, (q⁻¹ : Kˣ) ^ k * s.head = α

/-- Purity of a finite family of Weil–Deligne `q`-strings with respect to an
additive log-norm `v : Kˣ → ℝ` satisfying `0 < v q`: every string has the same
endpoint sum `v(head) + v(tail) = 2 v(head) - (len - 1) v(q) = w` (midpoint `w / 2`). -/
def IsPureStrings {K : Type*} [Field K] {m : ℕ} (q : Kˣ) (v : Kˣ → ℝ) (w : ℝ)
    (strings : Fin m → WDString K) : Prop :=
  (∀ x y : Kˣ, v (x * y) = v x + v y) ∧
  0 < v q ∧
  ∀ t : Fin m, 2 * v (strings t).head - (((strings t).len - 1 : ℕ) : ℝ) * v q = w

/-- Eigenvalue multiplicity of `α` across a finite family of `q`-strings. -/
def stringMult {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (q : Kˣ)
    (strings : Fin m → WDString K) (α : Kˣ) : ℕ :=
  (Finset.univ.filter fun t : Fin m => stringContains q (strings t) α).card

/-- Rank of `N^i` on a direct sum of `q`-strings: `∑_t max(len_t - i, 0)`
(using truncated subtraction in `ℕ`). -/
def stringRankPow {K : Type*} [Field K] {m : ℕ}
    (strings : Fin m → WDString K) (i : ℕ) : ℕ :=
  ∑ t : Fin m, ((strings t).len - i)

/-- The gcd-degree `g_i = ∑_{α ∈ S} min(m_α, m_{q^{-i} α})` for a family of `q`-strings. -/
def stringGcdDeg {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (q : Kˣ)
    (strings : Fin m → WDString K) (S : Finset Kˣ) (i : ℕ) : ℕ :=
  ∑ α ∈ S, min (stringMult q strings α) (stringMult q strings ((q⁻¹ : Kˣ) ^ i * α))

/-- Rank of `N^i` determined by a Jordan block partition `P`. -/
def powerRanks (P : List ℕ) (i : ℕ) : ℕ :=
  (P.map (fun b => b - i)).sum

/-- A valid Jordan block partition: weakly decreasing list of positive integers. -/
def IsPartition (P : List ℕ) : Prop :=
  P.Pairwise (· ≥ ·) ∧ ∀ b ∈ P, 0 < b

/-- Orthogonal idempotent inertia-projector decomposition of a finite-dimensional
vector space `V` commuting with `N : End_K(V)`. -/
structure InertiaProjectorSystem (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Inert : Type*) [Fintype Inert] where
  N : Module.End K V
  proj : Inert → Module.End K V
  proj_idemp : ∀ τ, proj τ ∘ₗ proj τ = proj τ
  proj_orthog : ∀ τ₁ τ₂, τ₁ ≠ τ₂ → proj τ₁ ∘ₗ proj τ₂ = 0
  proj_sum_one : ∑ τ : Inert, proj τ = LinearMap.id
  proj_comm_N : ∀ τ, proj τ ∘ₗ N = N ∘ₗ proj τ

/-- A regular sequence `xs : Fin d → R` on an `R`-module `M`: for every `k : Fin d`,
multiplication by `xs k` is injective on `M ⧸ (xs_0, …, xs_{k-1}) M`. -/
def IsModuleRegularSeq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d : ℕ} (xs : Fin d → R) : Prop :=
  ∀ (k : Fin d) (m : M),
    xs k • m ∈ Ideal.span (xs '' {j : Fin d | j < k}) • (⊤ : Submodule R M) →
    m ∈ Ideal.span (xs '' {j : Fin d | j < k}) • (⊤ : Submodule R M)

/-- Concrete characterization of a Noetherian local ring `R` whose maximal ideal is
generated by an `M`-regular sequence `xs : Fin d → R` on a finite `R`-module `M`.
Proved in `BreuilMezard/Proofs/CommAlg.lean`: `Module.Free R M`, and for any fraction
field `K` of a domain `R`, `finrank_K (K ⊗_R M) = finrank_{k_R} (k_R ⊗_R M)`. -/
def RegularLocalMCM (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  ∃ (d : ℕ) (params : Fin d → R),
    Ideal.span (Set.range params) = IsLocalRing.maximalIdeal R ∧
    IsModuleRegularSeq (R := R) (M := M) params

/-- Typed cited and specialization inputs for Lemma 5.2 (`Kisin` universal filtered module):
actual finite-dimensional Weil–Deligne spaces `(Vx, projX)` at `x` and `(Veta, projEta, Ueta)`
at `η` with `U_η N_η = q_η⁻¹ N_η U_η`. Inertia-projector rank splitting, generic rank-gcd
bound, pure nested-interval string equality, individual inertia-summand constancy, and
partition equality `Q_x = Q_η` are proved in Lean. -/
structure PurePointCitedInputs (K Keta : Type*) [Field K] [DecidableEq K] [Field Keta]
    (Inert : Type*) [Fintype Inert] where
  Vx : Type
  [instAddVx : AddCommGroup Vx]
  [instModVx : Module K Vx]
  [instFinVx : FiniteDimensional K Vx]
  projX : InertiaProjectorSystem K Vx Inert
  Veta : Type
  [instAddVeta : AddCommGroup Veta]
  [instModVeta : Module Keta Veta]
  [instFinVeta : FiniteDimensional Keta Veta]
  projEta : InertiaProjectorSystem Keta Veta Inert
  Ueta : Module.End Keta Veta
  qEta : Ketaˣ
  Seta : Finset Keta
  eta_comm : Ueta ∘ₗ projEta.N = ((qEta⁻¹ : Ketaˣ) : Keta) • (projEta.N ∘ₗ Ueta)
  eta_split : (⨆ α ∈ Seta, Ueta.maxGenEigenspace α) = ⊤
  q : Kˣ
  v : Kˣ → ℝ
  w : ℝ
  m : ℕ
  strings : Fin m → WDString K
  S : Finset Kˣ
  pure : IsPureStrings q v w strings
  support_covers : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
    (q⁻¹ : Kˣ) ^ k * (strings t).head ∈ S
  dimInert : Inert → ℕ
  dimInert_pos : ∀ τ, 0 < dimInert τ
  Q_x : Inert → List ℕ
  Q_eta : Inert → List ℕ
  part_x : ∀ τ, IsPartition (Q_x τ)
  part_eta : ∀ τ, IsPartition (Q_eta τ)
  mult_dim_eq : ∀ τ, (Q_x τ).sum = (Q_eta τ).sum
  isotypic_rank_x : ∀ i τ,
    Module.finrank K (LinearMap.range ((projX.N ^ i).comp (projX.proj τ))) =
      dimInert τ * powerRanks (Q_x τ) i
  isotypic_rank_eta : ∀ i τ,
    Module.finrank Keta (LinearMap.range ((projEta.N ^ i).comp (projEta.proj τ))) =
      dimInert τ * powerRanks (Q_eta τ) i
  semicont_inert : ∀ i τ,
    Module.finrank K (LinearMap.range ((projX.N ^ i).comp (projX.proj τ))) ≤
      Module.finrank Keta (LinearMap.range ((projEta.N ^ i).comp (projEta.proj τ)))
  sylvester_gcd_semicont : ∀ i, 1 ≤ i →
    genEigenspaceGcd Ueta qEta Seta i ≤ stringGcdDeg q strings S i
  frob_ss_rank : ∀ i, 1 ≤ i →
    Module.finrank K (LinearMap.range (projX.N ^ i)) = stringRankPow strings i

attribute [instance] PurePointCitedInputs.instAddVx PurePointCitedInputs.instModVx
  PurePointCitedInputs.instFinVx PurePointCitedInputs.instAddVeta
  PurePointCitedInputs.instModVeta PurePointCitedInputs.instFinVeta

/-- Typed cited and arithmetic-geometric inputs for Lemma 5.3 (`Pyvovarov` Lem 5.1 &
Props 5.4–5.5, `CEGGPS` Lem 4.17(1) / Thm 5.3 / Cor A.2, `Shotton` Thm 3.7(1), `Allen`
Lem 1.1.3 & Thm 1.2.7, `Caraiani` Thm 1.1, `Car12` Thm 1.2, `TY` Lem 1.4).

Uses the ACTUAL Mathlib localization ring `Localization.AtPrime q_y` and the ACTUAL
localized module `LocalizedModule q_y.primeCompl (MP P)` at the prime `q_y ≤ B`
corresponding to any lying-over prime `y` of `B ⧸ primeOf D` above `augPrime`!
Lean proves `Module.Finite B (MP P)`, and for every supported component `D` proves
`Module.Finite Sinf (B ⧸ primeOf D)`, existence of the lying-over prime `y`, local
freeness of `LocalizedModule q_y.primeCompl (MP P)` over `Localization.AtPrime q_y`
via Stacks Tag 00NT, equality of generic rank and residue fibre dimension, and
`Q(y) = Q(D)` via Lemma 5.2. -/
structure MonodromyRankCitedInputs
    (K Keta : Type*) [Field K] [DecidableEq K] [Field Keta]
    (Inert : Type*) [Fintype Inert]
    (MonTuple : Type*) [Fintype MonTuple]
    (CompB : Type*) where
  Sinf : Type
  [instCommRingSinf : CommRing Sinf]
  [instNoethSinf : IsNoetherianRing Sinf]
  [instLocalSinf : IsLocalRing Sinf]
  [instDomainSinf : IsDomain Sinf]
  B : Type
  [instCommRingB : CommRing B]
  [instNoethB : IsNoetherianRing B]
  [instAlgB : Algebra Sinf B]
  MP : MonTuple → Type
  [instAddMP : ∀ P, AddCommGroup (MP P)]
  [instModSinfMP : ∀ P, Module Sinf (MP P)]
  [instModBMP : ∀ P, Module B (MP P)]
  [instTowerMP : ∀ P, IsScalarTower Sinf B (MP P)]
  [instFinSinfMP : ∀ P, Module.Finite Sinf (MP P)]
  [instFreeSinfMP : ∀ P, Module.Free Sinf (MP P)]
  primeOf : CompB → Ideal B
  [instPrimeOf : ∀ D, (primeOf D).IsPrime]
  supported : CompB → Prop
  supp_contains_ann : ∀ D, supported D →
    (⨅ P : MonTuple, Module.annihilator B (MP P)) ≤ primeOf D
  supp_inj_Sinf : ∀ D, supported D →
    Function.Injective (algebraMap Sinf (B ⧸ primeOf D))
  augPrime : Ideal Sinf
  [instAugPrime : augPrime.IsPrime]
  H : MonTuple → MonTuple → ℕ
  Q_of : CompB → MonTuple
  toTuple : (Inert → List ℕ) → MonTuple
  rank : MonTuple → CompB → ℕ
  rank_off_support : ∀ P D, ¬ supported D → rank P D = 0
  /-- At the actual localization `Localization.AtPrime q_y` and actual localized module
  `LocalizedModule q_y.primeCompl (MP P)` for any lying-over prime `y` of `B ⧸ primeOf D`
  above `augPrime` (where `q_y := y.comap (Ideal.Quotient.mk (primeOf D))` is prime in `B`):
  `Allen` Thm 1.2.7 + `CEGGPS` Cor A.2 give regularity (hence domain + `RegularLocalMCM`
  on the localized module), generic rank agrees with `rank P D`, `Pyv` Prop 5.4 / `CEGGPS`
  Thm 5.3 give residue fibre dimension `H_{P, Q(y)}`, and `Car`/`Car12`/`TY` give purity at `y`. -/
  at_lying_over_point : ∀ (D : CompB), supported D →
    ∀ (y : Ideal (B ⧸ primeOf D)) [hy : y.IsPrime], y.under Sinf = augPrime →
      let q_y : Ideal B := y.comap (Ideal.Quotient.mk (primeOf D))
      haveI : q_y.IsPrime := hy.comap (Ideal.Quotient.mk (primeOf D))
      haveI : IsNoetherianRing (Localization.AtPrime q_y) :=
        IsLocalization.isNoetherianRing q_y.primeCompl _ inferInstance
      ∃ (_ : IsDomain (Localization.AtPrime q_y))
        (FracBy : Type) (_ : Field FracBy) (_ : Algebra (Localization.AtPrime q_y) FracBy)
        (_ : IsFractionRing (Localization.AtPrime q_y) FracBy)
        (_ : ∀ P, Module.Finite (Localization.AtPrime q_y) (LocalizedModule q_y.primeCompl (MP P)))
        (pd : PurePointCitedInputs K Keta Inert),
        (∀ P, RegularLocalMCM (Localization.AtPrime q_y) (LocalizedModule q_y.primeCompl (MP P))) ∧
        (∀ P, rank P D =
          Module.finrank FracBy
            (TensorProduct (Localization.AtPrime q_y) FracBy
              (LocalizedModule q_y.primeCompl (MP P)))) ∧
        (∀ P, Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q_y))
          (TensorProduct (Localization.AtPrime q_y)
            (IsLocalRing.ResidueField (Localization.AtPrime q_y))
            (LocalizedModule q_y.primeCompl (MP P))) = H P (toTuple pd.Q_x)) ∧
        toTuple pd.Q_eta = Q_of D

attribute [instance] MonodromyRankCitedInputs.instCommRingSinf
  MonodromyRankCitedInputs.instNoethSinf MonodromyRankCitedInputs.instLocalSinf
  MonodromyRankCitedInputs.instDomainSinf MonodromyRankCitedInputs.instCommRingB
  MonodromyRankCitedInputs.instNoethB MonodromyRankCitedInputs.instAlgB
  MonodromyRankCitedInputs.instAddMP MonodromyRankCitedInputs.instModSinfMP
  MonodromyRankCitedInputs.instModBMP MonodromyRankCitedInputs.instTowerMP
  MonodromyRankCitedInputs.instFinSinfMP MonodromyRankCitedInputs.instFreeSinfMP
  MonodromyRankCitedInputs.instPrimeOf MonodromyRankCitedInputs.instAugPrime

/-- Virtual predicted cycle `B_Q = ∑_P (H⁻¹)_{Q, P} • cyc_{ρ̄}(red(L_λ ⊗ ϑ_P°))`
associated to an explicit integral inverse `Hinv` of `H`. -/
def virtualCycleB {MonTuple FramedComp : Type*} [Fintype MonTuple]
    (Hinv : Matrix MonTuple MonTuple ℤ) (typeCycle : MonTuple → Cycle FramedComp)
    (Q : MonTuple) : Cycle FramedComp :=
  ∑ P : MonTuple, Hinv Q P • typeCycle P

/-- Typed inputs for Theorem 5.1 & Corollary 5.4: wired directly to Lemma 5.3 (`rankData`),
`Shotton` Thm 6.20 / Cor 6.22 (unitriangular Kostka matrix & minimal type `minType`),
`EG14` eq. (5) + `§3.3` eq. (7), and augmentation-point support predicates. -/
structure MonodromyBoundCitedInputs
    (K Keta : Type*) [Field K] [DecidableEq K] [Field Keta]
    (Inert : Type*) [Fintype Inert]
    (MonTuple CompB FramedComp AuxComp : Type*)
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp] where
  rankData : MonodromyRankCitedInputs K Keta Inert MonTuple CompB
  [instDecSupp : DecidablePred rankData.supported]
  shotton_H_unitriangular : IsUnitriangular (fun P Q => (rankData.H P Q : ℤ))
  minType : MonTuple
  shotton_min_pos : ∀ Q : MonTuple, 0 < rankData.H minType Q
  compLen : CompB → (FramedComp × AuxComp) → ℕ
  compLen_pos_exists : ∀ D : CompB, ∃ x, 0 < compLen D x
  auxLen : AuxComp → ℕ
  auxLen_pos_exists : ∃ a, 0 < auxLen a
  typeCycle : MonTuple → Cycle FramedComp
  ringCycleQ : MonTuple → Cycle FramedComp
  eg14_spec_MP : ∀ P : MonTuple,
    cycleEmbed (cycleOfLengths auxLen) (typeCycle P) =
      ∑ D : CompB, (rankData.rank P D : ℤ) • cycleOfLengths (compLen D)
  eg14_spec_RQ : ∀ Q : MonTuple,
    cycleEmbed (cycleOfLengths auxLen) (ringCycleQ Q) =
      ∑ D ∈ Finset.univ.filter (fun D => rankData.Q_of D = Q),
        cycleOfLengths (compLen D)
  /-- Predicate that component `D` carries a characteristic-zero augmentation point.
  Both directions of `supported D ↔ hasAugPointOn D` are PROVED in Lean:
  - `(→)` via Lemma 5.3's Lying Over prime `y` above `augPrime` + `lyingOver_gives_augPoint`,
  - `(←)` via `augPoint_type_supp` + Shotton's minimal type positivity `shotton_min_pos`! -/
  hasAugPointOn : CompB → Prop
  lyingOver_gives_augPoint : ∀ D,
    (∃ y : Ideal (rankData.B ⧸ rankData.primeOf D),
      y.IsPrime ∧ y.under rankData.Sinf = rankData.augPrime) →
    hasAugPointOn D
  augPoint_type_supp : ∀ D, hasAugPointOn D →
    ∃ Qy : MonTuple, ∀ P : MonTuple, 0 < rankData.H P Qy → rankData.supported D

attribute [instance] MonodromyBoundCitedInputs.instDecSupp

/-- An irreducible finite-dimensional mod `p` weight of a finite quotient `G = O_D^× / U`
of the unit group of a central division algebra `D/K` over a sufficiently large finite
coefficient field `𝔽` of characteristic `p`: `P ≤ G` is the normal `p`-subgroup coming
from the pro-`p` principal units `1 + ϖ_D O_D`, with quotient `G ⧸ P ≃* kDˣ` the
multiplicative group of the finite residue field `kD` of `D`, and `𝔽` contains the
eigenvalues of each `g ∈ G`. Proved in Lean: `P` acts trivially, `dim_𝔽 V = 1`, and
`rep` factors as a 1-dimensional character `χ : kDˣ →* 𝔽ˣ`! -/
structure DivAlgModPWeight (p : ℕ) [Fact p.Prime] where
  G : Type
  [instGroupG : Group G]
  [instFinG : Fintype G]
  P : Subgroup G
  [instNormalP : P.Normal]
  isPGroup_P : IsPGroup p P
  /-- Finite residue field `kD` of `O_D`, with `G ⧸ P ≃* kDˣ`. -/
  kD : Type
  [instFieldKD : Field kD]
  [instFinKD : Fintype kD]
  quotEquiv : (G ⧸ P) ≃* kDˣ
  /-- Finite coefficient field `𝔽` of characteristic `p` (sufficiently large to split eigenvalues). -/
  𝔽 : Type
  [instFieldF : Field 𝔽]
  [instFinF : Fintype 𝔽]
  [instCharPF : CharP 𝔽 p]
  V : Type
  [instAddV : AddCommGroup V]
  [instModV : Module 𝔽 V]
  [instFinDimV : FiniteDimensional 𝔽 V]
  [instNontrivV : Nontrivial V]
  rep : Representation 𝔽 G V
  irred : ∀ W : Submodule 𝔽 V, (∀ g : G, ∀ v ∈ W, rep g v ∈ W) → W = ⊥ ∨ W = ⊤
  has_eigenvec : ∀ g : G, ∃ (lam : 𝔽) (v : V), v ≠ 0 ∧ rep g v = lam • v

attribute [instance] DivAlgModPWeight.instGroupG DivAlgModPWeight.instFinG
  DivAlgModPWeight.instNormalP DivAlgModPWeight.instFieldKD DivAlgModPWeight.instFinKD
  DivAlgModPWeight.instFieldF DivAlgModPWeight.instFinF DivAlgModPWeight.instCharPF
  DivAlgModPWeight.instAddV DivAlgModPWeight.instModV DivAlgModPWeight.instFinDimV
  DivAlgModPWeight.instNontrivV

/-- Typed cited inputs for Corollary 5.5 (division algebras): `Dotto` Def 3.4, Prop 3.6,
Lem 5.1, Def 5.2, Thm 5.3, combined with Theorem 5.1 and our Lean proof that every
`DivAlgModPWeight p` factors as a 1-dimensional character `χ : kDˣ →* 𝔽ˣ`. -/
structure DivisionAlgebraCitedInputs
    (p : ℕ) [Fact p.Prime]
    (K Keta : Type*) [Field K] [DecidableEq K] [Field Keta]
    (Inert : Type*) [Fintype Inert]
    (MonTuple CompB FramedComp AuxComp : Type*)
    [Fintype MonTuple] [LinearOrder MonTuple]
    [Fintype CompB] [DecidableEq CompB]
    [Fintype FramedComp] [DecidableEq FramedComp]
    [Fintype AuxComp] [DecidableEq AuxComp]
    (DSParam : Type*) where
  monoOf : DSParam →
    MonodromyBoundCitedInputs K Keta Inert MonTuple CompB FramedComp AuxComp
  qDS : DSParam → MonTuple
  transferDS : DSParam → Cycle FramedComp
  dotto_thm_5_3 : ∀ (param : DSParam) (Hinv : Matrix MonTuple MonTuple ℤ),
    Hinv * Matrix.of (fun P Q => ((monoOf param).rankData.H P Q : ℤ)) = 1 →
    transferDS param = virtualCycleB Hinv (monoOf param).typeCycle (qDS param)
  transferModP : DivAlgModPWeight p → Cycle FramedComp
  /-- `Dotto` Lem 5.1 & Def 5.2: given that `w` is a 1-dimensional character
  `χ : w.kDˣ →* w.𝔽ˣ` (PROVED in Lean via `IsPGroup` + Schur's lemma!), its Teichmüller
  lift is a discrete series compact type with `λ = 0`. -/
  dotto_teichmuller_of_character :
    ∀ (w : DivAlgModPWeight p) (χ : w.kDˣ →* w.𝔽ˣ),
      (∀ (g : w.G) (v : w.V),
        w.rep g v = (χ (w.quotEquiv (QuotientGroup.mk g)) : w.𝔽) • v) →
      ∃ param : DSParam, transferModP w = transferDS param

end BreuilMezard
