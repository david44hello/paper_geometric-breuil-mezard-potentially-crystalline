-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Pure Mathlib linear algebra and representation theory for Lemma 2.3, Lemma 5.2, and Corollary 5.5

Unconditional Mathlib proofs of:
- `lemma_2_3_localized_dim_one_proof`: distinct simultaneous eigenfunctionals on an
  `n!`-dimensional space are linearly independent and force the localized simultaneous
  eigenspace for every fixed ordering `w₀ ∈ S_n` to have dimension exactly `1` (Lemma 2.3).
- `inertia_projector_rank_split_proof`: pairwise orthogonal idempotent projectors
  summing to `1` and commuting with `N` split `rank(N^i) = ∑_τ rank(N^i ∘ proj τ)` (Lemma 5.2).
- `divAlg_mod_p_weight_is_residue_character_proof`: any normal `p`-subgroup acts
  trivially on every irreducible finite-dimensional representation over a splitting finite
  field of characteristic `p`, forcing dimension `1` and factorization through a character
  of `k_Dˣ` (Corollary 5.5).
-/

@[expose] public section

namespace BreuilMezard

/-! ### Section 2 (Lemma 2.3): Distinct simultaneous eigenfunctionals & 1-dim localization -/

private lemma simEigenfunctionals_linearIndependent
    {F W ι : Type*} [Field F] [AddCommGroup W] [Module F W] {n : ℕ}
    (T : Fin n → Module.End F W)
    (lam : ι → Fin n → F)
    (hlam : Function.Injective lam)
    (φ : ι → Module.Dual F W)
    (hφ : ∀ i, IsSimEigenfunctional T (lam i) (φ i)) :
    LinearIndependent F φ := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    intro g hsum i hi
    by_cases h1 : s.card ≤ 1
    · have hsub : s = {i} := by
        ext x
        exact ⟨fun hx => Finset.mem_singleton.mpr (Finset.card_le_one.mp h1 x hx i hi),
          fun hx => (Finset.mem_singleton.mp hx) ▸ hi⟩
      subst hsub
      simp only [Finset.sum_singleton] at hsum
      by_contra hgi
      have h0 : φ i = 0 := by
        ext v
        have hv := LinearMap.congr_fun hsum v
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hv
        exact (mul_eq_zero.mp hv).resolve_left hgi
      exact (hφ i).1 h0
    · push Not at h1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
      obtain ⟨i₀, hi₀, hne⟩ : ∃ i₀ ∈ s, i₀ ≠ i :=
        if h : a = i then ⟨b, hb, fun hbi => hab (h.trans hbi.symm)⟩ else ⟨a, ha, h⟩
      have hlam_ne : lam i ≠ lam i₀ := fun h => hne (hlam h).symm
      have hexj : ∃ j : Fin n, lam i j ≠ lam i₀ j := by
        by_contra hall
        push Not at hall
        exact hlam_ne (funext hall)
      obtain ⟨j, hj⟩ := hexj
      let s' := s.erase i₀
      have hs'_card : s'.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hi₀
      let g' : ι → F := fun x => g x * (lam x j - lam i₀ j)
      have hsum' : ∑ x ∈ s', g' x • φ x = 0 := by
        ext v
        have hT : (∑ x ∈ s, g x • φ x) (T j v - lam i₀ j • v) = 0 := by
          rw [hsum]; simp
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          map_sub, map_smul, LinearMap.zero_apply] at hT ⊢
        have hrew :
            (∑ x ∈ s, g x * (φ x) ((T j) v)) - lam i₀ j * (∑ x ∈ s, g x * (φ x) v) =
              ∑ x ∈ s, g' x * (φ x) v := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [(hφ x).2 j v]
          dsimp [g']
          ring
        rw [hrew] at hT
        have h0 : g' i₀ * φ i₀ v = 0 := by simp [g']
        rw [← Finset.add_sum_erase s _ hi₀, h0, zero_add] at hT
        exact hT
      have hi_mem : i ∈ s' := Finset.mem_erase.mpr ⟨hne.symm, hi⟩
      have hgi' : g' i = 0 := ih s'.card hs'_card s' rfl g' hsum' i hi_mem
      have hsub_ne : lam i j - lam i₀ j ≠ 0 := sub_ne_zero.mpr hj
      exact (mul_eq_zero.mp hgi').resolve_right hsub_ne

theorem lemma_2_3_localized_dim_one_proof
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
  have hli : LinearIndependent F φ := simEigenfunctionals_linearIndependent T lam hlam φ hφ
  refine ⟨hli, ?_⟩
  have hcard_dual : Fintype.card (Equiv.Perm (Fin n)) = Module.finrank F (Module.Dual F W) := by
    rw [Fintype.card_perm, Fintype.card_fin, Subspace.dual_finrank_eq, hdim]
  let bDual : Module.Basis (Equiv.Perm (Fin n)) F (Module.Dual F W) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard_dual
  -- Evaluation map `ev : W →ₗ[F] (Perm (Fin n) → F)` sending `v ↦ (w ↦ φ w v)`
  let ev : W →ₗ[F] (Equiv.Perm (Fin n) → F) :=
    { toFun := fun v w => φ w v
      map_add' := fun v₁ v₂ => by ext w; exact map_add (φ w) v₁ v₂
      map_smul' := fun a v => by ext w; exact map_smul (φ w) a v }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hφv : ∀ w, φ w v = 0 := fun w => congr_fun (LinearMap.mem_ker.mp hv) w
    have hall : ∀ ψ : Module.Dual F W, ψ v = 0 := by
      intro ψ
      rw [← bDual.sum_repr ψ]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hb : bDual w = φ w := by simp [bDual]
      rw [hb, hφv w, mul_zero]
    by_contra hv0
    let bW := Module.Basis.ofVectorSpace F W
    have hrep_ne : bW.repr v ≠ 0 := fun h => hv0 (bW.repr.injective (by simpa using h))
    obtain ⟨k, hk⟩ : ∃ k, bW.repr v k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrep_ne (Finsupp.ext hall)
    exact hk (hall (bW.coord k))
  have hev_bij : Function.Bijective ev := by
    refine ⟨hev_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hev_inj⟩
    rw [hdim, Module.finrank_pi, Fintype.card_perm, Fintype.card_fin]
  let evEquiv : W ≃ₗ[F] (Equiv.Perm (Fin n) → F) := LinearEquiv.ofBijective ev hev_bij
  -- Characterize `v ∈ simEigenspace T (lam w₀)` as `∀ w ≠ w₀, ev v w = 0`
  have hmem_iff : ∀ v : W, v ∈ simEigenspace T (lam w₀) ↔ ∀ w ≠ w₀, ev v w = 0 := by
    intro v
    simp only [simEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro hT w hne
      have hlam_ne : lam w ≠ lam w₀ := fun h => hne (hlam h)
      have hexj : ∃ j : Fin n, lam w j ≠ lam w₀ j := by
        by_contra hall
        push Not at hall
        exact hlam_ne (funext hall)
      obtain ⟨j, hj⟩ := hexj
      have h1 : lam w j * φ w v = lam w₀ j * φ w v := by
        rw [← (hφ w).2 j v, hT j, map_smul, smul_eq_mul]
      have h2 : (lam w j - lam w₀ j) * φ w v = 0 := by
        rw [sub_mul, sub_eq_zero]; exact h1
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hj)
    · intro hvan j
      apply hev_inj
      ext w
      change φ w (T j v) = φ w (lam w₀ j • v)
      rw [(hφ w).2 j v, map_smul, smul_eq_mul]
      by_cases hw : w = w₀
      · subst hw; rfl
      · have h0 : φ w v = 0 := hvan w hw
        rw [h0, mul_zero, mul_zero]
  -- Construct an `F`-linear equivalence `simEigenspace T (lam w₀) ≃ₗ[F] F`
  let lineEquiv : simEigenspace T (lam w₀) ≃ₗ[F] F :=
    { toFun := fun v => ev v.1 w₀
      map_add' := fun v₁ v₂ => by simp [map_add]
      map_smul' := fun a v => by simp [map_smul]
      invFun := fun c => ⟨evEquiv.symm (Pi.single w₀ c), (hmem_iff _).mpr fun w hw => by
        have h1 : evEquiv (evEquiv.symm (Pi.single w₀ c)) = Pi.single w₀ c :=
          evEquiv.apply_symm_apply _
        exact (congr_fun h1 w).trans (Pi.single_eq_of_ne (M := fun _ => F) hw c)⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply hev_inj
        have h1 : evEquiv (evEquiv.symm (Pi.single w₀ (ev v.1 w₀))) =
            Pi.single w₀ (ev v.1 w₀) := evEquiv.apply_symm_apply _
        change ev (evEquiv.symm (Pi.single w₀ (ev v.1 w₀))) = ev v.1
        change ev (evEquiv.symm (Pi.single w₀ (ev v.1 w₀))) = Pi.single w₀ (ev v.1 w₀) at h1
        rw [h1]
        ext w
        by_cases hw : w = w₀
        · subst hw; simp
        · rw [Pi.single_eq_of_ne hw, ((hmem_iff v.1).mp v.2 w hw)]
      right_inv := fun c => by
        have h1 : evEquiv (evEquiv.symm (Pi.single w₀ c)) = Pi.single w₀ c :=
          evEquiv.apply_symm_apply _
        exact (congr_fun h1 w₀).trans (Pi.single_eq_same (M := fun _ => F) w₀ c) }
  rw [LinearEquiv.finrank_eq lineEquiv, Module.finrank_self]

/-! ### Section 5 (Lemma 5.2): Inertia-projector rank splitting -/

private lemma proj_comm_N_pow {K V Inert : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype Inert]
    (sys : InertiaProjectorSystem K V Inert) (τ : Inert) :
    ∀ i : ℕ, sys.proj τ ∘ₗ (sys.N ^ i) = (sys.N ^ i) ∘ₗ sys.proj τ := by
  intro i
  induction i with
  | zero =>
    change sys.proj τ ∘ₗ LinearMap.id = LinearMap.id ∘ₗ sys.proj τ
    simp
  | succ i ih =>
    rw [pow_succ']
    change sys.proj τ ∘ₗ (sys.N ∘ₗ (sys.N ^ i)) = (sys.N ∘ₗ (sys.N ^ i)) ∘ₗ sys.proj τ
    rw [← LinearMap.comp_assoc, sys.proj_comm_N τ, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma finrank_biSup_eq_sum_of_disjoint
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq ι] (S : Finset ι) (P : ι → Submodule K V)
    (hdisj : ∀ a ∈ S, Disjoint (P a) (⨆ b ∈ S.erase a, P b)) :
    Module.finrank K (↥(⨆ a ∈ S, P a : Submodule K V)) =
      ∑ a ∈ S, Module.finrank K (P a) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsup : (⨆ x ∈ insert a s, P x : Submodule K V) = P a ⊔ (⨆ x ∈ s, P x) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have ha_disj : Disjoint (P a) (⨆ x ∈ s, P x) := by
      have h := hdisj a (Finset.mem_insert_self a s)
      rwa [Finset.erase_insert ha] at h
    have hs_disj : ∀ b ∈ s, Disjoint (P b) (⨆ c ∈ s.erase b, P c) := by
      intro b hb
      have h := hdisj b (Finset.mem_insert_of_mem hb)
      refine Disjoint.mono_right ?_ h
      exact biSup_mono (fun c hc => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hc).1, Finset.mem_insert_of_mem (Finset.mem_erase.mp hc).2⟩)
    rw [hsup, Finset.sum_insert ha]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (P a) (⨆ x ∈ s, P x)
    have hinf : (P a ⊓ ⨆ x ∈ s, P x : Submodule K V) = ⊥ := disjoint_iff.mp ha_disj
    rw [hinf, finrank_bot, add_zero] at hadd
    rw [hadd, ih hs_disj]

theorem inertia_projector_rank_split_proof
    {K V Inert : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Inert] (sys : InertiaProjectorSystem K V Inert) (i : ℕ) :
    Module.finrank K (LinearMap.range (sys.N ^ i)) =
      ∑ τ : Inert, Module.finrank K (LinearMap.range ((sys.N ^ i).comp (sys.proj τ))) := by
  classical
  let P : Inert → Submodule K V := fun τ => LinearMap.range ((sys.N ^ i).comp (sys.proj τ))
  have hproj_on_same : ∀ (τ : Inert) (v : V), v ∈ P τ → sys.proj τ v = v := by
    intro τ v ⟨u, hu⟩
    rw [← hu]
    change (sys.proj τ ∘ₗ ((sys.N ^ i) ∘ₗ sys.proj τ)) u = ((sys.N ^ i) ∘ₗ sys.proj τ) u
    rw [← LinearMap.comp_assoc, proj_comm_N_pow sys τ i, LinearMap.comp_assoc, sys.proj_idemp τ]
  have hproj_on_other : ∀ (τ τ' : Inert) (v : V), τ ≠ τ' → v ∈ P τ' → sys.proj τ v = 0 := by
    intro τ τ' v hne ⟨u, hu⟩
    rw [← hu]
    change (sys.proj τ ∘ₗ ((sys.N ^ i) ∘ₗ sys.proj τ')) u = 0
    rw [← LinearMap.comp_assoc, proj_comm_N_pow sys τ i, LinearMap.comp_assoc,
      sys.proj_orthog τ τ' hne, LinearMap.comp_zero, LinearMap.zero_apply]
  have hdisj : ∀ τ ∈ (Finset.univ : Finset Inert),
      Disjoint (P τ) (⨆ τ' ∈ (Finset.univ : Finset Inert).erase τ, P τ') := by
    intro τ _
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have hsame : sys.proj τ v = v := hproj_on_same τ v hv1
    have hker : (⨆ τ' ∈ (Finset.univ : Finset Inert).erase τ, P τ') ≤ LinearMap.ker (sys.proj τ) := by
      refine iSup₂_le fun τ' hτ' => ?_
      intro u hu
      exact LinearMap.mem_ker.mpr (hproj_on_other τ τ' u (Finset.mem_erase.mp hτ').1.symm hu)
    have hzero : sys.proj τ v = 0 := LinearMap.mem_ker.mp (hker hv2)
    rw [← hsame, hzero]
  have hrange_eq : LinearMap.range (sys.N ^ i) = ⨆ τ ∈ (Finset.univ : Finset Inert), P τ := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have hu : u = ∑ τ : Inert, sys.proj τ u := by
        have h1 := LinearMap.congr_fun sys.proj_sum_one u
        simpa [LinearMap.sum_apply, LinearMap.id_apply] using h1.symm
      rw [hu, map_sum]
      refine Submodule.sum_mem _ fun τ _ => ?_
      exact Submodule.mem_iSup_of_mem τ (Submodule.mem_iSup_of_mem (Finset.mem_univ τ) ⟨u, rfl⟩)
    · refine iSup₂_le fun τ _ => ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨sys.proj τ u, rfl⟩
  rw [hrange_eq]
  exact finrank_biSup_eq_sum_of_disjoint Finset.univ P hdisj

/-! ### Section 5 (Corollary 5.5): Normal `p`-subgroup triviality and 1-dim `kDˣ`-character -/

theorem divAlg_mod_p_weight_is_residue_character_proof
    {p : ℕ} [Fact p.Prime] (w : DivAlgModPWeight p) :
    (∀ (g : w.P) (v : w.V), w.rep (g : w.G) v = v) ∧
    Module.finrank w.𝔽 w.V = 1 ∧
    ∃ χ : w.kDˣ →* w.𝔽ˣ, ∀ (g : w.G) (v : w.V),
      w.rep g v = (χ (w.quotEquiv (QuotientGroup.mk g)) : w.𝔽) • v := by
  have : Fintype w.V := Module.fintypeOfFintype (Module.Basis.ofVectorSpace w.𝔽 w.V)
  -- Step 1: `P` acts trivially on `V` via `IsPGroup` fixed points + irreducibility
  have hp_dvd_F : p ∣ Fintype.card w.𝔽 := by
    obtain ⟨n, _, hcard⟩ := FiniteField.card w.𝔽 p
    rw [hcard]
    exact dvd_pow_self p n.ne_zero
  have hp_dvd_V : p ∣ Nat.card w.V := by
    rw [Nat.card_eq_fintype_card]
    have hdim_pos : 0 < Module.finrank w.𝔽 w.V := Module.finrank_pos
    have hcardV : Fintype.card w.V = Fintype.card w.𝔽 ^ Module.finrank w.𝔽 w.V :=
      Module.card_eq_pow_finrank (K := w.𝔽) (V := w.V)
    rw [hcardV]
    exact dvd_trans hp_dvd_F (dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hdim_pos))
  let _instAct : MulAction w.P w.V :=
    { smul := fun g v => w.rep (g : w.G) v
      one_smul := fun v => by
        change w.rep (1 : w.G) v = v
        rw [map_one]; rfl
      mul_smul := fun g₁ g₂ v => by
        change w.rep ((g₁ : w.G) * (g₂ : w.G)) v = w.rep (g₁ : w.G) (w.rep (g₂ : w.G) v)
        rw [map_mul]; rfl }
  have h0_fixed : (0 : w.V) ∈ MulAction.fixedPoints w.P w.V := fun g => map_zero (w.rep (g : w.G))
  obtain ⟨v₀, hv₀_fixed, hv₀_ne⟩ :=
    w.isPGroup_P.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := w.V) hp_dvd_V h0_fixed
  let W : Submodule w.𝔽 w.V :=
    { carrier := { v : w.V | ∀ g : w.P, w.rep (g : w.G) v = v }
      zero_mem' := fun g => map_zero _
      add_mem' := fun hu hv g => by rw [map_add, hu g, hv g]
      smul_mem' := fun c u hu g => by rw [map_smul, hu g] }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hv₀_mem : v₀ ∈ W := fun g => hv₀_fixed g
    rw [hbot, Submodule.mem_bot] at hv₀_mem
    exact hv₀_ne hv₀_mem.symm
  have hW_inv : ∀ (h : w.G) (v : w.V), v ∈ W → w.rep h v ∈ W := by
    intro h v hv g
    have hconj : h⁻¹ * (g : w.G) * h ∈ w.P := by
      have := w.instNormalP.conj_mem (g : w.G) g.2 h⁻¹
      simpa [mul_assoc] using this
    let g' : w.P := ⟨h⁻¹ * (g : w.G) * h, hconj⟩
    have hmul : (g : w.G) * h = h * (g' : w.G) := by simp [g', mul_assoc]
    calc
      w.rep (g : w.G) (w.rep h v) = w.rep ((g : w.G) * h) v := by rw [map_mul]; rfl
      _ = w.rep (h * (g' : w.G)) v := by rw [hmul]
      _ = w.rep h (w.rep (g' : w.G) v) := by rw [map_mul]; rfl
      _ = w.rep h v := by rw [hv g']
  have hW_top : W = ⊤ := (w.irred W hW_inv).resolve_left hW_ne_bot
  have htriv : ∀ (g : w.P) (v : w.V), w.rep (g : w.G) v = v := by
    intro g v
    have hv_mem : v ∈ W := hW_top ▸ Submodule.mem_top
    exact hv_mem g
  -- Step 2: Since `G / P ≃* kDˣ` is commutative, all `w.rep g` commute
  have hcomm : ∀ (g₁ g₂ : w.G) (v : w.V), w.rep g₁ (w.rep g₂ v) = w.rep g₂ (w.rep g₁ v) := by
    intro g₁ g₂ v
    have hq_eq : (QuotientGroup.mk (g₁⁻¹ * g₂⁻¹ * g₁ * g₂) : w.G ⧸ w.P) = 1 := by
      apply w.quotEquiv.injective
      simp only [map_mul, map_inv, map_one, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [mul_comm (w.quotEquiv (QuotientGroup.mk g₁))⁻¹ (w.quotEquiv (QuotientGroup.mk g₂))⁻¹]
      simp [mul_assoc]
    have hcomm_mem : g₁⁻¹ * g₂⁻¹ * g₁ * g₂ ∈ w.P := (QuotientGroup.eq_one_iff _).mp hq_eq
    have hmul : g₁ * g₂ = g₂ * g₁ * (g₁⁻¹ * g₂⁻¹ * g₁ * g₂) := by
      simp [mul_assoc]
    calc
      w.rep g₁ (w.rep g₂ v) = w.rep (g₁ * g₂) v := by rw [map_mul]; rfl
      _ = w.rep (g₂ * g₁ * (g₁⁻¹ * g₂⁻¹ * g₁ * g₂)) v := by rw [hmul]
      _ = w.rep (g₂ * g₁) (w.rep (⟨_, hcomm_mem⟩ : w.P).1 v) := by rw [map_mul]; rfl
      _ = w.rep (g₂ * g₁) v := by rw [htriv ⟨_, hcomm_mem⟩ v]
      _ = w.rep g₂ (w.rep g₁ v) := by rw [map_mul]; rfl
  -- Step 3: Every `g ∈ G` acts by a scalar `c g ∈ 𝔽ˣ` (Schur's lemma using `has_eigenvec` + `irred`)
  have hscalar : ∀ g : w.G, ∃ lam : w.𝔽ˣ, ∀ v : w.V, w.rep g v = (lam : w.𝔽) • v := by
    intro g
    obtain ⟨lam, u, hu_ne, hu_eig⟩ := w.has_eigenvec g
    let E : Submodule w.𝔽 w.V := LinearMap.ker (w.rep g - lam • LinearMap.id)
    have hE_ne_bot : E ≠ ⊥ := by
      intro hbot
      have hu_mem : u ∈ E := by
        change w.rep g u - lam • u = 0
        exact sub_eq_zero.mpr hu_eig
      rw [hbot, Submodule.mem_bot] at hu_mem
      exact hu_ne hu_mem
    have hE_inv : ∀ (h : w.G) (v : w.V), v ∈ E → w.rep h v ∈ E := by
      intro h v hv
      have hv_eq : w.rep g v = lam • v := sub_eq_zero.mp hv
      change w.rep g (w.rep h v) - lam • w.rep h v = 0
      rw [hcomm g h v, hv_eq, map_smul, sub_self]
    have hE_top : E = ⊤ := (w.irred E hE_inv).resolve_left hE_ne_bot
    have hall : ∀ v : w.V, w.rep g v = lam • v := by
      intro v
      have hv : v ∈ E := hE_top ▸ Submodule.mem_top
      exact sub_eq_zero.mp hv
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have h1 : w.rep g u = 0 := by rw [hall u, h0, zero_smul]
      have h2 : u = 0 := by
        calc
          u = w.rep (g⁻¹ * g) u := by simp
          _ = w.rep g⁻¹ (w.rep g u) := by rw [map_mul]; rfl
          _ = w.rep g⁻¹ 0 := by rw [h1]
          _ = 0 := map_zero _
      exact hu_ne h2
    exact ⟨Units.mk0 lam hlam_ne, hall⟩
  choose c hc using hscalar
  -- Step 4: Since every `g` acts by a scalar, any nonzero line `𝔽 • v₀` is `G`-invariant, so `dim_𝔽 V = 1`
  have hdim1 : Module.finrank w.𝔽 w.V = 1 := by
    let L : Submodule w.𝔽 w.V := Submodule.span w.𝔽 {v₀}
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hv : v₀ ∈ L := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hv
      exact hv₀_ne hv.symm
    have hL_inv : ∀ (g : w.G) (v : w.V), v ∈ L → w.rep g v ∈ L := by
      intro g v hv
      rw [hc g v]
      exact L.smul_mem _ hv
    have hL_top : L = ⊤ := (w.irred L hL_inv).resolve_left hL_ne_bot
    have hfinL : Module.finrank w.𝔽 L = 1 := finrank_span_singleton (Ne.symm hv₀_ne)
    rw [← finrank_top w.𝔽 w.V, ← hL_top]
    exact hfinL
  -- Step 5: `c : G →* 𝔽ˣ` vanishes on `P`, hence descends via `quotEquiv` to `χ : kDˣ →* 𝔽ˣ`
  let cHom : w.G →* w.𝔽ˣ :=
    { toFun := c
      map_one' := by
        apply Units.ext
        have h1 : (c 1 : w.𝔽) • v₀ = (1 : w.𝔽) • v₀ := by
          rw [← hc 1 v₀]; simp
        exact smul_left_injective w.𝔽 (Ne.symm hv₀_ne) h1
      map_mul' := fun g₁ g₂ => by
        apply Units.ext
        have h1 : (c (g₁ * g₂) : w.𝔽) • v₀ = ((c g₁ : w.𝔽) * (c g₂ : w.𝔽)) • v₀ := by
          rw [← hc (g₁ * g₂) v₀, map_mul]
          change w.rep g₁ (w.rep g₂ v₀) = _
          rw [hc g₂ v₀, map_smul, hc g₁ v₀, smul_smul, mul_comm]
        exact smul_left_injective w.𝔽 (Ne.symm hv₀_ne) h1 }
  have hc_ker : w.P ≤ cHom.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have h1 : (c g : w.𝔽) • v₀ = (1 : w.𝔽) • v₀ := by
      rw [← hc g v₀, htriv ⟨g, hg⟩ v₀, one_smul]
    exact smul_left_injective w.𝔽 (Ne.symm hv₀_ne) h1
  let cQuot : (w.G ⧸ w.P) →* w.𝔽ˣ := QuotientGroup.lift w.P cHom hc_ker
  let χ : w.kDˣ →* w.𝔽ˣ := cQuot.comp w.quotEquiv.symm.toMonoidHom
  refine ⟨htriv, hdim1, χ, fun g v => ?_⟩
  have hχ : χ (w.quotEquiv (QuotientGroup.mk g)) = c g := by
    change cQuot (w.quotEquiv.symm (w.quotEquiv (QuotientGroup.mk g))) = c g
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [hχ, hc g v]

end BreuilMezard
