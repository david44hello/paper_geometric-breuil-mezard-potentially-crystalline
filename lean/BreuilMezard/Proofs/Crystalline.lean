-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs
public import BreuilMezard.Proofs.WeightsCycles

/-!
# Proofs for Section 3: Proposition 3.1, Theorem 1.1(a)–(c), and eq. (7)

Proves:
- `proposition_3_1_patch_proof`: derives full generic support on all component tuples
  `(c₀, c_A)` from finite-level compatibility + inverse-limit augmentation + generic
  regularity, then deduces `[M(T/ϖ)]_h = j([R^{crys}_{ρ̄}(λ, τ)/ϖ]_d)`.
- `theorem_1_1_stack_proof`, `theorem_1_1_framed_proof`, `theorem_1_1_numerical_proof`:
  derives `patching_identity` from Proposition 3.1 + exactness of `M(-)`, derives
  effectivity of `[M(σ)]_h` from `ℕ`-valued module lengths, proves stack-coefficient
  detection `pullback r Z x = Z c` for arbitrary cycles `Z` from the smooth-atlas
  basis-component pullback, performs integral extraction via `D⁻¹`, and proves
  existence, effectivity, uniqueness, framed formula, and Hilbert–Samuel formula.
- `section_3_3_any_mod_p_proof`: eq. (7) `[M(V)]_h = j(cyc_{ρ̄}([V]))`.
-/

@[expose] public section

namespace BreuilMezard

/-! ### Multi-factor projective-limit algebra homomorphism and Proposition 3.1 -/

theorem inverseLimit_multi_factor_hom_proof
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
  let phiInf : R_inf →+* InverseLimitRing R_fin trans :=
    { toFun := fun x => ⟨fun N => phi N x, fun N => by
        have h := RingHom.congr_fun (hcompat N) x
        exact h⟩
      map_one' := by
        apply Subtype.ext; funext N; exact map_one (phi N)
      map_mul' := fun x y => by
        apply Subtype.ext; funext N; exact map_mul (phi N) x y
      map_zero' := by
        apply Subtype.ext; funext N; exact map_zero (phi N)
      map_add' := fun x y => by
        apply Subtype.ext; funext N; exact map_add (phi N) x y }
  refine ⟨phiInf, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro ψ ⟨hψ, _, _⟩
  ext x N
  exact hψ N x

/-- Iterated transition map `iterTo N M (h : N ≤ M) : F M → F N` without dependent casts. -/
private def iterTo {F : ℕ → Type*} (f : ∀ N : ℕ, F (N + 1) → F N) :
    ∀ (N M : ℕ), N ≤ M → F M → F N
  | _N, 0, h, x => (Nat.eq_zero_of_le_zero h).symm ▸ x
  | N, M + 1, h, x =>
      if hEq : N = M + 1 then hEq.symm ▸ x
      else iterTo f N M (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) (f M x)

private lemma iterTo_self {F : ℕ → Type*} (f : ∀ N : ℕ, F (N + 1) → F N)
    (N : ℕ) (x : F N) : iterTo f N N le_rfl x = x := by
  cases N <;> simp [iterTo]

private lemma iterTo_succ_of_le {F : ℕ → Type*} (f : ∀ N : ℕ, F (N + 1) → F N)
    {N M : ℕ} (h : N ≤ M) (x : F (M + 1)) :
    iterTo f N (M + 1) (Nat.le_succ_of_le h) x = iterTo f N M h (f M x) := by
  have hne : N ≠ M + 1 := by omega
  simp [iterTo, hne]

private lemma iterTo_comp {F : ℕ → Type*} (f : ∀ N : ℕ, F (N + 1) → F N)
    {N K M : ℕ} (h1 : N ≤ K) (h2 : K ≤ M) (x : F M) :
    iterTo f N K h1 (iterTo f K M h2 x) = iterTo f N M (le_trans h1 h2) x := by
  induction M with
  | zero =>
    have hK0 : K = 0 := Nat.eq_zero_of_le_zero h2
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero (le_trans h1 h2)
    subst hK0; subst hN0
    simp [iterTo]
  | succ M ih =>
    by_cases hKM : K = M + 1
    · subst hKM
      rw [iterTo_self]
    · have hKM' : K ≤ M := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hKM)
      rw [iterTo_succ_of_le f hKM' x, ih hKM', ← iterTo_succ_of_le f (le_trans h1 hKM') x]

/-- König's lemma for countable inverse systems of nonempty finite sets:
if every `F N` is nonempty and finite, with transition maps `f N : F (N + 1) → F N`,
then there exists a coherent thread `t : ∀ N, F N` with `f N (t (N + 1)) = t N`. -/
private lemma konig_inverse_limit_nonempty
    (F : ℕ → Type*) [∀ N, Fintype (F N)] [∀ N, Nonempty (F N)]
    (f : ∀ N : ℕ, F (N + 1) → F N) :
    ∃ t : ∀ N : ℕ, F N, ∀ N : ℕ, f N (t (N + 1)) = t N := by
  classical
  let InfPre : ∀ N : ℕ, F N → Prop := fun N x =>
    ∀ M : ℕ, (h : N ≤ M) → ∃ y : F M, iterTo f N M h y = x
  have hex0 : ∃ x : F 0, InfPre 0 x := by
    by_contra hall
    dsimp [InfPre] at hall
    push Not at hall
    have hall' : ∀ x : F 0, ∃ M : ℕ, ∀ y : F M, iterTo f 0 M (Nat.zero_le M) y ≠ x := by
      intro x
      obtain ⟨M, _, hM⟩ := hall x
      exact ⟨M, hM⟩
    choose k hk using hall'
    let M : ℕ := Finset.univ.sup k
    obtain ⟨yM⟩ := (inferInstance : Nonempty (F M))
    let x0 : F 0 := iterTo f 0 M (Nat.zero_le M) yM
    have hle : k x0 ≤ M := Finset.le_sup (Finset.mem_univ x0)
    let z : F (k x0) := iterTo f (k x0) M hle yM
    exact hk x0 z (iterTo_comp f (Nat.zero_le (k x0)) hle yM)
  have hnext : ∀ (N : ℕ) (x : F N), InfPre N x →
      ∃ x' : F (N + 1), f N x' = x ∧ InfPre (N + 1) x' := by
    intro N x hx
    let fib := Finset.univ.filter fun x' : F (N + 1) => f N x' = x
    by_contra hall
    push Not at hall
    have hall' : ∀ x' : { u : F (N + 1) // u ∈ fib },
        ∃ M : ℕ, N + 1 ≤ M ∧ ∀ y : F M, ∀ h : N + 1 ≤ M, iterTo f (N + 1) M h y ≠ x'.1 := by
      intro ⟨x', hx'⟩
      have hnot : ¬ InfPre (N + 1) x' := hall x' (Finset.mem_filter.mp hx').2
      dsimp [InfPre] at hnot
      push Not at hnot
      obtain ⟨M, hNM, hM⟩ := hnot
      exact ⟨M, hNM, fun y _ => hM y⟩
    choose kf hkf_le hkf using hall'
    let M : ℕ := max (N + 1) (Finset.univ.sup kf)
    have hN1M : N + 1 ≤ M := le_max_left _ _
    obtain ⟨yM, hyM⟩ := hx M (Nat.le_of_succ_le hN1M)
    let x' : F (N + 1) := iterTo f (N + 1) M hN1M yM
    have hfx' : f N x' = x := by
      have h1 : f N x' = iterTo f N (N + 1) (Nat.le_succ N) x' := by
        rw [iterTo_succ_of_le f le_rfl x', iterTo_self]
      rw [h1]
      exact (iterTo_comp f (Nat.le_succ N) hN1M yM).trans hyM
    have hx'_fib : x' ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx'⟩
    let p0 : { u : F (N + 1) // u ∈ fib } := ⟨x', hx'_fib⟩
    let k0 : ℕ := kf p0
    have hle : k0 ≤ M := le_trans (Finset.le_sup (Finset.mem_univ p0)) (le_max_right _ _)
    let z : F k0 := iterTo f k0 M hle yM
    exact hkf p0 z (hkf_le p0) (iterTo_comp f (hkf_le p0) hle yM)
  let seq : ∀ N : ℕ, { x : F N // InfPre N x } :=
    Nat.rec (motive := fun N => { x : F N // InfPre N x })
      ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
      (fun N cur =>
        let h := hnext N cur.1 cur.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  refine ⟨fun N => (seq N).1, fun N => ?_⟩
  exact (Classical.choose_spec (hnext N (seq N).1 (seq N).2)).1

theorem proposition_3_1_patch_proof
    {PlaceOther : Type*} [Fintype PlaceOther] [DecidableEq PlaceOther]
    {C₀ : Type*} [Fintype C₀]
    {C_other : PlaceOther → Type*} [∀ v, Fintype (C_other v)]
    {F₀ F_A : Type*} [DecidableEq F₀] [DecidableEq F_A]
    (inp : PatchingCitedInputs PlaceOther C₀ C_other F₀ F_A) :
    (∀ (c₀ : C₀) (c_A : ∀ v, C_other v), inp.inModuleSupport (c₀, c_A)) ∧
    inp.patchedCycle = cycleEmbed inp.auxCycle inp.ringCycle := by
  classical
  obtain ⟨phiInf, ⟨_, hv0_compat, hoth_compat⟩, _⟩ :=
    inverseLimit_multi_factor_hom_proof inp.locV0 inp.locOther inp.trans inp.phi inp.phi_compat
  have hfull : ∀ (c₀ : C₀) (c_A : ∀ v, C_other v), inp.inModuleSupport (c₀, c_A) := by
    intro c₀ c_A
    let Fib : ℕ → Type := fun N =>
      { x : inp.LevelDatum N // inp.levelAtV0 N x = c₀ ∧ inp.levelAtOther N x = c_A }
    have _ : ∀ N, Fintype (Fib N) := fun N => inferInstance
    have _ : ∀ N, Nonempty (Fib N) := fun N => by
      obtain ⟨x, hx0, hxA⟩ := inp.realized_at_level c₀ c_A N
      exact ⟨⟨x, hx0, hxA⟩⟩
    let fFib : ∀ N : ℕ, Fib (N + 1) → Fib N := fun N x =>
      ⟨inp.levelTrans N x.1,
        (inp.levelAtV0_compat N x.1).trans x.2.1,
        (inp.levelAtOther_compat N x.1).trans x.2.2⟩
    obtain ⟨tFib, htFib⟩ := konig_inverse_limit_nonempty Fib fFib
    let t : ∀ N : ℕ, inp.LevelDatum N := fun N => (tFib N).1
    have ht_compat : ∀ N : ℕ, inp.levelTrans N (t (N + 1)) = t N := fun N =>
      congrArg Subtype.val (htFib N)
    obtain ⟨y, haug, hv0, hoth⟩ :=
      inp.ceggps_aug_of_thread phiInf hv0_compat hoth_compat t ht_compat
    have hv0' : inp.pointAtV0 y = c₀ := hv0.trans (tFib 0).2.1
    have hoth' : inp.pointAtOther y = c_A := hoth.trans (tFib 0).2.2
    have hlie : inp.liesOnComp y (c₀, c_A) :=
      (inp.regular_unique_comp y (c₀, c_A)).mpr (Prod.ext hv0'.symm hoth'.symm)
    exact inp.aug_point_in_supp y (c₀, c_A) haug hlie
  refine ⟨hfull, ?_⟩
  rw [inp.eg14_specialization, inp.ringCycle_eq, inp.auxCycle_eq]
  have hrank : ∀ d : C₀ × (∀ v, C_other v), inp.rank d = 1 := fun ⟨c₀, c_A⟩ =>
    inp.ceggps_rank_on_support (c₀, c_A) (hfull c₀ c_A)
  simp_rw [hrank, Nat.cast_one, one_smul]
  rw [Fintype.sum_prod_type]
  change (∑ c₀ : C₀, ∑ c_A : (∀ v, C_other v),
      cycleProd (inp.localCompCycle c₀) (inp.auxCompCycle c_A)) =
    cycleProd (∑ c₀ : C₀, inp.localCompCycle c₀)
      (∑ c_A : (∀ v, C_other v), inp.auxCompCycle c_A)
  rw [cycleProd_sum_left]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [cycleProd_sum_right]

/-! ### Theorem 1.1: Potentially crystalline geometric Breuil–Mézard -/

private lemma pullback_detects_all_cycles
    {StackComp FramedComp : Type*} [DecidableEq StackComp] [DecidableEq FramedComp]
    (pb : Cycle StackComp →+ Cycle FramedComp) (c : StackComp) (x : FramedComp)
    (h1 : pb (Finsupp.single c 1) x = 1)
    (h0 : ∀ c' : StackComp, c' ≠ c → pb (Finsupp.single c' 1) x = 0)
    (Z : Cycle StackComp) :
    pb Z x = Z c := by
  have hdecomp : Z = ∑ c' ∈ Z.support, Z c' • (Finsupp.single c' (1 : ℤ) : Cycle StackComp) := by
    ext c'
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hc' : c' ∈ Z.support
    · rw [Finset.sum_eq_single c']
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd hc' h
    · have hz : Z c' = 0 := Finsupp.notMem_support_iff.mp hc'
      rw [hz]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      have hne : b ≠ c' := fun h => hc' (h ▸ hb)
      simp [hne]
  have hpb_sum : pb Z = ∑ c' ∈ Z.support, pb (Z c' • (Finsupp.single c' (1 : ℤ) : Cycle StackComp)) := by
    conv_lhs => rw [hdecomp]
    exact map_sum pb _ Z.support
  rw [hpb_sum, Finsupp.finsetSum_apply]
  simp_rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hc : c ∈ Z.support
  · rw [Finset.sum_eq_single c]
    · rw [h1, mul_one]
    · intro b _ hne; rw [h0 b hne, mul_zero]
    · intro h; exact absurd hc h
  · have hz : Z c = 0 := Finsupp.notMem_support_iff.mp hc
    rw [hz]
    exact Finset.sum_eq_zero fun b hb => by
      have hne : b ≠ c := fun h => hc (h ▸ hb)
      rw [h0 b hne, mul_zero]

private lemma patching_identity_derived
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (r : Rhobar) (t : TypeParam) :
    cycleEmbed (cycleOfLengths (d.auxLen r)) (d.framedCycle r t) =
      ∑ σ : SerreWt, d.mult t σ • cycleOfLengths (d.patchedWtLen r σ) := by
  have hprop := (proposition_3_1_patch_proof (d.patchData r t)).2
  rw [d.patchData_ring r t, d.patchData_aux r t, d.exactness_patched r t] at hprop
  exact hprop.symm

private lemma bm_embed_extracted_eq
    {SerreWt TypeParam Rhobar StackComp : Type*}
    {FramedComp : Rhobar → Type*} {AuxComp : Rhobar → Type*}
    [Fintype SerreWt] [LinearOrder SerreWt]
    [DecidableEq StackComp]
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Dinv : Matrix SerreWt SerreWt ℤ)
    (hDinvL : Dinv * Matrix.of (fun b c => d.mult (d.liftParam b) c) = 1)
    (r : Rhobar) (σ : SerreWt) :
    cycleEmbed (cycleOfLengths (d.auxLen r))
      (∑ b : SerreWt, Dinv σ b • d.framedCycle r (d.liftParam b)) =
      cycleOfLengths (d.patchedWtLen r σ) := by
  rw [cycleEmbed_finset_sum]
  simp_rw [cycleEmbed_smul, patching_identity_derived d r]
  exact inv_matrix_recover_smul (Matrix.of fun b c => d.mult (d.liftParam b) c)
    Dinv hDinvL (fun s => cycleOfLengths (d.patchedWtLen r s)) σ

theorem theorem_1_1_stack_proof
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
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.ghs_lift_unitriangular
  let Z₀ : SerreWt → Cycle StackComp := fun σ =>
    ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b)
  have hpull_Z₀ : ∀ (r : Rhobar) (σ : SerreWt),
      d.pullback r (Z₀ σ) = ∑ b : SerreWt, Dinv σ b • d.framedCycle r (d.liftParam b) := by
    intro r σ
    change d.pullback r (∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, d.eg23_pullback_crys]
  have hj_Z₀ : ∀ (r : Rhobar) (σ : SerreWt),
      cycleEmbed (cycleOfLengths (d.auxLen r)) (d.pullback r (Z₀ σ)) =
        cycleOfLengths (d.patchedWtLen r σ) := by
    intro r σ
    rw [hpull_Z₀]
    exact bm_embed_extracted_eq d Dinv hDinvL r σ
  have hframed_eff : ∀ (r : Rhobar) (σ : SerreWt), Effective (d.pullback r (Z₀ σ)) := by
    intro r σ
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (cycleOfLengths (d.auxLen r))
      (cycleOfLengths_effective (d.auxLen r))
      (cycleOfLengths_ne_zero (d.auxLen r) (d.auxLen_pos_exists r))
    rw [← hprop.2.1, hj_Z₀]
    exact cycleOfLengths_effective (d.patchedWtLen r σ)
  have hframed_eq : ∀ (r : Rhobar) (t : TypeParam),
      d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z₀ σ) := by
    intro r t
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (cycleOfLengths (d.auxLen r))
      (cycleOfLengths_effective (d.auxLen r))
      (cycleOfLengths_ne_zero (d.auxLen r) (d.auxLen_pos_exists r))
    apply hprop.1
    rw [patching_identity_derived d r t, cycleEmbed_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cycleEmbed_smul, hj_Z₀]
  have hstack_eff : ∀ σ : SerreWt, Effective (Z₀ σ) := by
    intro σ c
    obtain ⟨r, x, h1, h0⟩ := d.eg23_smooth_atlas_point c
    rw [← pullback_detects_all_cycles (d.pullback r) c x h1 h0 (Z₀ σ)]
    exact hframed_eff r σ x
  have hstack_eq : ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z₀ σ := by
    intro t
    ext c
    obtain ⟨r, x, h1, h0⟩ := d.eg23_smooth_atlas_point c
    rw [← pullback_detects_all_cycles (d.pullback r) c x h1 h0 (d.stackCycle t),
      ← pullback_detects_all_cycles (d.pullback r) c x h1 h0 (∑ σ : SerreWt, d.mult t σ • Z₀ σ)]
    rw [d.eg23_pullback_crys, map_sum]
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
    [∀ r, Fintype (FramedComp r)] [∀ r, DecidableEq (FramedComp r)]
    [∀ r, Fintype (AuxComp r)] [∀ r, DecidableEq (AuxComp r)]
    (d : CrystallineBMCitedInputs SerreWt TypeParam Rhobar StackComp FramedComp AuxComp)
    (Z : SerreWt → Cycle StackComp)
    (hZ : (∀ σ : SerreWt, Effective (Z σ)) ∧
      ∀ t : TypeParam, d.stackCycle t = ∑ σ : SerreWt, d.mult t σ • Z σ) :
    ∀ r : Rhobar,
      (∀ σ : SerreWt, Effective (d.pullback r (Z σ))) ∧
      ∀ t : TypeParam, d.framedCycle r t = ∑ σ : SerreWt, d.mult t σ • d.pullback r (Z σ) := by
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.ghs_lift_unitriangular
  have hZ_formula : ∀ σ, Z σ = ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b) := by
    intro σ
    simp_rw [hZ.2]
    exact (inv_matrix_recover_smul D Dinv hDinvL Z σ).symm
  intro r
  constructor
  · intro σ
    have hprop := cycleEmbed_injective_and_reflects_effective_proof
      (C₁ := FramedComp r) (cycleOfLengths (d.auxLen r))
      (cycleOfLengths_effective (d.auxLen r))
      (cycleOfLengths_ne_zero (d.auxLen r) (d.auxLen_pos_exists r))
    rw [← hprop.2.1, hZ_formula σ, map_sum]
    simp_rw [map_zsmul, d.eg23_pullback_crys]
    rw [bm_embed_extracted_eq d Dinv hDinvL r σ]
    exact cycleOfLengths_effective (d.patchedWtLen r σ)
  · intro t
    rw [← d.eg23_pullback_crys, hZ.2 t, map_sum]
    refine Finset.sum_congr rfl fun σ _ => map_zsmul (d.pullback r) (d.mult t σ) (Z σ)

theorem theorem_1_1_numerical_proof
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
  intro r t
  rw [(theorem_1_1_framed_proof d Z hZ r).2 t, hsMult_finset_sum]
  refine Finset.sum_congr rfl fun σ _ => hsMult_smul (d.compHS r) (d.mult t σ) (d.pullback r (Z σ))

theorem section_3_3_any_mod_p_proof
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
  let D : Matrix SerreWt SerreWt ℤ := Matrix.of fun b c => d.mult (d.liftParam b) c
  obtain ⟨_, Dinv, _, hDinvL⟩ := unitriangular_integral_inverse_proof D d.ghs_lift_unitriangular
  have hZ_formula : ∀ σ, Z σ = ∑ b : SerreWt, Dinv σ b • d.stackCycle (d.liftParam b) := by
    intro σ
    simp_rw [hZ.2]
    exact (inv_matrix_recover_smul D Dinv hDinvL Z σ).symm
  rw [hV, cycleEmbed_finset_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cycleEmbed_smul, hZ_formula σ, map_sum]
  simp_rw [map_zsmul, d.eg23_pullback_crys]
  rw [bm_embed_extracted_eq d Dinv hDinvL r σ]

end BreuilMezard
