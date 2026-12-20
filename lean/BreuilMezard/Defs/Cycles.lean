-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Formal cycles, effectivity, products, and Hilbert–Samuel multiplicity

Definitions for Sections 1.1, 3.1, 3.3, 4, and 5: formal integral cycles on a
set of irreducible components, coefficientwise positivity and ordering,
product of cycles on independent factors, and linear extension of
Hilbert–Samuel multiplicity.
-/

@[expose] public section
noncomputable section

namespace BreuilMezard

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

end BreuilMezard
