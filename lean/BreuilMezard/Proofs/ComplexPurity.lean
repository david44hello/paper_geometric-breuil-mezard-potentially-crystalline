-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import BreuilMezard.Defs.Weights
public import BreuilMezard.Defs.WeilDeligne
public import BreuilMezard.Proofs.WeilDeligne
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Complex absolute-value purity specialization and rank-one normalization example

Supporting theorems directly connecting the abstract algebraic results to two
explicit instantiations in the paper:
- Lemma 5.2: specialization of `lemma_5_2_pure_strings_eq` to `K = ℂ` with the
  logarithmic absolute value `v(x) = log ‖x‖` under a fixed isomorphism `ℚ̄_p ≃ ℂ`.
- Section 1.1: the rank-one comparison example over `ℚ_p` (weight 1 with trivial
  inertia vs. weight 0 with cyclotomic inertia).
-/

@[expose] public section

namespace BreuilMezard

/-- Logarithmic norm `v(x) = log ‖x‖` on `ℂˣ` is additive. -/
lemma complex_log_norm_mul (x y : ℂˣ) :
    Real.log ‖(x * y : ℂˣ).1‖ = Real.log ‖(x : ℂ)‖ + Real.log ‖(y : ℂ)‖ := by
  simp only [Units.val_mul, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.mpr x.ne_zero) (norm_ne_zero_iff.mpr y.ne_zero)

/-- Lemma 5.2 specialization over `ℂ`: a family of Weil–Deligne `q`-strings
with `1 < ‖q‖` and common logarithmic midpoint `2 log ‖head‖ - (len - 1) log ‖q‖ = w`
satisfies `stringRankPow strings i = stringGcdDeg q strings S i` for every `i ≥ 1`. -/
theorem pure_strings_complex_norm {m : ℕ}
    (q : ℂˣ) (hq : 1 < ‖(q : ℂ)‖) (w : ℝ)
    (strings : Fin m → WDString ℂ) (S : Finset ℂˣ)
    (hmid : ∀ t : Fin m,
      2 * Real.log ‖((strings t).head : ℂ)‖ -
        (((strings t).len - 1 : ℕ) : ℝ) * Real.log ‖(q : ℂ)‖ = w)
    (hcov : ∀ t : Fin m, ∀ k ∈ Finset.range (strings t).len,
      (q⁻¹ : ℂˣ) ^ k * (strings t).head ∈ S)
    (i : ℕ) (hi : 1 ≤ i) :
    stringRankPow strings i = stringGcdDeg q strings S i := by
  have hpure : IsPureStrings q (fun x : ℂˣ => Real.log ‖(x : ℂ)‖) w strings :=
    ⟨complex_log_norm_mul, Real.log_pos hq, hmid⟩
  exact lemma_5_2_pure_strings_eq_proof q (fun x : ℂˣ => Real.log ‖(x : ℂ)‖) w
    strings S hpure hcov i hi

/-- Section 1.1 rank-one normalization example: for `n = 1`, weight `λ = 1`
has positive Hodge–Tate weight `1` and negative twisted weight `-1`, and on
residual units `u ∈ (ZMod p)ˣ` the weight-1 trivial-inertia character `u^1 · 1`
and the weight-0 cyclotomic-inertia character `u^0 · u` both equal `u`. -/
theorem rank_one_normalization_example (p : ℕ) (u : (ZMod p)ˣ) :
    htPos (fun _ : Fin 1 => (1 : ℤ)) 0 = 1 ∧
    htNegTwisted (fun _ : Fin 1 => (1 : ℤ)) 0 = -1 ∧
    u ^ (1 : ℕ) * (1 : (ZMod p)ˣ) = u ∧
    u ^ (0 : ℕ) * u = u := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · simp [htPos]
  · simp [htNegTwisted, htPos]

end BreuilMezard
