/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
import OptimalApproximantsOq6MultipleZeros.CA01.Criterion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Consequences of the doubling criterion

The form for all eligible polynomials, its converse from the single polynomial `1 - X`,
and the power weights `(k + 1) ^ a`.
-/

public section

open Polynomial Filter
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros.CA01Proof

theorem one_sub_X_ne_zero : (1 - X : Poly) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem noInteriorZero_one_sub_X : NoInteriorZero (1 - X) := by
  intro z hz h
  have hz1 : z = 1 := by
    rw [eval_sub, eval_one, eval_X, sub_eq_zero] at h
    exact h.symm
  rw [hz1, norm_one] at hz
  exact lt_irrefl _ hz

theorem not_noBoundaryZero_one_sub_X : ¬ NoBoundaryZero (1 - X) :=
  fun h => h 1 norm_one (by simp)

theorem diverges_of_one_sub_X {ω : Weight} (hω : NormalizedPositive ω)
    (h : ForOptimal ω (1 - X) (CompactConvergence (1 - X))) : ReciprocalDiverges ω := by
  obtain ⟨⟨q, hq⟩, hall⟩ := h
  exact diverges_of_compactConvergence hω noInteriorZero_one_sub_X hq (hall q hq)
    not_noBoundaryZero_one_sub_X

theorem all_iff_diverges {ω : Weight} (hω : NormalizedPositive ω) (ha : AdjacentRatio ω)
    (hd : Doubling ω) :
    (∀ f : Poly, f ≠ 0 → NoInteriorZero f → ForOptimal ω f (CompactConvergence f)) ↔
      ReciprocalDiverges ω := by
  constructor
  · intro h
    exact diverges_of_one_sub_X hω (h _ one_sub_X_ne_zero noInteriorZero_one_sub_X)
  · intro h f hf hi
    obtain ⟨he, hall⟩ := criterion hω ha hd hf hi
    exact ⟨he, fun q hq => (hall q hq).mpr (Or.inr h)⟩

section Power

variable (a : ℝ)

private theorem power_pos (k : ℕ) : 0 < ((k : ℝ) + 1) ^ a := by positivity

theorem power_normalizedPositive : NormalizedPositive (fun k => ((k : ℝ) + 1) ^ a) :=
  ⟨by simp, power_pos a⟩

theorem power_adjacentRatio : AdjacentRatio (fun k => ((k : ℝ) + 1) ^ a) := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) atTop (𝓝 1) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (h.comp (tendsto_add_atTop_nat 1)).const_sub 1
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 := h1.rpow_const (p := a) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr fun k => ?_
  change _ = ((k : ℝ) + 1) ^ a / (((k + 1 : ℕ) : ℝ) + 1) ^ a
  rw [Real.div_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]

private theorem rpow_le_of_ratio {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) : r ^ a ≤ 2 ^ |a| := by
  have hr : 0 < r := by linarith
  have hlog : |Real.log r| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    · exact Real.log_le_log hr h2
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos two_pos]
  apply Real.exp_le_exp.mpr
  calc
    Real.log r * a ≤ |Real.log r * a| := le_abs_self _
    _ = |Real.log r| * |a| := abs_mul _ _
    _ ≤ Real.log 2 * |a| := mul_le_mul_of_nonneg_right hlog (abs_nonneg a)

theorem power_doubling : Doubling (fun k => ((k : ℝ) + 1) ^ a) := by
  refine ⟨2 ^ |a|, Real.one_le_rpow (by norm_num) (abs_nonneg a), fun j k h1 h2 => ?_⟩
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1' : (j : ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) ≤ 2 * j + 1 := by exact_mod_cast h2
  constructor
  · have h := rpow_le_of_ratio a (r := ((j : ℝ) + 1) / ((k : ℝ) + 1))
      (by rw [div_le_div_iff₀ two_pos hk]; linarith) (by rw [div_le_iff₀ hk]; linarith)
    rwa [Real.div_rpow hj.le hk.le, div_le_iff₀ (power_pos a k)] at h
  · have h := rpow_le_of_ratio a (r := ((k : ℝ) + 1) / ((j : ℝ) + 1))
      (by rw [div_le_div_iff₀ two_pos hj]; linarith) (by rw [div_le_iff₀ hj]; linarith)
    rwa [Real.div_rpow hk.le hj.le, div_le_iff₀ (power_pos a j)] at h

theorem power_diverges_iff : ReciprocalDiverges (fun k => ((k : ℝ) + 1) ^ a) ↔ a ≤ 1 := by
  have hnn (k : ℕ) : 0 ≤ (((k : ℝ) + 1) ^ a)⁻¹ := (inv_pos.mpr (power_pos a k)).le
  have hsum : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ a)⁻¹) ↔ 1 < a := by
    rw [← Real.summable_nat_rpow_inv,
      ← summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ a)⁻¹) 1]
    simp only [Nat.cast_add, Nat.cast_one]
  have hshift : ReciprocalDiverges (fun k => ((k : ℝ) + 1) ^ a) ↔
      Tendsto (fun n => ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ a)⁻¹) atTop atTop := by
    unfold ReciprocalDiverges
    exact tendsto_add_atTop_iff_nat
      (f := fun n => ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ a)⁻¹) 1
  rw [hshift, ← not_summable_iff_tendsto_nat_atTop_of_nonneg hnn, hsum, not_lt]

theorem power_criterion (f : Poly) (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal (fun k => ((k : ℝ) + 1) ^ a) f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ a ≤ 1 := by
  have h := criterion (power_normalizedPositive a) (power_adjacentRatio a) (power_doubling a) hf hi
  simpa only [power_diverges_iff] using h

end Power

end OptimalApproximantsOq6MultipleZeros.CA01Proof
