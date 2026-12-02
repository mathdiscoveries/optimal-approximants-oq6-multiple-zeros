/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The two scales of the stretched exponential weight

For `0 < α < 1` and `N ≥ 1`: `U = α N^α` and `L = N^(1−α)/α` are positive, `L ≥ 1`,
`L U = N`, and both tend to infinity with `N`.
-/

public section

open Filter
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

variable {α : ℝ}

theorem natCast_rpow_pos {N : ℕ} (hN : 1 ≤ N) (s : ℝ) : 0 < (N : ℝ) ^ s :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) s

theorem scaleU_pos (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) : 0 < scaleU α N :=
  mul_pos hα (natCast_rpow_pos hN α)

theorem scaleL_pos (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) : 0 < scaleL α N :=
  div_pos (natCast_rpow_pos hN _) hα

theorem one_le_scaleL (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ scaleL α N := by
  rw [scaleL, le_div_iff₀ hα, one_mul]
  have : 1 ≤ (N : ℝ) ^ (1 - α) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  linarith

theorem scaleL_mul_scaleU (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    scaleL α N * scaleU α N = N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scaleL, scaleU, div_mul_eq_mul_div, mul_comm α, ← mul_assoc,
    ← Real.rpow_add hN', mul_div_assoc, div_self hα.ne', mul_one, sub_add_cancel,
    Real.rpow_one]

theorem scaleU_eq_div (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) : scaleU α N = N / scaleL α N := by
  rw [eq_div_iff (scaleL_pos hα hN).ne', mul_comm, scaleL_mul_scaleU hα hN]

theorem scaleL_inv {N : ℕ} (hN : 1 ≤ N) :
    (scaleL α N)⁻¹ = α * (N : ℝ) ^ (α - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scaleL, inv_div, div_eq_mul_inv, ← Real.rpow_neg hN'.le, neg_sub]

theorem tendsto_natCast_rpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
  (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

theorem tendsto_scaleU (hα : 0 < α) : Tendsto (fun N : ℕ => scaleU α N) atTop atTop :=
  (tendsto_natCast_rpow hα).const_mul_atTop hα

theorem tendsto_scaleL (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun N : ℕ => scaleL α N) atTop atTop :=
  (tendsto_natCast_rpow (by linarith : (0 : ℝ) < 1 - α)).atTop_div_const hα

theorem eventually_one_le : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1

end OptimalApproximantsOq6MultipleZeros.ThmBProof
