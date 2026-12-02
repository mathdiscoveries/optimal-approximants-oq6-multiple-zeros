/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Assembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The second term for the cubic

Theorem B at `m = 3`, `α = 2/5`: the leading term is `(2/125) N^(1/5)`, `c₁/U = 3 N^(−2/5)`,
and `lead · (U⁻² + L⁻¹) = (1/10) N^(−3/5) + (4/625) N^(−2/5) = O(N^(−2/5))`.
-/

public section

open Filter Asymptotics Polynomial
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-- Powers `N^(k/5)` in terms of `t = N^(1/5)`. -/
private theorem rpow_fifth {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (N : ℝ) ^ ((k : ℝ) / 5) = ((N : ℝ) ^ (1 / 5 : ℝ)) ^ k := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  rw [← Real.rpow_mul_natCast hN0]
  ring_nf

private theorem cubic_main {N : ℕ} (hN : 1 ≤ N) :
    endpointLead 3 (2 / 5) N * (1 + endpointSecond 3 (2 / 5) / scaleU (2 / 5) N) =
      2 / 125 * (N : ℝ) ^ (1 / 5 : ℝ) + 6 / 125 * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 < (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have h2 := rpow_fifth hN 2
  rw [endpointLead, endpointSecond, scaleU, Real.rpow_neg hN0.le,
    show ((3 : ℕ) : ℝ) * (2 / 5) - 1 = 1 / 5 by norm_num,
    show (2 / 5 : ℝ) = ((2 : ℕ) : ℝ) / 5 by norm_num, h2]
  norm_num [Nat.factorial]
  field_simp
  ring

private theorem cubic_err {N : ℕ} (hN : 1 ≤ N) :
    endpointLead 3 (2 / 5) N * ((scaleU (2 / 5) N ^ 2)⁻¹ + (scaleL (2 / 5) N)⁻¹) =
      1 / 10 * (N : ℝ) ^ (-(3 / 5) : ℝ) + 4 / 625 * (N : ℝ) ^ (-(2 / 5) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 < (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
  rw [endpointLead, scaleU, scaleL, Real.rpow_neg hN0.le, Real.rpow_neg hN0.le,
    show ((3 : ℕ) : ℝ) * (2 / 5) - 1 = 1 / 5 by norm_num,
    show (1 : ℝ) - 2 / 5 = ((3 : ℕ) : ℝ) / 5 by norm_num,
    show (3 / 5 : ℝ) = ((3 : ℕ) : ℝ) / 5 by norm_num,
    show (2 / 5 : ℝ) = ((2 : ℕ) : ℝ) / 5 by norm_num, rpow_fifth hN 2, rpow_fifth hN 3]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- `lead · (U⁻² + L⁻¹) = O(N^(−2/5))` for the cubic. -/
private theorem cubic_err_isBigO :
    (fun N : ℕ => endpointLead 3 (2 / 5) N *
        ((scaleU (2 / 5) N ^ 2)⁻¹ + (scaleL (2 / 5) N)⁻¹)) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(2 / 5) : ℝ) := by
  refine IsBigO.of_bound (1 / 10 + 4 / 625) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h35 : (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ (N : ℝ) ^ (-(2 / 5) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hp3 : 0 ≤ (N : ℝ) ^ (-(3 / 5) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hp2 : 0 ≤ (N : ℝ) ^ (-(2 / 5) : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [cubic_err hN, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp2]
  nlinarith

/-- The cubic second term, from the two inputs of Theorem B. -/
theorem cubic_two_term_of (hM : MomentHyp (2 / 5)) (hT : AlternatingHyp (2 / 5)) :
    ForOptimal cubicWeight cubic fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) -
          (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) +
            (6 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ (-(2 / 5) : ℝ) := by
  have hB := endpoint_two_term_of (by norm_num) (by norm_num) hM hT 3 (by norm_num)
  refine ⟨hB.1, fun q hq => ?_⟩
  have h := hB.2 q hq
  have ht := tendsto_add_atTop_nat 3
  refine (h.trans (cubic_err_isBigO.comp_tendsto ht)).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [cubic_main (by omega)]
  rfl

end OptimalApproximantsOq6MultipleZeros.ThmBProof
