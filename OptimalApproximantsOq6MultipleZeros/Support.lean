/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Supporting lemmas on energies, coefficient sums, boundary zeros and the cubic weight. -/

public section
open Filter Polynomial
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.Support

theorem residual_eval_at_root (f q : Poly) (z : ℂ) (hz : f.eval z = 0) :
    (residual f q).eval z = 1 := by
  simp [residual, hz]

theorem energy_nonneg (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (p : Poly) :
    0 ≤ energy ω p := by
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (sq_nonneg _)

theorem norm_eval_le_wiener (p : Poly) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ wienerNorm p := by
  calc
    ‖p.eval z‖ = ‖∑ k ∈ p.support, p.coeff k * z ^ k‖ := by rw [eval_eq_sum, sum_def]
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ wienerNorm p := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem wiener_sq_le_reciprocal_mul_energy (ω : Weight) (hω : ∀ k, 0 < ω k)
    (p : Poly) : wienerNorm p ^ 2 ≤ (∑ k ∈ p.support, (ω k)⁻¹) * energy ω p := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => inv_nonneg.mpr (hω k).le
  · exact fun k _ => mul_nonneg (hω k).le (sq_nonneg _)
  · intro k _
    rw [← mul_assoc, inv_mul_cancel₀ (hω k).ne', one_mul]

/-- A boundary zero forces a quantitative lower bound for every competitor.
The sum over support can be enlarged to the entire inverse-weight sum. -/
theorem boundary_energy_obstruction (ω : Weight) (hω : ∀ k, 0 < ω k)
    (f q : Poly) (z : ℂ) (hz : ‖z‖ = 1) (hf : f.eval z = 0) :
    1 ≤ (∑ k ∈ (residual f q).support, (ω k)⁻¹) * energy ω (residual f q) := by
  have h : (1 : ℝ) ≤ wienerNorm (residual f q) := by
    simpa only [residual_eval_at_root f q z hf, norm_one] using
      norm_eval_le_wiener (residual f q) z hz.le
  calc
    (1 : ℝ) = 1 ^ 2 := by simp
    _ ≤ wienerNorm (residual f q) ^ 2 := (sq_le_sq₀ zero_le_one (zero_le_one.trans h)).2 h
    _ ≤ _ := wiener_sq_le_reciprocal_mul_energy ω hω _

theorem compact_convergence_at_zero (f : Poly) (q : ℕ → Poly)
    (hf : NoInteriorZero f) (hc : CompactConvergence f q) :
    Tendsto (fun n => (residual f (q n)).eval 0) atTop (𝓝 0) := by
  apply (hc {0} isCompact_singleton ?_).tendsto_at (Set.mem_singleton 0)
  intro z hz
  obtain rfl : z = 0 := Set.mem_singleton_iff.mp hz
  exact ⟨by simp, hf 0 (by simp)⟩

theorem cubic_weight_positive (k : ℕ) : 0 < cubicWeight k := Real.exp_pos _

theorem cubic_weight_normalized : NormalizedPositive cubicWeight := by
  refine ⟨?_, cubic_weight_positive⟩
  simp [cubicWeight, Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0)]

theorem cubic_weight_antitone : Antitone cubicWeight := by
  intro i j hij
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg i)
    (by exact_mod_cast hij) (by norm_num)))

theorem cubic_reciprocal_diverges : ReciprocalDiverges cubicWeight := by
  have hk (k : ℕ) : 1 ≤ (cubicWeight k)⁻¹ := by
    apply (one_le_inv₀ (cubic_weight_positive k)).2
    simpa only [cubic_weight_normalized.1] using cubic_weight_antitone (Nat.zero_le k)
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  calc
    (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    _ = ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range (n + 1), (cubicWeight k)⁻¹ :=
      Finset.sum_le_sum fun k _ => hk k

/-- The ratio of the weights at the endpoints of `[j, 2j]` is unbounded. -/
theorem cubicWeight_not_doubling : ¬ Doubling cubicWeight := by
  rintro ⟨C, _, hC⟩
  let a : ℝ := 2 / 5
  have ha : 0 < a := by norm_num [a]
  have hd : 0 < (2 : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  have hg : Tendsto (fun j : ℕ => (j : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨j, hj⟩ := (hg.eventually_gt_atTop (C / (2 ^ a - 1))).exists
  have hlarge : C < (j : ℝ) ^ a * (2 ^ a - 1) := (div_lt_iff₀ hd).mp hj
  have hr := (hC j (2 * j) (by omega) (by omega)).1
  change Real.exp (-((j : ℝ) ^ a)) ≤ C * Real.exp (-(((2 * j : ℕ) : ℝ) ^ a)) at hr
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (Nat.cast_nonneg j)] at hr
  have hb := (div_le_iff₀ (Real.exp_pos _)).mpr hr
  rw [← Real.exp_sub] at hb
  have he := Real.add_one_le_exp (-((j : ℝ) ^ a) - -(2 ^ a * (j : ℝ) ^ a))
  linarith only [hb, he, hlarge]

end OptimalApproximantsOq6MultipleZeros.Support
