/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
import OptimalApproximantsOq6MultipleZeros.Support
import OptimalApproximantsOq6MultipleZeros.CA02.Kernel
import OptimalApproximantsOq6MultipleZeros.CA02.Asymptotic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Realness of the cubic residuals and failure of doubling

Conjugating the coefficients of an optimal approximant of a real polynomial gives another
optimal approximant, so uniqueness makes the residual real.
-/

public section

open Polynomial Filter
open scoped BigOperators Topology ComplexConjugate

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

open Support

private theorem energy_map_conj (ω : Weight) (p : Poly) :
    energy ω (p.map (starRingEnd ℂ)) = energy ω p := by
  have hs : (p.map (starRingEnd ℂ)).support = p.support :=
    support_map_of_injective p (starRingEnd ℂ).injective
  simp only [energy, hs, coeff_map, Complex.norm_conj]

private theorem residual_map_conj (q : Poly) :
    residual cubic (q.map (starRingEnd ℂ)) = (residual cubic q).map (starRingEnd ℂ) := by
  simp [residual, cubic]

/-- The residual of an optimal approximant of the cubic is real at `-1`. -/
theorem residual_eval_im {n : ℕ} {q : Poly} (h : IsOptimal cubicWeight cubic n q) :
    ((residual cubic q).eval (-1)).im = 0 := by
  have hconj : IsOptimal cubicWeight cubic n (q.map (starRingEnd ℂ)) := by
    refine ⟨natDegree_map_le.trans h.1, fun p hp => ?_⟩
    rw [residual_map_conj, energy_map_conj]
    exact h.2 p hp
  have heq := IsOptimal.unique cubic_weight_positive cubic_ne_zero hconj h
  have hr := residual_map_conj q
  rw [heq] at hr
  have he := eval₂_at_apply (p := residual cubic q) (starRingEnd ℂ) (-1)
  rw [← eval_map, ← hr, map_neg, map_one] at he
  exact Complex.conj_eq_iff_im.mp he.symm

theorem cubicWeight_ratio (j : ℕ) : cubicWeight j / cubicWeight (2 * j) =
    Real.exp (((2 : ℝ) ^ (2 / 5 : ℝ) - 1) * (j : ℝ) ^ (2 / 5 : ℝ)) := by
  rw [cubicWeight, cubicWeight, ← Real.exp_sub, Nat.cast_mul, Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) (Nat.cast_nonneg j)]
  congr 1
  ring

theorem cubicWeight_ratio_unbounded (C : ℝ) :
    ∃ j : ℕ, C < cubicWeight j / cubicWeight (2 * j) := by
  have hd : 0 < (2 : ℝ) ^ (2 / 5 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hg : Tendsto (fun j : ℕ => Real.exp (((2 : ℝ) ^ (2 / 5 : ℝ) - 1) *
      (j : ℝ) ^ (2 / 5 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hd)
  obtain ⟨j, hj⟩ := (hg.eventually_gt_atTop C).exists
  exact ⟨j, by rwa [cubicWeight_ratio]⟩

theorem tendsto_sqrt_energy {q : ℕ → Poly} (hq : OptimalSequence cubicWeight cubic q) :
    Tendsto (fun n => Real.sqrt (energy cubicWeight (residual cubic (q n)))) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto _).comp (tendsto_energy hq)
  rwa [Real.sqrt_zero] at this

end OptimalApproximantsOq6MultipleZeros.CA02Proof
