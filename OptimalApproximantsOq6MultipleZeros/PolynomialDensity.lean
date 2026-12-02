/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import Mathlib.Tactic.Linarith

/-! For decreasing nonnegative weights, every fixed polynomial multiplier is
bounded in coefficient energy. Approximation of the constant therefore gives
approximation of each polynomial. -/

public section

open Polynomial
open scoped BigOperators

namespace OptimalApproximantsOq6MultipleZeros

private theorem energy_on (ω : Weight) (p : Poly) (s : Finset ℕ)
    (h : p.support ⊆ s) :
    energy ω p = ∑ k ∈ s, ω k * ‖p.coeff k‖ ^ 2 := by
  apply Finset.sum_subset h
  intro k _ hk
  simp [notMem_support_iff.mp hk]

private theorem energy_add_bound (ω : Weight) (hw : ∀ k, 0 ≤ ω k) (p q : Poly) :
    energy ω (p + q) ≤ 2 * (energy ω p + energy ω q) := by
  classical
  let s := p.support ∪ q.support
  rw [energy_on ω (p + q) s support_add,
    energy_on ω p s Finset.subset_union_left,
    energy_on ω q s Finset.subset_union_right,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have ha := norm_add_le (p.coeff k) (q.coeff k)
  have hb := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ha
  have hc : ‖p.coeff k + q.coeff k‖ ^ 2 ≤
      2 * (‖p.coeff k‖ ^ 2 + ‖q.coeff k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p.coeff k‖ - ‖q.coeff k‖)]
  rw [coeff_add]
  calc
    _ ≤ ω k * (2 * (‖p.coeff k‖ ^ 2 + ‖q.coeff k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hc (hw k)
    _ = _ := by ring

/-- A single monomial shifts the coefficients up into weakly smaller weights. -/
private theorem energy_monomial_mul (ω : Weight) (ha : Antitone ω)
    (n : ℕ) (c : ℂ) (p : Poly) :
    energy ω (monomial n c * p) ≤ ‖c‖ ^ 2 * energy ω p := by
  classical
  let s := p.support.image (fun i => i + n)
  have hs : (monomial n c * p).support ⊆ s := by
    intro k hk
    have hcoeff := mem_support_iff.mp hk
    have hn : n ≤ k := by
      by_contra! hh
      apply hcoeff
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
        ite_eq_right (Nat.not_le_of_lt hh), mul_zero]
    refine Finset.mem_image.mpr ⟨k - n, mem_support_iff.mpr ?_, Nat.sub_add_cancel hn⟩
    intro hzero
    have heq := coeff_monomial_mul p n (k - n) c
    rw [Nat.sub_add_cancel hn, hzero, mul_zero] at heq
    exact hcoeff heq
  rw [energy_on ω _ s hs, energy, Finset.mul_sum]
  dsimp only [s]
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_monomial_mul, norm_mul, mul_pow]
  calc
    _ ≤ ω i * (‖c‖ ^ 2 * ‖p.coeff i‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (ha (Nat.le_add_right i n))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- Multiplication by any fixed polynomial has a finite energy bound. -/
theorem polynomial_multiplier_bound (ω : Weight) (hw : ∀ k, 0 ≤ ω k)
    (ha : Antitone ω) (p : Poly) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : Poly, energy ω (p * r) ≤ C * energy ω r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨2 * (A + B), by positivity, fun r => ?_⟩
    rw [add_mul]
    calc
      _ ≤ 2 * (energy ω (p * r) + energy ω (q * r)) := energy_add_bound ω hw _ _
      _ ≤ 2 * (A * energy ω r + B * energy ω r) :=
        mul_le_mul_of_nonneg_left (add_le_add (hp r) (hq r)) (by norm_num)
      _ = _ := by ring
  | monomial n c =>
    refine ⟨‖c‖ ^ 2 + 1, by positivity, fun r => ?_⟩
    apply (energy_monomial_mul ω ha n c r).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem cyclic_iff_polynomial_density (ω : Weight) (hw : ∀ k, 0 ≤ ω k)
    (ha : Antitone ω) (f : Poly) :
    Cyclic ω f ↔ ∀ (p : Poly) (ε : ℝ), 0 < ε →
      ∃ q : Poly, energy ω (p - q * f) < ε := by
  constructor
  · intro hc p ε hε
    obtain ⟨C, hC, hp⟩ := polynomial_multiplier_bound ω hw ha p
    obtain ⟨r, hr⟩ := hc (ε / C) (div_pos hε hC)
    refine ⟨p * r, ?_⟩
    have heq : p - (p * r) * f = p * residual f r := by
      rw [residual, mul_sub, mul_one, mul_assoc]
    rw [heq]
    apply (hp _).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hr
  · intro h ε hε
    exact h 1 ε hε

end OptimalApproximantsOq6MultipleZeros
