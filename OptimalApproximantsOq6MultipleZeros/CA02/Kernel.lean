/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
public import OptimalApproximantsOq6MultipleZeros.CA02.Sums
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The residual of the cubic as a weighted quadratic kernel

The normal equations say that the weighted residual coefficients of the cubic have
vanishing third differences, so they are a quadratic polynomial in the index. In the
reversed scaled coordinate the three divisibility conditions become a linear system
whose matrix is the moment matrix.
-/

public section

open Polynomial
open scoped BigOperators ComplexConjugate

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

theorem cubic_eq : cubic = 1 - 3 * X + 3 * X ^ 2 - X ^ 3 := by
  unfold cubic
  ring

theorem natDegree_cubic : cubic.natDegree = 3 := by
  have h : cubic = -(X - 1) ^ 3 := by unfold cubic; ring
  rw [h, natDegree_neg, natDegree_pow, ← C_1, natDegree_X_sub_C]

theorem cubic_ne_zero : cubic ≠ 0 := by
  intro h
  have := natDegree_cubic
  simp [h] at this

private theorem cubic_coeff : cubic.coeff 0 = 1 ∧ cubic.coeff 1 = -3 ∧ cubic.coeff 2 = 3 ∧
    cubic.coeff 3 = -1 := by
  have h : cubic = C 1 * X ^ 0 + C (-3) * X ^ 1 + C 3 * X ^ 2 + C (-1) * X ^ 3 := by
    have h3 : (C 3 : Poly) = 3 := map_ofNat C 3
    rw [cubic_eq, C_neg, C_neg, C_1, h3]
    ring
  rw [h]
  simp [coeff_X_pow, coeff_one]

/-- A sequence with vanishing third differences is quadratic. -/
private theorem quadratic_of_third_difference (d : ℕ → ℂ) (n : ℕ)
    (hd : ∀ j ≤ n, d (j + 3) = 3 * d (j + 2) - 3 * d (j + 1) + d j) :
    ∃ A B C : ℂ, ∀ j ≤ n + 3, d j = A + B * j + C * (j : ℂ) ^ 2 := by
  refine ⟨d 0, (4 * d 1 - 3 * d 0 - d 2) / 2, (d 2 - 2 * d 1 + d 0) / 2, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    match j with
    | 0 => simp
    | 1 => push_cast; ring
    | 2 => push_cast; ring
    | j + 3 =>
      rw [hd j (by omega), ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega),
        ih j (by omega) (by omega)]
      push_cast
      ring

/-- The three divisibility conditions as power moments of the coefficients. -/
private theorem power_moments (q : Poly) (M : ℕ) (hM : (residual cubic q).natDegree ≤ M) :
    ∑ k ∈ Finset.range (M + 1), (residual cubic q).coeff k = 1 ∧
    ∑ k ∈ Finset.range (M + 1), (residual cubic q).coeff k * k = 0 ∧
    ∑ k ∈ Finset.range (M + 1), (residual cubic q).coeff k * (k : ℂ) ^ 2 = 0 := by
  have hsum (p : Poly) (hp : p.natDegree ≤ M) :
      ∑ k ∈ Finset.range (M + 1), p.coeff k = p.eval 1 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp
  have hcoeff (p : Poly) (k : ℕ) : (X * derivative p).coeff k = p.coeff k * k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; rfl
  have hdeg (p : Poly) (hp : p.natDegree ≤ M) : (X * derivative p).natDegree ≤ M := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk), zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum _ hM]
    simp [residual, cubic]
  · have := hsum _ (hdeg _ hM)
    simp only [hcoeff] at this
    rw [this]
    simp [residual, cubic, derivative_pow]
  · have := hsum _ (hdeg _ (hdeg _ hM))
    simp only [hcoeff, mul_assoc, ← pow_two] at this
    rw [this]
    simp [residual, cubic, derivative_pow]

theorem top_eq {N j : ℕ} (hj : j ≤ N) :
    cubicWeight (N - j) * (cubicWeight N)⁻¹ * top N j = 1 := by
  rw [cubicWeight, cubicWeight, top, ite_eq_left hj, ← Real.exp_neg, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_zero]
  congr 1
  ring

/-- The kernel representation of the residual together with its moment system. -/
theorem exists_kernel {n : ℕ} {q : Poly} (h : IsOptimal cubicWeight cubic n q) :
    ∃ κ : Fin 3 → ℂ,
      (∀ j ≤ n + 3, (residual cubic q).coeff (n + 3 - j) =
        ((top (n + 3) j / scale (n + 3) : ℝ) : ℂ) *
          ∑ l : Fin 3, κ l * ((node (n + 3) j : ℝ) : ℂ) ^ (l : ℕ)) ∧
      ∀ i : Fin 3, ∑ l : Fin 3, ((moment (n + 3) (i + l) : ℝ) : ℂ) * κ l =
        ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ (i : ℕ) := by
  set N := n + 3 with hN
  set r := residual cubic q with hr
  have hω (k : ℕ) : 0 < cubicWeight k := Real.exp_pos _
  have hrec {j : ℕ} (hj : j ≤ n) := h.recurrence (fun k => (hω k).le) hj
  simp only [natDegree_cubic, Finset.sum_range_succ, Finset.sum_range_zero, cubic_coeff.1,
    cubic_coeff.2.1, cubic_coeff.2.2.1, cubic_coeff.2.2.2, zero_add, map_neg, map_one,
    Complex.conj_ofNat, add_zero] at hrec
  obtain ⟨A, B, C, hd⟩ := quadratic_of_third_difference
    (fun j => (cubicWeight (N - j) : ℂ) * r.coeff (N - j)) n (fun j hj => by
      have e := hrec (show n - j ≤ n by omega)
      rw [show n - j = N - (j + 3) by omega, show N - (j + 3) + 1 = N - (j + 2) by omega,
        show N - (j + 3) + 2 = N - (j + 1) by omega, show N - (j + 3) + 3 = N - j by omega] at e
      rw [← hr] at e
      linear_combination e)
  have hL : ((scale N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_pos (by omega)).ne'
  have hWN : ((cubicWeight N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω N).ne'
  let κ : Fin 3 → ℂ := ![(scale N : ℂ) * (cubicWeight N : ℂ)⁻¹ * A,
    (scale N : ℂ) ^ 2 * (cubicWeight N : ℂ)⁻¹ * B, (scale N : ℂ) ^ 3 * (cubicWeight N : ℂ)⁻¹ * C]
  have hκ (j : ℕ) (hj : j ≤ N) : r.coeff (N - j) =
      ((top N j / scale N : ℝ) : ℂ) * ∑ l : Fin 3, κ l * ((node N j : ℝ) : ℂ) ^ (l : ℕ) := by
    have ht : ((cubicWeight (N - j) : ℝ) : ℂ) * ((cubicWeight N : ℝ) : ℂ)⁻¹ *
        ((top N j : ℝ) : ℂ) = 1 := by
      exact_mod_cast congrArg Complex.ofReal (top_eq hj)
    have e : ∑ l : Fin 3, κ l * ((node N j : ℝ) : ℂ) ^ (l : ℕ) =
        (scale N : ℂ) * (cubicWeight N : ℂ)⁻¹ * ((cubicWeight (N - j) : ℂ) * r.coeff (N - j)) := by
      rw [hd j (by omega)]
      simp only [κ, Fin.sum_univ_three, node]
      simp
      field_simp
    rw [e]
    push_cast
    field_simp
    linear_combination (-(cubicWeight N : ℂ) * r.coeff (N - j)) * ht +
      (top N j : ℂ) * (cubicWeight (N - j) : ℂ) * r.coeff (N - j) * (inv_mul_cancel₀ hWN)
  refine ⟨κ, hκ, fun i => ?_⟩
  have hreflect (Q : ℕ → ℂ) : ∑ j ∈ Finset.range (N + 1), r.coeff (N - j) * Q j =
      ∑ k ∈ Finset.range (N + 1), r.coeff k * Q (N - k) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [show N + 1 - 1 - k = N - k by omega, show N - (N - k) = k by omega]
  have hdeg : r.natDegree ≤ N := by
    have := natDegree_residual_le cubic q n h.1
    rwa [natDegree_cubic] at this
  obtain ⟨m0, m1, m2⟩ := power_moments q N hdeg
  have hlhs : ∑ l : Fin 3, ((moment N (i + l) : ℝ) : ℂ) * κ l =
      ∑ j ∈ Finset.range (N + 1), r.coeff (N - j) * ((node N j : ℝ) : ℂ) ^ (i : ℕ) := by
    simp only [moment, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hκ j (by have := Finset.mem_range.mp hj; omega), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [hlhs, hreflect (fun j => ((node N j : ℝ) : ℂ) ^ (i : ℕ))]
  have hnode (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
      ((node N (N - k) : ℝ) : ℂ) = ((N : ℂ) - k) * ((scale N : ℝ) : ℂ)⁻¹ := by
    rw [node, Nat.cast_sub (by have := Finset.mem_range.mp hk; omega)]
    push_cast
    rw [div_eq_mul_inv]
  have hU : ((node N N : ℝ) : ℂ) = (N : ℂ) * ((scale N : ℝ) : ℂ)⁻¹ := by
    rw [node]
    push_cast
    rw [div_eq_mul_inv]
  rw [hU]
  fin_cases i
  · simpa using m0
  · rw [Finset.sum_congr rfl fun k hk => by rw [hnode k hk]]
    have e : ∑ k ∈ Finset.range (N + 1), r.coeff k * (((N : ℂ) - k) * (scale N : ℂ)⁻¹) ^ 1 =
        (N : ℂ) * (scale N : ℂ)⁻¹ * ∑ k ∈ Finset.range (N + 1), r.coeff k -
          (scale N : ℂ)⁻¹ * ∑ k ∈ Finset.range (N + 1), r.coeff k * k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine e.trans ?_
    rw [m0, m1]
    simp
  · rw [Finset.sum_congr rfl fun k hk => by rw [hnode k hk]]
    have e : ∑ k ∈ Finset.range (N + 1), r.coeff k * (((N : ℂ) - k) * (scale N : ℂ)⁻¹) ^ 2 =
        ((N : ℂ) * (scale N : ℂ)⁻¹) ^ 2 * ∑ k ∈ Finset.range (N + 1), r.coeff k -
          2 * N * (scale N : ℂ)⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1), r.coeff k * k +
          (scale N : ℂ)⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1), r.coeff k * (k : ℂ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine e.trans ?_
    rw [m0, m1, m2]
    simp

/-- The signed endpoint value is the alternating sum of the kernel representation. -/
theorem endpoint_eq {N : ℕ} {r : Poly} (hr : r.natDegree ≤ N) (κ : Fin 3 → ℂ)
    (h : ∀ j ≤ N, r.coeff (N - j) = ((top N j / scale N : ℝ) : ℂ) *
      ∑ l : Fin 3, κ l * ((node N j : ℝ) : ℂ) ^ (l : ℕ)) :
    (-1 : ℂ) ^ N * r.eval (-1) =
      (scale N : ℂ)⁻¹ * ∑ l : Fin 3, κ l * ((altMoment N l : ℝ) : ℂ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), ← Finset.sum_range_reflect, Finset.mul_sum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      (-1 : ℂ) ^ N * (r.coeff (N + 1 - 1 - j) * (-1) ^ (N + 1 - 1 - j)) =
        ∑ l : Fin 3, (scale N : ℂ)⁻¹ * (κ l *
          ((-1) ^ j * ((top N j : ℂ) * (node N j : ℂ) ^ (l : ℕ)))) := by
    have hj' : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hs : (-1 : ℂ) ^ N * (-1) ^ (N - j) = (-1) ^ j := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [show N + 1 - 1 - j = N - j by omega, mul_left_comm, hs, h j hj', Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [altMoment]
  push_cast
  simp only [Finset.mul_sum]

end OptimalApproximantsOq6MultipleZeros.CA02Proof
