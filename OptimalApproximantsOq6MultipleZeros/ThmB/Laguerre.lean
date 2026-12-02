/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import OptimalApproximantsOq6MultipleZeros.CA02.StepLimit

/-!
# The Laguerre entries of the factorial Hankel matrix

`G = ((i + l)!)` and `G⁺ = ((i + l + 2)!)`, for `0 ≤ i, l ≤ s`, are the moment matrices of
`e^{-x} dx` and `x^2 e^{-x} dx` on `[0, ∞)`. This file proves, for every `s`:

* the entries of `factorialHankel s c` are the moments `∫₀^∞ x^(i+l+c) e^{-x} dx`;
* `G` is invertible, with the explicit factorization `G = A Aᵀ`, `A = (i! C(i,k))` lower
  triangular, whose inverse is `B = ((-1)^(i+k) C(i,k) / k!)`, so `G⁻¹ = Bᵀ B`;
* the first column `(G⁻¹)_{i0} = C(s+1, s-i) (-1)^i / i!` and the last column
  `(G⁻¹)_{is} = ((-1)^s / s!) C(s,i) (-1)^i / i!` (the coefficients of `(-1)^s L_s / s!`);
* `∑_b (t+b)! (G⁻¹)_{bs} = t! C(t,s) / s!` for every `t`;
* the entries `(G⁻¹)_{0s} = (-1)^s / s!`, `(G⁻¹)_{0,s-1} = (-1)^(s-1) (s+1) / (s-1)!` and
  `(G⁻¹ G⁺ G⁻¹)_{0s} = (-1)^s (s+1)(3s+2) / s!`;
* the case `s = 2` in closed form.

The two binomial identities behind the factorization are Vandermonde's
(`Nat.add_choose_eq`) and the inversion `∑_k (-1)^(i-k) C(i,k) C(k,j) = δ_{ij}`, read off the
forward differences of `x ↦ C(x, j)` (`fwdDiff_iter_choose_zero`).
-/

public section

open Finset Matrix

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-! ### Binomial identities -/

/-- Vandermonde: `∑_{k < N} C(i,k) C(l,k) = C(i+l, l)` once `l < N`. -/
theorem sum_range_choose_mul_choose {i l N : ℕ} (hl : l < N) :
    ∑ k ∈ range N, i.choose k * l.choose k = (i + l).choose l := by
  calc ∑ k ∈ range N, i.choose k * l.choose k
      = ∑ k ∈ range (l + 1), i.choose k * l.choose k := by
        refine (sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
        rw [mem_range, not_lt] at hk
        rw [Nat.choose_eq_zero_of_lt (n := l) (k := k) (by omega), mul_zero]
    _ = ∑ k ∈ range (l + 1), i.choose k * l.choose (l - k) := by
        refine sum_congr rfl fun k hk => ?_
        rw [Nat.choose_symm (by rw [mem_range] at hk; omega)]
    _ = (i + l).choose l := by
        rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `(t + b)! = ∑_{k < N} (t! C(t,k)) (b! C(b,k))` once `b < N`. -/
theorem factorial_add_eq_sum {t b N : ℕ} (hb : b < N) :
    ((t + b).factorial : ℝ) =
      ∑ k ∈ range N,
        ((t.factorial : ℝ) * t.choose k) * ((b.factorial : ℝ) * b.choose k) := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial t b, ← sum_range_choose_mul_choose hb]
  push_cast
  rw [sum_mul, sum_mul]
  exact sum_congr rfl fun k _ => by ring

/-- Binomial inversion: `∑_{k < N} (-1)^(i+k) C(i,k) C(k,j) = δ_{ij}` once `i < N`. -/
theorem sum_range_neg_one_pow_choose_mul_choose {i j N : ℕ} (hi : i < N) :
    ∑ k ∈ range N, (-1 : ℝ) ^ (i + k) * i.choose k * k.choose j = if i = j then 1 else 0 := by
  have h := fwdDiff_iter_choose_zero (R := ℝ) j i
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← h]
  calc ∑ k ∈ range N, (-1 : ℝ) ^ (i + k) * i.choose k * k.choose j
      = ∑ k ∈ range (i + 1), (-1 : ℝ) ^ (i + k) * i.choose k * k.choose j := by
        refine (sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
        rw [mem_range, not_lt] at hk
        rw [Nat.choose_eq_zero_of_lt (n := i) (k := k) (by omega), Nat.cast_zero, mul_zero,
          zero_mul]
    _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        simp only [zero_add, smul_eq_mul, mul_one, zsmul_eq_mul]
        push_cast
        rw [show i + k = (i - k) + 2 * k by omega, pow_add, pow_mul]
        norm_num

/-- Hockey stick: `∑_{k < n} C(k, i) = C(n, i+1)`. -/
theorem sum_range_choose_left (n i : ℕ) : ∑ k ∈ range n, k.choose i = n.choose (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

/-! ### The factorization `G = A Aᵀ` and the inverse `Bᵀ B` -/

/-- `A = (i! C(i,k))`, lower triangular. -/
private noncomputable def lowerA (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i k => (i.val.factorial : ℝ) * i.val.choose k.val

/-- `B = ((-1)^(i+k) C(i,k) / k!)`, the inverse of `A`. -/
private noncomputable def lowerB (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i k => (-1 : ℝ) ^ (i.val + k.val) * i.val.choose k.val / k.val.factorial

private theorem lowerB_mul_lowerA (s : ℕ) : lowerB s * lowerA s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin (s + 1)) : lowerB s i k * lowerA s k j =
      (-1 : ℝ) ^ (i.val + k.val) * i.val.choose k.val * k.val.choose j.val := by
    have : (k.val.factorial : ℝ) ≠ 0 := by positivity
    simp only [lowerB, lowerA, Matrix.of_apply]
    field_simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (-1 : ℝ) ^ (i.val + k) * i.val.choose k * k.choose j.val) (s + 1),
    sum_range_neg_one_pow_choose_mul_choose i.isLt]
  simp [Fin.ext_iff]

private theorem lowerA_mul_lowerB (s : ℕ) : lowerA s * lowerB s = 1 :=
  mul_eq_one_comm.1 (lowerB_mul_lowerA s)

private theorem factorialHankel_eq_mul (s : ℕ) :
    factorialHankel s 0 = lowerA s * (lowerA s)ᵀ := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [factorialHankel, lowerA, Matrix.of_apply, Matrix.transpose_apply, add_zero]
  rw [factorial_add_eq_sum l.isLt]
  exact (Fin.sum_univ_eq_sum_range (fun k => ((i.val.factorial : ℝ) * i.val.choose k) *
    ((l.val.factorial : ℝ) * l.val.choose k)) (s + 1)).symm

private theorem factorialHankel_mul_inv (s : ℕ) :
    factorialHankel s 0 * ((lowerB s)ᵀ * lowerB s) = 1 := by
  rw [factorialHankel_eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lowerA s)ᵀ,
    ← Matrix.transpose_mul, lowerB_mul_lowerA, Matrix.transpose_one, Matrix.one_mul,
    lowerA_mul_lowerB]

private theorem factorialHankel_inv_eq (s : ℕ) :
    (factorialHankel s 0)⁻¹ = (lowerB s)ᵀ * lowerB s :=
  Matrix.inv_eq_right_inv (factorialHankel_mul_inv s)

private theorem factorialHankel_inv_apply (s : ℕ) (i j : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ i j = ∑ k, lowerB s k i * lowerB s k j := by
  rw [factorialHankel_inv_eq, Matrix.mul_apply]
  rfl

/-! ### Public facts about `G` and `G⁻¹` -/

/-- `factorialHankel s c` is symmetric. -/
theorem factorialHankel_transpose (s c : ℕ) : (factorialHankel s c)ᵀ = factorialHankel s c := by
  ext i l
  simp only [factorialHankel, Matrix.transpose_apply, Matrix.of_apply, add_comm l.val i.val]

/-- `G = ((i + l)!)` is invertible. -/
theorem factorialHankel_isUnit_det (s : ℕ) : IsUnit (factorialHankel s 0).det :=
  Matrix.isUnit_det_of_right_inverse (factorialHankel_mul_inv s)

/-- `G⁻¹` is symmetric. -/
theorem factorialHankel_inv_transpose (s : ℕ) :
    ((factorialHankel s 0)⁻¹)ᵀ = (factorialHankel s 0)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, factorialHankel_transpose]

/-- `(G⁻¹)_{ij} = (G⁻¹)_{ji}`. -/
theorem factorialHankel_inv_comm (s : ℕ) (i j : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ i j = (factorialHankel s 0)⁻¹ j i := by
  rw [← Matrix.transpose_apply ((factorialHankel s 0)⁻¹) j i, factorialHankel_inv_transpose]

/-- The last column of `G⁻¹`: `(G⁻¹)_{is} = ((-1)^s / s!) C(s,i) (-1)^i / i!`. -/
theorem factorialHankel_inv_apply_last (s : ℕ) (i : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ i (Fin.last s) =
      (-1) ^ s / (s.factorial : ℝ) *
        ((s.choose i.val : ℝ) * (-1) ^ i.val / (i.val.factorial : ℝ)) := by
  rw [factorialHankel_inv_apply, sum_eq_single (Fin.last s)]
  · simp only [lowerB, Matrix.of_apply, Fin.val_last, Nat.choose_self, Nat.cast_one]
    rw [show s + s = 2 * s by ring, pow_mul, pow_add]
    norm_num
    ring
  · intro k _ hk
    have hks : k.val < s := lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) fun h => hk (Fin.ext h)
    simp [lowerB, Nat.choose_eq_zero_of_lt hks]
  · intro h
    exact absurd (mem_univ _) h

/-- The last row of `G⁻¹`. -/
theorem factorialHankel_inv_last_apply (s : ℕ) (i : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ (Fin.last s) i =
      (-1) ^ s / (s.factorial : ℝ) *
        ((s.choose i.val : ℝ) * (-1) ^ i.val / (i.val.factorial : ℝ)) := by
  rw [factorialHankel_inv_comm, factorialHankel_inv_apply_last]

/-- The first column of `G⁻¹`, in the form `(G⁻¹)_{i0} = (-1)^i C(s+1, i+1) / i!`. -/
theorem factorialHankel_inv_apply_zero_succ (s : ℕ) (i : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ i 0 = (-1) ^ i.val * ((s + 1).choose (i.val + 1) : ℝ) /
      (i.val.factorial : ℝ) := by
  rw [factorialHankel_inv_apply]
  have hterm (k : Fin (s + 1)) : lowerB s k i * lowerB s k 0 =
      (-1) ^ i.val / (i.val.factorial : ℝ) * (k.val.choose i.val : ℝ) := by
    simp only [lowerB, Matrix.of_apply, Fin.val_zero, Nat.choose_zero_right, Nat.factorial_zero,
      Nat.cast_one, add_zero, div_one, mul_one]
    have h : (-1 : ℝ) ^ k.val * (-1) ^ k.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [pow_add]
    linear_combination
      ((-1 : ℝ) ^ i.val / (i.val.factorial : ℝ) * (k.val.choose i.val : ℝ)) * h
  simp_rw [hterm]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => (k.choose i.val : ℝ)) (s + 1)]
  rw [show ∑ k ∈ range (s + 1), (k.choose i.val : ℝ) = ((s + 1).choose (i.val + 1) : ℝ) by
    rw [← sum_range_choose_left]
    push_cast
    rfl]
  ring

/-- The first column of `G⁻¹`: `(G⁻¹)_{i0} = C(s+1, s-i) (-1)^i / i!`. -/
theorem factorialHankel_inv_apply_zero (s : ℕ) (i : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ i 0 =
      ((s + 1).choose (s - i.val) : ℝ) * (-1) ^ i.val / (i.val.factorial : ℝ) := by
  rw [factorialHankel_inv_apply_zero_succ,
    Nat.choose_symm_of_eq_add (show s + 1 = (s - i.val) + (i.val + 1) by omega)]
  ring

/-- The first row of `G⁻¹`: `(G⁻¹)_{0i} = C(s+1, s-i) (-1)^i / i!`. -/
theorem factorialHankel_inv_zero_apply (s : ℕ) (i : Fin (s + 1)) :
    (factorialHankel s 0)⁻¹ 0 i =
      ((s + 1).choose (s - i.val) : ℝ) * (-1) ^ i.val / (i.val.factorial : ℝ) := by
  rw [factorialHankel_inv_comm, factorialHankel_inv_apply_zero]

/-- The moments of the last column: `∑_b (t+b)! (G⁻¹)_{bs} = t! C(t,s) / s!` for every `t`. In
particular it is `δ_{ts}` for `t ≤ s`, `(s+1)^2` at `t = s+1` and `(s+1)^2 (s+2)^2 / 2` at
`t = s+2`. -/
theorem sum_factorial_mul_inv_apply_last (s t : ℕ) :
    ∑ b : Fin (s + 1), ((t + b.val).factorial : ℝ) * (factorialHankel s 0)⁻¹ b (Fin.last s) =
      (t.factorial : ℝ) * (t.choose s : ℝ) / (s.factorial : ℝ) := by
  set w : Fin (s + 1) → ℝ := fun k => (t.factorial : ℝ) * t.choose k.val with hw
  have hrow (b : Fin (s + 1)) : ((t + b.val).factorial : ℝ) = (lowerA s *ᵥ w) b := by
    rw [factorial_add_eq_sum b.isLt, ← Fin.sum_univ_eq_sum_range (fun k => ((t.factorial : ℝ) *
      t.choose k) * ((b.val.factorial : ℝ) * b.val.choose k)) (s + 1)]
    simp only [Matrix.mulVec, dotProduct, lowerA, Matrix.of_apply, hw]
    exact sum_congr rfl fun k _ => by ring
  have hcol (b : Fin (s + 1)) : (factorialHankel s 0)⁻¹ b (Fin.last s) =
      lowerB s (Fin.last s) b / (s.factorial : ℝ) := by
    rw [factorialHankel_inv_apply_last]
    simp only [lowerB, Matrix.of_apply, Fin.val_last, pow_add]
    ring
  have key : (lowerB s *ᵥ (lowerA s *ᵥ w)) (Fin.last s) = w (Fin.last s) := by
    rw [Matrix.mulVec_mulVec, lowerB_mul_lowerA, Matrix.one_mulVec]
  simp_rw [hrow, hcol]
  rw [show ∑ b : Fin (s + 1),
      (lowerA s *ᵥ w) b * (lowerB s (Fin.last s) b / (s.factorial : ℝ)) =
      (lowerB s *ᵥ (lowerA s *ᵥ w)) (Fin.last s) / (s.factorial : ℝ) by
    simp only [Matrix.mulVec, dotProduct, sum_div]
    exact sum_congr rfl fun b _ => by ring]
  rw [key, hw]
  simp

/-! ### The sandwich entry -/

private theorem sandwich_eq_sum (s : ℕ) :
    ((factorialHankel s 0)⁻¹ * factorialHankel s 2 * (factorialHankel s 0)⁻¹) 0 (Fin.last s) =
      ∑ a ∈ range (s + 1), (-1) ^ a * ((s + 1).choose (a + 1) : ℝ) / (a.factorial : ℝ) *
        (((a + 2).factorial : ℝ) * ((a + 2).choose s : ℝ) / (s.factorial : ℝ)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun a => (-1) ^ a * ((s + 1).choose (a + 1) : ℝ) /
    (a.factorial : ℝ) *
      (((a + 2).factorial : ℝ) * ((a + 2).choose s : ℝ) / (s.factorial : ℝ))) (s + 1)]
  refine sum_congr rfl fun a _ => ?_
  rw [factorialHankel_inv_comm, factorialHankel_inv_apply_zero_succ, Matrix.mul_apply,
    ← sum_factorial_mul_inv_apply_last s (a.val + 2)]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp only [factorialHankel, Matrix.of_apply]
  rw [show a.val + b.val + 2 = a.val + 2 + b.val by ring]

private theorem cast_choose_add_two (m : ℕ) :
    ((m + 2).choose m : ℝ) = (m + 2) * (m + 1) / 2 := by
  rw [Nat.choose_symm_add, Nat.cast_choose_two]
  push_cast
  ring

/-! ### The main statements -/

/-- Lemma "Laguerre entries": moments, the corner entries of `G⁻¹`, and the sandwich entry. -/
theorem laguerre_entries' (s : ℕ) :
    (∀ (c : ℕ) (i l : Fin (s + 1)), factorialHankel s c i l =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (i.val + l.val + c) * Real.exp (-x)) ∧
    (factorialHankel s 0)⁻¹ 0 (Fin.last s) = (-1) ^ s / (s.factorial : ℝ) ∧
    (∀ i : Fin (s + 1), i.val + 1 = s →
      (factorialHankel s 0)⁻¹ 0 i = (-1) ^ (s - 1) * ((s : ℝ) + 1) / ((s - 1).factorial : ℝ)) ∧
    ((factorialHankel s 0)⁻¹ * factorialHankel s 2 * (factorialHankel s 0)⁻¹) 0 (Fin.last s) =
      (-1) ^ s * ((s : ℝ) + 1) * (3 * (s : ℝ) + 2) / (s.factorial : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c i l
    simp only [factorialHankel, Matrix.of_apply]
    rw [← CA02Proof.integral_exp_mul_pow]
    congr 1
    funext x
    ring
  · rw [factorialHankel_inv_apply_last]
    simp
  · intro i hi
    rw [factorialHankel_inv_comm, factorialHankel_inv_apply_zero_succ,
      show s - 1 = i.val by omega]
    have hc : ((s + 1).choose (i.val + 1) : ℝ) = (s : ℝ) + 1 := by
      have h := Nat.choose_succ_self_right (i.val + 1)
      rw [show i.val + 1 + 1 = s + 1 by omega] at h
      rw [h]
      push_cast
      ring
    rw [hc]
  · rw [sandwich_eq_sum]
    match s with
    | 0 => norm_num
    | 1 => norm_num [sum_range_succ, Nat.factorial]
    | n + 2 =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ,
        sum_eq_zero fun a ha => by
          rw [mem_range] at ha
          rw [Nat.choose_eq_zero_of_lt (by omega : a + 2 < n + 2)]
          simp]
      have h1 : ((n + 2 + 1).choose (n + 1) : ℝ) = (n + 3) * (n + 2) / 2 := by
        rw [show n + 2 + 1 = n + 1 + 2 by ring, cast_choose_add_two]
        push_cast
        ring
      have h2 : ((n + 2 + 2).choose (n + 2) : ℝ) = (n + 4) * (n + 3) / 2 := by
        rw [cast_choose_add_two]
        push_cast
        ring
      have h3 : (n + 2 + 1).choose (n + 1 + 1) = n + 3 := Nat.choose_succ_self_right (n + 2)
      rw [h1, h2, h3, Nat.choose_self, Nat.choose_self]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      simp only [Nat.factorial, Nat.succ_eq_add_one]
      push_cast
      field_simp
      ring

/-- The case `s = 2`: `G⁻¹` in closed form and `(G⁻¹ G⁺ G⁻¹)₀₂ = 12`. -/
theorem laguerre_two' :
    (factorialHankel 2 0)⁻¹ = !![3, -3, 1 / 2; -3, 5, -1; 1 / 2, -1, 1 / 4] ∧
    ((factorialHankel 2 0)⁻¹ * factorialHankel 2 2 * (factorialHankel 2 0)⁻¹) 0 2 = 12 := by
  refine ⟨Matrix.inv_eq_right_inv ?_, ?_⟩
  · ext i l
    fin_cases i <;> fin_cases l <;>
      simp [factorialHankel, Matrix.mul_apply, Fin.sum_univ_three, Nat.factorial] <;> norm_num
  · have h := (laguerre_entries' 2).2.2.2
    rw [show (Fin.last 2 : Fin 3) = 2 from rfl] at h
    rw [h]
    norm_num [Nat.factorial]

end OptimalApproximantsOq6MultipleZeros.ThmBProof
