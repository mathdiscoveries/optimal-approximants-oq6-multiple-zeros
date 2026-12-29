/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The limiting Gram matrix for the cubic

For degree at most two, the moment matrix of `e^{-x} dx` on `[0, ∞)` is
`G = ((i + l)!)` with `i, l ≤ 2`, and that of `x^2 e^{-x} dx` is
`G⁺ = ((i + l + 2)!)`. This file proves the exact rational facts used in the
leading-order assembly of the cubic endpoint asymptotic:

* `det G = 4`;
* `G⁻¹ = [[3, -3, 1/2], [-3, 5, -1], [1/2, -1, 1/4]]`;
* `(G⁻¹ G⁺ G⁻¹)₀₂ = 12`.

The statements hold over every field of characteristic zero, so they cover both
`ℚ` and `ℝ`.
-/

@[expose] public noncomputable section

open Matrix

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

variable {K : Type*} [Field K]

/-- The moment matrix `((i + l)!)` of `e^{-x} dx` in the monomials of degree at most two. -/
def gram : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i l => ((i.val + l.val).factorial : K)

/-- The moment matrix `((i + l + 2)!)` of `x^2 e^{-x} dx`. -/
def gramShift : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i l => ((i.val + l.val + 2).factorial : K)

/-- The claimed inverse of `gram`. -/
def gramInv : Matrix (Fin 3) (Fin 3) K := !![3, -3, 1 / 2; -3, 5, -1; 1 / 2, -1, 1 / 4]

theorem gram_eq : (gram : Matrix (Fin 3) (Fin 3) K) = !![1, 1, 2; 1, 2, 6; 2, 6, 24] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [gram, Nat.factorial]

theorem gramShift_eq :
    (gramShift : Matrix (Fin 3) (Fin 3) K) = !![2, 6, 24; 6, 24, 120; 24, 120, 720] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [gramShift, Nat.factorial] <;> norm_num

theorem gram_det [CharZero K] : (gram : Matrix (Fin 3) (Fin 3) K).det = 4 := by
  rw [gram_eq, det_fin_three]
  simp
  norm_num

theorem gram_mul_gramInv [CharZero K] : (gram : Matrix (Fin 3) (Fin 3) K) * gramInv = 1 := by
  rw [gram_eq]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [gramInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem gramInv_mul_gram [CharZero K] : (gramInv : Matrix (Fin 3) (Fin 3) K) * gram = 1 := by
  rw [gram_eq]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [gramInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The first identity in Lemma 24 gives the inverse of the limiting Gram matrix for `s = 2`. -/
theorem gram_inv [CharZero K] : (gram : Matrix (Fin 3) (Fin 3) K)⁻¹ = gramInv :=
  inv_eq_right_inv gram_mul_gramInv

/-- The last column of `G⁻¹`, which is `G⁻¹ (0, 0, 1)`. -/
theorem gramInv_col_two :
    (gramInv : Matrix (Fin 3) (Fin 3) K) 0 2 = 1 / 2 ∧ (gramInv : Matrix (Fin 3) (Fin 3) K) 1 2 = -1 ∧
      (gramInv : Matrix (Fin 3) (Fin 3) K) 2 2 = 1 / 4 := by
  simp [gramInv]

/-- The second identity in Lemma 24 uses the explicit inverse `gramInv` for `s = 2`. -/
theorem gramInv_gramShift_gramInv_zero_two [CharZero K] :
    (gramInv * gramShift * gramInv : Matrix (Fin 3) (Fin 3) K) 0 2 = 12 := by
  rw [gramShift_eq]
  simp [gramInv, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- The same entry, stated with the matrix inverse of `gram`. -/
theorem gram_inv_gramShift_gram_inv_zero_two [CharZero K] :
    (gram⁻¹ * gramShift * gram⁻¹ : Matrix (Fin 3) (Fin 3) K) 0 2 = 12 := by
  rw [gram_inv]
  exact gramInv_gramShift_gramInv_zero_two

end OptimalApproximantsOq6MultipleZeros.CA02Proof
