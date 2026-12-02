/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Scale
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The second-order expansion of the inverse Gram matrix

With `ε = U⁻² + L⁻¹` and `δ = U⁻¹ + L⁻¹`: if `A = G − (β/(2U)) G⁺ + E` with every entry of `E`
of order `ε`, and `G` is invertible, then `A` is invertible for large `N`, its inverse is
bounded, and

  `A⁻¹ = G⁻¹ + (β/(2U)) G⁻¹ G⁺ G⁻¹ + O(ε)`

entrywise. The proof uses the exact identity
`A⁻¹ − G⁻¹ − G⁻¹ D G⁻¹ = A⁻¹ D G⁻¹ D G⁻¹` with `D = G − A`, and `δ² = O(ε)`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology Matrix

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

variable {α : ℝ}

/-- `ε = U⁻² + L⁻¹`. -/
noncomputable def errEps (α : ℝ) (N : ℕ) : ℝ := (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹

/-- `δ = U⁻¹ + L⁻¹`. -/
noncomputable def errDel (α : ℝ) (N : ℕ) : ℝ := (scaleU α N)⁻¹ + (scaleL α N)⁻¹

/-! ## Scalar facts -/

section Scalar

variable (hα : 0 < α) (hα' : α < 1)
include hα

theorem eventually_one_le_scaleU : ∀ᶠ N : ℕ in atTop, 1 ≤ scaleU α N :=
  (tendsto_scaleU hα).eventually_ge_atTop 1

theorem tendsto_inv_scaleU : Tendsto (fun N : ℕ => (scaleU α N)⁻¹) atTop (𝓝 0) :=
  (tendsto_scaleU hα).inv_tendsto_atTop

include hα'

theorem tendsto_inv_scaleL : Tendsto (fun N : ℕ => (scaleL α N)⁻¹) atTop (𝓝 0) :=
  (tendsto_scaleL hα hα').inv_tendsto_atTop

theorem tendsto_errDel : Tendsto (errDel α) atTop (𝓝 0) := by
  have := (tendsto_inv_scaleU hα).add (tendsto_inv_scaleL hα hα')
  rw [add_zero] at this
  exact this

/-- For `N ≥ 1` with `U ≥ 1` (eventually): `0 ≤ U⁻² ≤ U⁻¹ ≤ 1`, `0 < L⁻¹ ≤ 1`. -/
theorem eventually_scale_bounds : ∀ᶠ N : ℕ in atTop,
    1 ≤ N ∧ 1 ≤ scaleU α N ∧ 1 ≤ scaleL α N := by
  filter_upwards [eventually_ge_atTop 1, eventually_one_le_scaleU hα] with N hN hU
  exact ⟨hN, hU, one_le_scaleL hα hα' hN⟩

theorem inv_sq_isBigO_errEps : (fun N : ℕ => (scaleU α N ^ 2)⁻¹) =O[atTop] errEps α := by
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_scale_bounds hα hα'] with N ⟨_, hU, hL⟩
  have h1 : 0 ≤ (scaleU α N ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ (scaleL α N)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [Real.norm_of_nonneg h1, errEps, Real.norm_of_nonneg (by linarith)]
  linarith

theorem inv_scaleL_isBigO_errEps : (fun N : ℕ => (scaleL α N)⁻¹) =O[atTop] errEps α := by
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_scale_bounds hα hα'] with N ⟨_, hU, hL⟩
  have h1 : 0 ≤ (scaleU α N ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ (scaleL α N)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [Real.norm_of_nonneg h2, errEps, Real.norm_of_nonneg (by linarith)]
  linarith

theorem inv_scaleU_isBigO_errDel : (fun N : ℕ => (scaleU α N)⁻¹) =O[atTop] errDel α := by
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_scale_bounds hα hα'] with N ⟨_, hU, hL⟩
  have h1 : 0 ≤ (scaleU α N)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : 0 ≤ (scaleL α N)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [Real.norm_of_nonneg h1, errDel, Real.norm_of_nonneg (by linarith)]
  linarith

theorem errEps_isBigO_errDel : errEps α =O[atTop] errDel α := by
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_scale_bounds hα hα'] with N ⟨_, hU, hL⟩
  have hU0 : 0 < scaleU α N := by linarith
  have h1 : (scaleU α N ^ 2)⁻¹ ≤ (scaleU α N)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hU0]
    nlinarith
  have h2 : 0 ≤ (scaleL α N)⁻¹ := inv_nonneg.mpr (by linarith)
  have h3 : 0 ≤ (scaleU α N ^ 2)⁻¹ := by positivity
  rw [errEps, errDel, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  linarith

theorem errDel_sq_isBigO_errEps : (fun N : ℕ => errDel α N * errDel α N) =O[atTop] errEps α := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_scale_bounds hα hα'] with N ⟨_, hU, hL⟩
  set u := (scaleU α N)⁻¹
  set v := (scaleL α N)⁻¹
  have hu0 : 0 ≤ u := inv_nonneg.mpr (by linarith)
  have hv0 : 0 ≤ v := inv_nonneg.mpr (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hU
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ hL
  have hsq : (scaleU α N ^ 2)⁻¹ = u * u := by rw [sq, mul_inv]
  rw [errDel, errEps, hsq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv1 hu0, mul_le_mul_of_nonneg_left hv1 hv0]

/-- `e^(−U/3) = O(U⁻²)`, hence `O(ε)`. -/
theorem exp_isBigO_errEps :
    (fun N : ℕ => Real.exp (-(scaleU α N / 3))) =O[atTop] errEps α := by
  refine IsBigO.trans ?_ (inv_sq_isBigO_errEps hα hα')
  have ht : Tendsto (fun N : ℕ => (scaleU α N / 3) ^ 2 * Real.exp (-(scaleU α N / 3))) atTop
      (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_scaleU hα).atTop_div_const (by norm_num))
  refine IsBigO.of_bound 9 ?_
  filter_upwards [ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_one_le_scaleU hα] with N h hU
  have hU0 : 0 < scaleU α N := by linarith
  have he : 0 < Real.exp (-(scaleU α N / 3)) := Real.exp_pos _
  rw [Real.norm_of_nonneg he.le, Real.norm_of_nonneg (by positivity)]
  have : Real.exp (-(scaleU α N / 3)) * scaleU α N ^ 2 ≤ 9 := by nlinarith
  rw [le_mul_inv_iff₀ (by positivity)]
  linarith

end Scalar

/-! ## Entrywise asymptotics of matrices -/

section Matrix

variable {k : ℕ}

theorem isBigO_matrix_mul {X Y : ℕ → Matrix (Fin k) (Fin k) ℝ} {f g : ℕ → ℝ}
    (hX : ∀ i j, (fun N => X N i j) =O[atTop] f) (hY : ∀ i j, (fun N => Y N i j) =O[atTop] g)
    (i j : Fin k) : (fun N => (X N * Y N) i j) =O[atTop] (fun N => f N * g N) := by
  simp only [Matrix.mul_apply]
  exact IsBigO.fun_sum fun l _ => (hX i l).mul (hY l j)

theorem isBigO_matrix_const (C : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    (fun _ : ℕ => C i j) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
  isBigO_const_one _ _ _

/-- The exact second-order resolvent identity. -/
theorem inv_sub_inv_sub (A G : Matrix (Fin k) (Fin k) ℝ) (hA : IsUnit A.det)
    (hG : IsUnit G.det) :
    A⁻¹ - G⁻¹ - G⁻¹ * (G - A) * G⁻¹ = A⁻¹ * (G - A) * G⁻¹ * (G - A) * G⁻¹ := by
  have h1 : A⁻¹ * (G - A) * G⁻¹ = A⁻¹ - G⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  rw [h1, Matrix.sub_mul, Matrix.sub_mul, h1]

/-- Convergence of the inverse at an invertible limit. -/
theorem tendsto_inv_of_tendsto {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hA : Tendsto A atTop (𝓝 G)) (hG : IsUnit G.det) :
    Tendsto (fun N => (A N)⁻¹) atTop (𝓝 G⁻¹) ∧ ∀ᶠ N in atTop, IsUnit (A N).det := by
  have hdet : Tendsto (fun N => (A N).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp hA
  have hadj : Tendsto (fun N => (A N).adjugate) atTop (𝓝 G.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto G).comp hA
  have hG0 : G.det ≠ 0 := hG.ne_zero
  refine ⟨?_, ?_⟩
  · simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv₀ hG0).smul hadj
  · filter_upwards [hdet.eventually_ne hG0] with N hN
    exact isUnit_iff_ne_zero.mpr hN

end Matrix

end OptimalApproximantsOq6MultipleZeros.ThmBProof
