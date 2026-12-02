/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Scale
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The top weight ratio to second order

For `0 < α < 1`, `N ≥ 1` and `j ≤ N` put `y = j / N`, `U = α N^α`, `L = N^(1−α)/α`,
`x = j / L = U y` and `ψ = N^α − (N − j)^α`. Concavity of `t ↦ t^α` gives `x ≤ ψ`, so the
reversed weight ratio `b_j = e^(−ψ)` lies in `(0, e^(−x)]`. For `2 j ≤ N` the third-order
Taylor bound for `(1 − y)^α` gives `0 ≤ ψ − x − (1 − α) x² / (2 U) ≤ (8/3) x³ / U²`, and with
it the first- and second-order expansions of `b_j` around `e^(−x)` with explicit errors.
-/

public section

open Set

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

variable {α : ℝ}

/-! ## A third-order Taylor bound for `(1 − y)^α` -/

/-- The gap `1 − (1 − y)^α − α y − α (1 − α) y² / 2`. -/
private noncomputable def gap (α y : ℝ) : ℝ := 1 - (1 - y) ^ α - α * y - α * (1 - α) * y ^ 2 / 2

private theorem hasDerivAt_gap (α : ℝ) {y : ℝ} (hy : y < 1) :
    HasDerivAt (gap α) (α * (1 - y) ^ (α - 1) - α - α * (1 - α) * y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have h2 := h1.rpow_const (p := α) (Or.inl (sub_ne_zero.mpr (ne_of_gt hy)))
  have h3 := ((h2.const_sub 1).fun_sub ((hasDerivAt_id' y).const_mul α)).fun_sub
    (((hasDerivAt_pow 2 y).const_mul (α * (1 - α))).div_const 2)
  refine HasDerivAt.congr_deriv (f := gap α) h3 ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring

/-- `1 + (1 − α) y ≤ (1 − y)^(α − 1) ≤ 1 + (1 − α) y + 2 y²` for `0 ≤ y ≤ 1/2`. -/
private theorem rpow_sub_one_bounds (hα : 0 < α) (hα' : α < 1) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) :
    1 + (1 - α) * y ≤ (1 - y) ^ (α - 1) ∧ (1 - y) ^ (α - 1) ≤ 1 + (1 - α) * y + 2 * y ^ 2 := by
  have hu : 0 < 1 - y := by linarith
  have he : (1 - y) ^ (α - 1) = ((1 - y) ^ (1 - α))⁻¹ := by
    rw [← Real.rpow_neg hu.le, neg_sub]
  have hw := Real.rpow_pos_of_pos hu (1 - α)
  constructor
  · have hb := rpow_one_add_le_one_add_mul_self (s := -y) (by linarith) (p := 1 - α)
      (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at hb
    rw [he, ← one_div, le_div_iff₀ hw]
    have h1 : 0 ≤ 1 + (1 - α) * y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb h1, sq_nonneg ((1 - α) * y)]
  · have hv : (1 - y)⁻¹ * (1 - y) = 1 := inv_mul_cancel₀ hu.ne'
    have hv0 : 0 < (1 - y)⁻¹ := inv_pos.mpr hu
    have hv1 : 1 ≤ (1 - y)⁻¹ := by nlinarith
    have hv2 : (1 - y)⁻¹ ≤ 2 := by nlinarith
    have hb := rpow_one_add_le_one_add_mul_self (s := (1 - y)⁻¹ - 1) (by linarith) (p := 1 - α)
      (by linarith) (by linarith)
    rw [add_sub_cancel, Real.inv_rpow hu.le, ← he] at hb
    have e1 : (1 - y)⁻¹ - 1 = y + (1 - y)⁻¹ * y ^ 2 := by
      field_simp
      ring
    rw [e1] at hb
    have h2 : (1 - α) * (1 - y)⁻¹ ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]

/-- `0 ≤ 1 − (1 − y)^α − α y − α (1 − α) y² / 2 ≤ (8/3) α y³` for `0 ≤ y ≤ 1/2`. -/
private theorem gap_bounds (hα : 0 < α) (hα' : α < 1) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    0 ≤ gap α y ∧ gap α y ≤ 8 / 3 * α * y ^ 3 := by
  have hD : ∀ z ∈ interior (Icc (0 : ℝ) (1 / 2)), 0 < z ∧ z < 1 / 2 := by
    intro z hz
    rw [interior_Icc] at hz
    exact hz
  have hd : ∀ z : ℝ, z ≤ 1 / 2 →
      HasDerivAt (gap α) (α * (1 - z) ^ (α - 1) - α - α * (1 - α) * z) z :=
    fun z hz => hasDerivAt_gap α (by linarith)
  have h0 : gap α 0 = 0 := by simp [gap]
  have hmem : y ∈ Icc (0 : ℝ) (1 / 2) := ⟨hy0, hy⟩
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  constructor
  · have hm : MonotoneOn (gap α) (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
        (fun z hz => (hd z hz.2).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (hD z hz).2.le).hasDerivWithinAt) (fun z hz => ?_)
      obtain ⟨h1, h2⟩ := hD z hz
      have := (rpow_sub_one_bounds hα hα' h1.le h2.le).1
      nlinarith
    have := hm hmem0 hmem hy0
    rwa [h0] at this
  · have hd' : ∀ z : ℝ, z ≤ 1 / 2 → HasDerivAt (fun z => 8 / 3 * α * z ^ 3 - gap α z)
        (8 * α * z ^ 2 - (α * (1 - z) ^ (α - 1) - α - α * (1 - α) * z)) z := by
      intro z hz
      have := ((hasDerivAt_pow 3 z).const_mul (8 / 3 * α)).fun_sub (hd z hz)
      refine HasDerivAt.congr_deriv this ?_
      rw [show (3 : ℕ) - 1 = 2 from rfl]
      push_cast
      ring
    have hm : MonotoneOn (fun z => 8 / 3 * α * z ^ 3 - gap α z) (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
        (fun z hz => (hd' z hz.2).continuousAt.continuousWithinAt)
        (fun z hz => (hd' z (hD z hz).2.le).hasDerivWithinAt) (fun z hz => ?_)
      obtain ⟨h1, h2⟩ := hD z hz
      have := (rpow_sub_one_bounds hα hα' h1.le h2.le).2
      nlinarith
    have := hm hmem0 hmem hy0
    norm_num [h0] at this
    linarith

/-! ## Scaled coordinates -/

theorem topNode_nonneg (hα : 0 < α) (N j : ℕ) : 0 ≤ topNode α N j :=
  div_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hα.le)

/-- `x_j = U · (j / N)`. -/
theorem topNode_eq (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    topNode α N j = scaleU α N * ((j : ℝ) / N) := by
  have hL := (scaleL_pos hα hN).ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [topNode, scaleU_eq_div hα hN]
  field_simp

/-- `x_N = U`. -/
theorem topNode_self (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) : topNode α N N = scaleU α N := by
  rw [topNode, scaleU_eq_div hα hN]

/-- `2 j > N` exactly when `x_j > U / 2`. -/
theorem half_lt_topNode_iff (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    scaleU α N / 2 < topNode α N j ↔ N < 2 * j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [topNode_eq hα hN, ← mul_one_div (scaleU α N) 2, mul_lt_mul_iff_right₀ (scaleU_pos hα hN),
    lt_div_iff₀ hN']
  constructor
  · intro h
    have : (N : ℝ) < 2 * j := by linarith
    exact_mod_cast this
  · intro h
    have : (N : ℝ) < 2 * j := by exact_mod_cast h
    linarith

/-- `ψ(j) = N^α (1 − (1 − j / N)^α)`. -/
theorem topExponent_eq {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    topExponent α N j = (N : ℝ) ^ α * (1 - (1 - (j : ℝ) / N) ^ α) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : 0 ≤ 1 - (j : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN']
    exact_mod_cast hj
  have he : (N : ℝ) - j = N * (1 - (j : ℝ) / N) := by
    field_simp
  rw [topExponent, he, Real.mul_rpow hN'.le hy]
  ring

/-! ## First order: `x ≤ ψ` -/

/-- `ω_N / ω_(N−j) = b_j`. -/
theorem stretchedWeight_div {N j : ℕ} (hj : j ≤ N) :
    stretchedWeight α N / stretchedWeight α (N - j) = topRatio α N j := by
  rw [stretchedWeight, stretchedWeight, topRatio, topExponent, ← Real.exp_sub, Nat.cast_sub hj]
  congr 1
  ring

theorem topNode_le_topExponent (hα : 0 < α) (hα' : α < 1) {N j : ℕ} (hN : 1 ≤ N)
    (hj : j ≤ N) : topNode α N j ≤ topExponent α N j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : (j : ℝ) / N ≤ 1 := by
    rw [div_le_one hN']
    exact_mod_cast hj
  have hb := rpow_one_add_le_one_add_mul_self (s := -((j : ℝ) / N)) (by linarith) hα.le hα'.le
  rw [← sub_eq_add_neg] at hb
  rw [topNode_eq hα hN, topExponent_eq hN hj, scaleU]
  have hP := natCast_rpow_pos hN α
  nlinarith [mul_le_mul_of_nonneg_left hb hP.le]

theorem topRatio_pos (α : ℝ) (N j : ℕ) : 0 < topRatio α N j := Real.exp_pos _

/-- `b_j ≤ e^(−x_j)` for `j ≤ N`. -/
theorem topRatio_le_exp_neg (hα : 0 < α) (hα' : α < 1) {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    topRatio α N j ≤ Real.exp (-topNode α N j) :=
  Real.exp_le_exp.mpr (neg_le_neg (topNode_le_topExponent hα hα' hN hj))

/-! ## Second order for `2 j ≤ N` -/

private theorem second_order_eq (hα : 0 < α) {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    topExponent α N j - topNode α N j - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) =
      (N : ℝ) ^ α * gap α ((j : ℝ) / N) := by
  have hP := (natCast_rpow_pos hN α).ne'
  have hα0 := hα.ne'
  rw [topNode_eq hα hN, topExponent_eq hN hj, scaleU, gap]
  field_simp

/-- `0 ≤ ψ − x − (1 − α) x² / (2 U) ≤ (8/3) x³ / U²` for `2 j ≤ N`. -/
theorem topExponent_second_order (hα : 0 < α) (hα' : α < 1) {N j : ℕ} (hN : 1 ≤ N)
    (hj : 2 * j ≤ N) :
    0 ≤ topExponent α N j - topNode α N j -
        (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ∧
      topExponent α N j - topNode α N j - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ≤
        8 / 3 * topNode α N j ^ 3 / scaleU α N ^ 2 := by
  have hjN : j ≤ N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy0 : 0 ≤ (j : ℝ) / N := by positivity
  have hy : (j : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    have : (2 : ℝ) * j ≤ N := by exact_mod_cast hj
    linarith
  obtain ⟨g0, g1⟩ := gap_bounds hα hα' hy0 hy
  have hP := natCast_rpow_pos hN α
  rw [second_order_eq hα hN hjN]
  refine ⟨mul_nonneg hP.le g0, ?_⟩
  have e : 8 / 3 * topNode α N j ^ 3 / scaleU α N ^ 2 =
      (N : ℝ) ^ α * (8 / 3 * α * ((j : ℝ) / N) ^ 3) := by
    have hα0 := hα.ne'
    have hP0 := hP.ne'
    rw [topNode_eq hα hN, scaleU]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left g1 hP.le

/-- `e^(−t) ≤ 1 − t + t² / 2` for `t ≥ 0`. -/
private theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg ht
  have hp := Real.exp_pos (-t)
  have hQ : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have h1 : Real.exp (-t) * (1 + t + t ^ 2 / 2) ≤ 1 := by
    calc
      _ ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_left hq hp.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : 1 ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by
    have e : (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) = 1 + (t ^ 2) ^ 2 / 4 := by ring
    rw [e]
    have := sq_nonneg (t ^ 2)
    linarith
  exact le_of_mul_le_mul_right (h1.trans h2) hQ

/-- The expansions of `e^(−(x + t))` around `e^(−x)`, given the second-order bounds on `t`. -/
private theorem exp_expansion {x U t β : ℝ} (hU : 0 < U) (hx0 : 0 ≤ x) (hxU : x ≤ U / 2)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (h1 : 0 ≤ t - β * x ^ 2 / (2 * U))
    (h2 : t - β * x ^ 2 / (2 * U) ≤ 8 / 3 * x ^ 3 / U ^ 2) :
    |Real.exp (-(x + t)) - Real.exp (-x)| ≤ 2 * Real.exp (-x) * x ^ 2 / U ∧
      |Real.exp (-(x + t)) - Real.exp (-x) * (1 - β * x ^ 2 / (2 * U))| ≤
        Real.exp (-x) * (8 / 3 * x ^ 3 + 2 * x ^ 4) / U ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = x ^ 2 / U := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = x / U := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hU]; linarith
  have hU0 := hU.ne'
  have hA : β * x ^ 2 / (2 * U) = β * s / 2 := by rw [hs]; field_simp
  have hB : 8 / 3 * x ^ 3 / U ^ 2 = 8 / 3 * r * s := by rw [hs, hr]; field_simp
  rw [hA] at h1
  rw [hA, hB] at h2
  have ht0 : 0 ≤ t := by nlinarith
  have ht : t ≤ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right hr1 hs0]
  have he : Real.exp (-(x + t)) = Real.exp (-x) * Real.exp (-t) := by
    rw [neg_add, Real.exp_add]
  have hex := Real.exp_pos (-x)
  have hlo := Real.add_one_le_exp (-t)
  have hup := exp_neg_le_quadratic ht0
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [he, hA]
  constructor
  · have e1 : 2 * Real.exp (-x) * x ^ 2 / U = Real.exp (-x) * (2 * s) := by
      rw [hs]
      ring
    have e2 : Real.exp (-x) * Real.exp (-t) - Real.exp (-x) =
        Real.exp (-x) * (Real.exp (-t) - 1) := by ring
    rw [e1, e2, abs_mul, abs_of_pos hex]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hex.le <;> linarith
  · have e1 : Real.exp (-x) * (8 / 3 * x ^ 3 + 2 * x ^ 4) / U ^ 2 =
        Real.exp (-x) * (8 / 3 * r * s + 2 * s ^ 2) := by
      rw [hs, hr]
      field_simp
    have e2 : Real.exp (-x) * Real.exp (-t) - Real.exp (-x) * (1 - β * s / 2) =
        Real.exp (-x) * (Real.exp (-t) - 1 + β * s / 2) := by ring
    rw [e1, e2, abs_mul, abs_of_pos hex]
    have htt : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have hrs : 0 ≤ 8 / 3 * r * s := by positivity
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hex.le <;> nlinarith

/-- First- and second-order expansions of `b_j` around `e^(−x_j)` for `2 j ≤ N`. -/
theorem topRatio_expansion (hα : 0 < α) (hα' : α < 1) {N j : ℕ} (hN : 1 ≤ N)
    (hj : 2 * j ≤ N) :
    |topRatio α N j - Real.exp (-topNode α N j)| ≤
        2 * Real.exp (-topNode α N j) * topNode α N j ^ 2 / scaleU α N ∧
      |topRatio α N j - Real.exp (-topNode α N j) *
          (1 - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N))| ≤
        Real.exp (-topNode α N j) * (8 / 3 * topNode α N j ^ 3 + 2 * topNode α N j ^ 4) /
          scaleU α N ^ 2 := by
  obtain ⟨h1, h2⟩ := topExponent_second_order hα hα' hN hj
  have hU := scaleU_pos hα hN
  have hx0 := topNode_nonneg hα N j
  have hxU : topNode α N j ≤ scaleU α N / 2 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hy : (j : ℝ) / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN']
      have : (2 : ℝ) * j ≤ N := by exact_mod_cast hj
      linarith
    rw [topNode_eq hα hN]
    nlinarith
  have he : topRatio α N j =
      Real.exp (-(topNode α N j + (topExponent α N j - topNode α N j))) := by
    rw [topRatio, add_sub_cancel]
  rw [he]
  exact exp_expansion hU hx0 hxU (by linarith) (by linarith) h1 h2

/-- The top weight ratio: the exact ratio, the first-order sandwich for `j ≤ N`, and the
second-order expansion with explicit errors for `2 j ≤ N`. -/
theorem top_weight' (α : ℝ) (hα : 0 < α) (hα' : α < 1) (N : ℕ) (hN : 1 ≤ N) :
    (∀ j : ℕ, j ≤ N →
      stretchedWeight α N / stretchedWeight α (N - j) = topRatio α N j ∧
      topNode α N j ≤ topExponent α N j ∧ 0 < topRatio α N j ∧
      topRatio α N j ≤ Real.exp (-topNode α N j)) ∧
    ∀ j : ℕ, 2 * j ≤ N →
      0 ≤ topExponent α N j - topNode α N j -
          (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ∧
      topExponent α N j - topNode α N j - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ≤
          8 / 3 * topNode α N j ^ 3 / scaleU α N ^ 2 ∧
      |topRatio α N j - Real.exp (-topNode α N j)| ≤
          2 * Real.exp (-topNode α N j) * topNode α N j ^ 2 / scaleU α N ∧
      |topRatio α N j - Real.exp (-topNode α N j) *
          (1 - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N))| ≤
        Real.exp (-topNode α N j) * (8 / 3 * topNode α N j ^ 3 + 2 * topNode α N j ^ 4) /
          scaleU α N ^ 2 := by
  refine ⟨fun j hj => ⟨stretchedWeight_div hj, topNode_le_topExponent hα hα' hN hj,
    topRatio_pos α N j, topRatio_le_exp_neg hα hα' hN hj⟩, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := topExponent_second_order hα hα' hN hj
  obtain ⟨h3, h4⟩ := topRatio_expansion hα hα' hN hj
  exact ⟨h1, h2, h3, h4⟩

end OptimalApproximantsOq6MultipleZeros.ThmBProof
