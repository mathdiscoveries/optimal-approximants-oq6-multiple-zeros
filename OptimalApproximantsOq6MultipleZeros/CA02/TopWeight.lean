/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The reciprocal weight near the top coefficient

For the weight `exp (-k ^ (2 / 5))` put `b N j = exp ((N - j) ^ (2 / 5) - N ^ (2 / 5))`
for `j ≤ N` and `0` beyond, and `scale N = (5 / 2) N ^ (3 / 5)`. This file bounds `b` and
its differences by exponentials in `j / scale N` and computes their local limits.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

/-- The mesh scale at the top coefficient. -/
def scale (N : ℕ) : ℝ := 5 / 2 * (N : ℝ) ^ (3 / 5 : ℝ)

/-- The reciprocal weight relative to its top value, extended by zero. -/
def top (N j : ℕ) : ℝ :=
  if j ≤ N then Real.exp (((N - j : ℕ) : ℝ) ^ (2 / 5 : ℝ) - (N : ℝ) ^ (2 / 5 : ℝ)) else 0

/-- The scaled node. -/
def node (N j : ℕ) : ℝ := (j : ℝ) / scale N

/-- The tangent line bound for the concave power `2 / 5`. -/
theorem rpow_tangent {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    c ^ (2 / 5 : ℝ) ≤ a ^ (2 / 5 : ℝ) + 2 / 5 * a ^ (-(3 / 5) : ℝ) * (c - a) := by
  have h := rpow_one_add_le_one_add_mul_self (s := c / a - 1) (p := 2 / 5)
    (by linarith [div_nonneg hc ha.le]) (by norm_num) (by norm_num)
  rw [add_sub_cancel, Real.div_rpow hc ha.le, div_le_iff₀ (Real.rpow_pos_of_pos ha _)] at h
  refine h.trans (le_of_eq ?_)
  have he : a ^ (-(3 / 5) : ℝ) = a ^ (2 / 5 : ℝ) / a := by
    rw [show (-(3 / 5) : ℝ) = 2 / 5 - 1 by norm_num, Real.rpow_sub_one ha.ne']
  rw [he]
  field_simp

theorem scale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < scale N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold scale
  positivity

theorem one_le_natCast_rpow {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : 0 ≤ s) :
    1 ≤ (N : ℝ) ^ s := Real.one_le_rpow (by exact_mod_cast hN) hs

theorem two_le_scale {N : ℕ} (hN : 1 ≤ N) : 2 ≤ scale N := by
  have := one_le_natCast_rpow hN (3 / 5) (by norm_num)
  unfold scale
  linarith

theorem node_nonneg (N j : ℕ) : 0 ≤ node N j := by
  unfold node scale
  positivity

theorem slope_eq_inv_scale (N : ℕ) :
    2 / 5 * (N : ℝ) ^ (-(3 / 5) : ℝ) = 1 / scale N := by
  rw [scale, Real.rpow_neg (Nat.cast_nonneg N), one_div, mul_inv]
  norm_num

/-- `scale N` times the slope at `m` is a pure ratio. -/
theorem scale_mul_slope {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    scale N * (2 / 5 * m ^ (-(3 / 5) : ℝ)) = (m / N) ^ (-(3 / 5) : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.div_rpow hm hN'.le, Real.rpow_neg hN'.le, scale]
  have := (Real.rpow_pos_of_pos hN' (3 / 5)).ne'
  field_simp

theorem top_nonneg (N j : ℕ) : 0 ≤ top N j := by
  unfold top
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem top_le {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : top N j ≤ Real.exp (-node N j) := by
  unfold top
  split_ifs with hj
  · apply Real.exp_le_exp.mpr
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := rpow_tangent hN' (Nat.cast_nonneg (N - j))
    rw [slope_eq_inv_scale, Nat.cast_sub hj] at h
    rw [Nat.cast_sub hj, node]
    have he : 1 / scale N * ((N : ℝ) - j - N) = -((j : ℝ) / scale N) := by ring
    linarith
  · exact (Real.exp_pos _).le

theorem top_succ_le (N j : ℕ) : top N (j + 1) ≤ top N j := by
  unfold top
  split_ifs with h1 h2 h2
  · apply Real.exp_le_exp.mpr
    have hc : ((N - (j + 1) : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have := Real.rpow_le_rpow (Nat.cast_nonneg _) hc (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    linarith
  · omega
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The increment of the exponent one step below `N - j`. -/
private def incr (N j : ℕ) : ℝ :=
  ((N - j : ℕ) : ℝ) ^ (2 / 5 : ℝ) - ((N - j - 1 : ℕ) : ℝ) ^ (2 / 5 : ℝ)

private theorem top_succ {N j : ℕ} (hj : j + 1 ≤ N) :
    top N (j + 1) = top N j * Real.exp (-incr N j) := by
  unfold top incr
  rw [ite_eq_left hj, ite_eq_left (by omega : j ≤ N), ← Real.exp_add, Nat.sub_sub]
  congr 1
  ring

private theorem top_sub_top_succ_le {N j : ℕ} (hj : j + 1 ≤ N) :
    top N j - top N (j + 1) ≤ top N j * incr N j := by
  rw [top_succ hj]
  have := Real.add_one_le_exp (-incr N j)
  nlinarith [top_nonneg N j]

private theorem le_top_sub_top_succ {N j : ℕ} (hj : j + 1 ≤ N) :
    top N j * incr N j * Real.exp (-incr N j) ≤ top N j - top N (j + 1) := by
  rw [top_succ hj]
  have h := Real.add_one_le_exp (incr N j)
  have hp := Real.exp_pos (-incr N j)
  have he : Real.exp (incr N j) * Real.exp (-incr N j) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have : incr N j * Real.exp (-incr N j) ≤ 1 - Real.exp (-incr N j) := by nlinarith
  nlinarith [top_nonneg N j]

/-- Uniform bound for the scaled differences. -/
theorem scale_mul_top_sub_le {N : ℕ} (hN : 4 ≤ N) (j : ℕ) :
    scale N * (top N j - top N (j + 1)) ≤
      5 * (1 + 5 * node N j) ^ 2 * Real.exp (-node N j) := by
  have hN1 : 1 ≤ N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL := scale_pos hN1
  have hx := node_nonneg N j
  have ht := top_le hN1 j
  by_cases hj : 2 * j ≤ N
  · have hj1 : j + 1 ≤ N := by omega
    have hk : (N : ℝ) / 4 ≤ ((N - j - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : N ≤ (N - j - 1) * 4)
    have hkpos : (0 : ℝ) < ((N - j - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hk
    have hinc : incr N j ≤ 2 / 5 * ((N - j - 1 : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) := by
      have h := rpow_tangent hkpos (Nat.cast_nonneg (N - j))
      have hc : ((N - j : ℕ) : ℝ) - ((N - j - 1 : ℕ) : ℝ) = 1 := by
        rw [sub_eq_iff_eq_add, add_comm]
        exact_mod_cast (by omega : N - j = (N - j - 1) + 1)
      rw [hc, mul_one] at h
      unfold incr
      linarith
    have hs : scale N * incr N j ≤ 5 := by
      calc
        _ ≤ scale N * (2 / 5 * ((N - j - 1 : ℕ) : ℝ) ^ (-(3 / 5) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinc hL.le
        _ = (((N - j - 1 : ℕ) : ℝ) / N) ^ (-(3 / 5) : ℝ) :=
          scale_mul_slope hN1 (Nat.cast_nonneg _)
        _ ≤ (1 / 4 : ℝ) ^ (-(3 / 5) : ℝ) := by
          apply Real.rpow_le_rpow_of_nonpos (by norm_num) _ (by norm_num)
          rw [le_div_iff₀ hN']
          linarith
        _ ≤ (1 / 4 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ 5 := by rw [Real.rpow_neg_one]; norm_num
    have h1 := mul_le_mul_of_nonneg_left (top_sub_top_succ_le hj1) hL.le
    have h2 : scale N * (top N j * incr N j) ≤ 5 * top N j := by
      nlinarith [top_nonneg N j]
    have h3 : (1 : ℝ) ≤ (1 + 5 * node N j) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos (-node N j)]
  · push Not at hj
    have h1 : scale N * (top N j - top N (j + 1)) ≤ scale N * Real.exp (-node N j) :=
      mul_le_mul_of_nonneg_left (by linarith [top_nonneg N (j + 1)]) hL.le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    set t : ℝ := (N : ℝ) ^ (2 / 5 : ℝ) with ht_def
    have ht1 : 1 ≤ t := one_le_natCast_rpow hN1 _ (by norm_num)
    have hLt : scale N ≤ 5 / 2 * t ^ 2 := by
      have : (N : ℝ) ^ (3 / 5 : ℝ) ≤ t ^ 2 := by
        rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
      unfold scale
      linarith
    have hNt : (N : ℝ) = t * (N : ℝ) ^ (3 / 5 : ℝ) := by
      rw [ht_def, ← Real.rpow_add hN']
      norm_num
    have hnode : t ≤ 5 * node N j := by
      have hj' : (N : ℝ) ≤ 2 * j := by exact_mod_cast hj.le
      unfold node
      rw [← mul_div_assoc, le_div_iff₀ hL]
      unfold scale
      nlinarith
    nlinarith

section Local

variable {j : ℕ → ℕ} {x : ℝ}

theorem tendsto_scale : Tendsto scale atTop atTop := by
  unfold scale
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

private theorem tendsto_div_natCast (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) :
    Tendsto (fun N => (j N : ℝ) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 5 / 2 * (N : ℝ) ^ (-(2 / 5) : ℝ)) atTop (𝓝 (5 / 2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul _
  have h2 := hj.mul h1
  rw [mul_zero, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : scale N ≠ 0 := (scale_pos hN).ne'
  have he : 5 / 2 * (N : ℝ) ^ (-(2 / 5) : ℝ) = scale N / N := by
    rw [scale, show (-(2 / 5) : ℝ) = 3 / 5 - 1 by norm_num, Real.rpow_sub_one hN'.ne']
    ring
  rw [he, node]
  field_simp

private theorem eventually_lt (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, j N + 2 ≤ N := by
  filter_upwards [(tendsto_div_natCast hj).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 4] with N h hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hN'] at h
  have : 2 * j N < N := by
    have : (2 : ℝ) * j N < N := by linarith
    exact_mod_cast this
  omega

private theorem tendsto_ratio (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) (e : ℕ) :
    Tendsto (fun N => (((N - j N - e : ℕ) : ℝ) / N) ^ (-(3 / 5) : ℝ)) atTop (𝓝 1) := by
  have he : Tendsto (fun N : ℕ => (e : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_div_natCast hj).add he)
  rw [add_zero, sub_zero] at hsum
  have hlim := hsum.rpow_const (p := (-(3 / 5) : ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hlim
  refine hlim.congr' ?_
  filter_upwards [(tendsto_div_natCast hj).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (2 * e + 1)] with N h hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hN'] at h
  have hlt : 2 * j N < N := by
    have : (2 : ℝ) * j N < N := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 1
  field_simp
  ring

/-- Local limit of the relative reciprocal weight. -/
theorem tendsto_top (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) :
    Tendsto (fun N => top N (j N)) atTop (𝓝 (Real.exp (-x))) := by
  have hup : Tendsto (fun N => Real.exp (-node N (j N))) atTop (𝓝 (Real.exp (-x))) :=
    (Real.continuous_exp.tendsto _).comp hj.neg
  have hlo : Tendsto (fun N => Real.exp (-(node N (j N) *
      (((N - j N - 0 : ℕ) : ℝ) / N) ^ (-(3 / 5) : ℝ)))) atTop (𝓝 (Real.exp (-x))) := by
    have := (hj.mul (tendsto_ratio hj 0)).neg
    rw [mul_one] at this
    exact (Real.continuous_exp.tendsto _).comp this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_lt hj, eventually_ge_atTop 1] with N h hN
    have hkpos : (0 : ℝ) < ((N - j N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j N)
    rw [top, ite_eq_left (by omega : j N ≤ N), Nat.sub_zero]
    apply Real.exp_le_exp.mpr
    have ht := rpow_tangent hkpos (Nat.cast_nonneg N)
    have hc : (N : ℝ) - ((N - j N : ℕ) : ℝ) = j N := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [hc] at ht
    have hL := (scale_pos hN).ne'
    have he : node N (j N) * (((N - j N : ℕ) : ℝ) / N) ^ (-(3 / 5) : ℝ) =
        2 / 5 * ((N - j N : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) * j N := by
      rw [← scale_mul_slope hN (Nat.cast_nonneg _), node]
      field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact top_le hN _

private theorem incr_bounds {N k : ℕ} (hk : k + 2 ≤ N) :
    2 / 5 * ((N - k - 0 : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) ≤ incr N k ∧
      incr N k ≤ 2 / 5 * ((N - k - 1 : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) := by
  have h0 : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k)
  have h1 : (0 : ℝ) < ((N - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k - 1)
  have hc : ((N - k : ℕ) : ℝ) = ((N - k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : N - k = (N - k - 1) + 1)
  have ha := rpow_tangent h0 h1.le
  have hb := rpow_tangent h1 h0.le
  rw [show ((N - k - 1 : ℕ) : ℝ) - ((N - k : ℕ) : ℝ) = -1 by linarith] at ha
  rw [show ((N - k : ℕ) : ℝ) - ((N - k - 1 : ℕ) : ℝ) = 1 by linarith] at hb
  rw [Nat.sub_zero]
  unfold incr
  constructor <;> linarith

private theorem tendsto_scale_mul_incr (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) :
    Tendsto (fun N => scale N * incr N (j N)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_ratio hj 0) (tendsto_ratio hj 1) ?_ ?_
  · filter_upwards [eventually_lt hj, eventually_ge_atTop 1] with N h hN
    rw [← scale_mul_slope hN (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (incr_bounds h).1 (scale_pos hN).le
  · filter_upwards [eventually_lt hj, eventually_ge_atTop 1] with N h hN
    rw [← scale_mul_slope hN (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (incr_bounds h).2 (scale_pos hN).le

/-- Local limit of the scaled difference of the relative reciprocal weight. -/
theorem tendsto_scale_mul_top_sub (hj : Tendsto (fun N => node N (j N)) atTop (𝓝 x)) :
    Tendsto (fun N => scale N * (top N (j N) - top N (j N + 1))) atTop (𝓝 (Real.exp (-x))) := by
  have hi := tendsto_scale_mul_incr hj
  have hi0 : Tendsto (fun N => incr N (j N)) atTop (𝓝 0) := by
    have := hi.mul tendsto_scale.inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have := (scale_pos hN).ne'
    simp only [Pi.inv_apply]
    field_simp
  have hup := (tendsto_top hj).mul hi
  rw [mul_one] at hup
  have hlo := hup.mul ((Real.continuous_exp.tendsto _).comp hi0.neg)
  rw [neg_zero, Real.exp_zero, mul_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_lt hj, eventually_ge_atTop 1] with N h hN
    have := mul_le_mul_of_nonneg_left (le_top_sub_top_succ (by omega : j N + 1 ≤ N))
      (scale_pos hN).le
    refine le_trans (le_of_eq ?_) this
    simp only [Function.comp_apply]
    ring
  · filter_upwards [eventually_lt hj, eventually_ge_atTop 1] with N h hN
    have := mul_le_mul_of_nonneg_left (top_sub_top_succ_le (by omega : j N + 1 ≤ N))
      (scale_pos hN).le
    refine this.trans (le_of_eq ?_)
    ring

end Local

end OptimalApproximantsOq6MultipleZeros.CA02Proof
