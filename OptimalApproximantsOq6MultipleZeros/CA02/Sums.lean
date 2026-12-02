/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.CA02.TopWeight
import OptimalApproximantsOq6MultipleZeros.CA02.StepLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Limits of the moments and of the alternating moments

With `x_j = j / scale N`, the moments `(1 / scale N) ∑ b_j x_j ^ q` tend to `q !` for
`q ≤ 4`, and the alternating sums `∑ (-1) ^ j b_j x_j ^ l` tend to `1 / 2` for `l = 0`
and to `0` for `l = 1, 2`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

/-- The normalized moments of the relative reciprocal weight. -/
def moment (N q : ℕ) : ℝ :=
  1 / scale N * ∑ j ∈ Finset.range (N + 1), top N j * node N j ^ q

/-- The alternating moments. -/
def altMoment (N l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (top N j * node N j ^ l)

private theorem tendsto_floor_node (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N => node N ⌊x / (1 / scale N)⌋₊) atTop (𝓝 x) := by
  have hf := (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_scale
  refine hf.congr fun N => ?_
  simp only [Function.comp_apply, node, one_div, div_inv_eq_mul]

private theorem tendsto_floor_node_two (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N => node N (2 * ⌊x / (2 / scale N)⌋₊)) atTop (𝓝 x) := by
  have hf := ((tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ x / 2)).comp
    tendsto_scale).const_mul 2
  rw [mul_div_cancel₀ x two_ne_zero] at hf
  refine hf.congr fun N => ?_
  have he : x / (2 / scale N) = x / 2 * scale N := by
    rw [div_div_eq_mul_div]
    ring
  simp only [Function.comp_apply, node, he, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem exp_neg_node_le {u x : ℝ} (h : x ≤ u + 1) :
    Real.exp (-u) ≤ 3 * Real.exp (-x) := by
  have h1 : Real.exp (-u) ≤ Real.exp (1 + -x) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add] at h1
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (-x)]

private theorem mesh_le {N : ℕ} (hN : 1 ≤ N) : 2 / scale N ≤ 1 :=
  (div_le_one (scale_pos hN)).mpr (two_le_scale hN)

theorem tendsto_moment {q : ℕ} (hq : q ≤ 4) :
    Tendsto (fun N => moment N q) atTop (𝓝 (q.factorial : ℝ)) := by
  rw [← integral_exp_mul_pow q]
  refine tendsto_step_sum (h := fun N => 1 / scale N) (m := fun N => N + 1)
    (F := fun N j => top N j * node N j ^ q) (D := fun x => 3 * ((1 + x) ^ 4 * Real.exp (-x)))
    ?_ (integrableOn_bound 3) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact one_div_pos.mpr (scale_pos hN)
  · intro x hx
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN i _ x hx h1 h2
    have hL := scale_pos hN
    have hu : node N i ≤ x := by
      rw [node, div_eq_mul_one_div]
      exact h1
    have hv : x ≤ node N i + 1 := by
      have hm := mesh_le hN
      have he : ((i : ℝ) + 1) * (1 / scale N) = node N i + 1 / scale N := by
        rw [node]
        ring
      have : 1 / scale N ≤ 2 / scale N := by gcongr; norm_num
      linarith
    have hn := node_nonneg N i
    rw [abs_of_nonneg (mul_nonneg (top_nonneg N i) (pow_nonneg hn q))]
    have ha : top N i ≤ 3 * Real.exp (-x) := (top_le hN i).trans (exp_neg_node_le hv)
    have hb : node N i ^ q ≤ (1 + x) ^ 4 :=
      (pow_le_pow_left₀ hn (by linarith) q).trans (pow_le_pow_right₀ (by linarith) hq)
    calc
      _ ≤ 3 * Real.exp (-x) * (1 + x) ^ 4 :=
        mul_le_mul ha hb (pow_nonneg hn q) (by positivity)
      _ = _ := by ring
  · intro x hx
    have hj := tendsto_floor_node x hx
    refine ((tendsto_top hj).mul (hj.pow q)).congr fun N => ?_
    split_ifs with h
    · rfl
    · rw [top, ite_eq_right (by omega), zero_mul]

/-- The slope of `x ^ l` used for `l ≤ 2`. -/
private def slope (l : ℕ) (x y : ℝ) : ℝ := if l = 0 then 0 else if l = 1 then 1 else x + y

private theorem node_succ (N j : ℕ) : node N (j + 1) = node N j + 1 / scale N := by
  rw [node, node, Nat.cast_add, Nat.cast_one, add_div]

private theorem difference_eq {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {l : ℕ} (hl : l ≤ 2) :
    scale N * (top N j * node N j ^ l - top N (j + 1) * node N (j + 1) ^ l) =
      scale N * (top N j - top N (j + 1)) * node N j ^ l -
        top N (j + 1) * slope l (node N j) (node N (j + 1)) := by
  have hL := (scale_pos hN).ne'
  have hs : scale N * (node N (j + 1) ^ l - node N j ^ l) =
      slope l (node N j) (node N (j + 1)) := by
    have h1 : scale N * (node N (j + 1) - node N j) = 1 := by
      rw [node_succ]
      field_simp
      ring
    interval_cases l
    · simp [slope]
    · simpa [slope] using h1
    · simp only [slope]
      norm_num
      linear_combination (node N j + node N (j + 1)) * h1
  rw [← hs]
  ring

private theorem altMoment_eq {N : ℕ} (hN : 1 ≤ N) (l : ℕ) :
    altMoment N l = 2 / scale N * ∑ i ∈ Finset.range (N / 2 + 1), scale N *
      (top N (2 * i) * node N (2 * i) ^ l - top N (2 * i + 1) * node N (2 * i + 1) ^ l) / 2 := by
  have hpair (g : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Finset.range (2 * m), (-1) ^ j * g j =
      ∑ i ∈ Finset.range m, (g (2 * i) - g (2 * i + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, pow_succ, pow_mul]
      norm_num
      ring
  have hext : altMoment N l = ∑ j ∈ Finset.range (2 * (N / 2 + 1)),
      (-1) ^ j * (top N j * node N j ^ l) := by
    unfold altMoment
    apply Finset.sum_subset
    · exact Finset.range_subset_range.mpr (by omega)
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [top, ite_eq_right (by omega)]
      simp
  rw [hext, hpair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (scale_pos hN).ne'
  field_simp

theorem tendsto_altMoment {l : ℕ} (hl : l ≤ 2) :
    Tendsto (fun N => altMoment N l) atTop (𝓝 (if l = 0 then 1 / 2 else 0)) := by
  have hint : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * x ^ l - Real.exp (-x) * slope l x x) / 2 =
      if l = 0 then 1 / 2 else 0 := by
    have h0 := integral_exp_mul_pow 0
    have h1 := integral_exp_mul_pow 1
    have h2 := integral_exp_mul_pow 2
    have i0 := integrableOn_exp_mul_pow 0
    have i1 := integrableOn_exp_mul_pow 1
    have i2 := integrableOn_exp_mul_pow 2
    interval_cases l
    · have he : (fun x : ℝ => (Real.exp (-x) * x ^ 0 - Real.exp (-x) * slope 0 x x) / 2) =
          fun x => Real.exp (-x) * x ^ 0 * (1 / 2) := by
        funext x
        simp [slope]
        ring
      rw [he, integral_mul_const, h0]
      norm_num
    · have he : (fun x : ℝ => (Real.exp (-x) * x ^ 1 - Real.exp (-x) * slope 1 x x) / 2) =
          fun x => (Real.exp (-x) * x ^ 1 - Real.exp (-x) * x ^ 0) * (1 / 2) := by
        funext x
        simp [slope]
        ring
      rw [he, integral_mul_const, integral_sub i1 i0, h0, h1]
      norm_num
    · have he : (fun x : ℝ => (Real.exp (-x) * x ^ 2 - Real.exp (-x) * slope 2 x x) / 2) =
          fun x => (Real.exp (-x) * x ^ 2 - 2 * (Real.exp (-x) * x ^ 1)) * (1 / 2) := by
        funext x
        simp [slope]
        ring
      rw [he, integral_mul_const, integral_sub i2 (i1.const_mul 2), integral_const_mul, h1, h2]
      norm_num
  rw [← hint]
  refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun N hN => (altMoment_eq hN l).symm) ?_
  refine tendsto_step_sum (h := fun N => 2 / scale N) (m := fun N => N / 2 + 1)
    (F := fun N i => scale N * (top N (2 * i) * node N (2 * i) ^ l -
      top N (2 * i + 1) * node N (2 * i + 1) ^ l) / 2)
    (D := fun x => 1000 * ((1 + x) ^ 4 * Real.exp (-x)))
    ?_ (integrableOn_bound 1000) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_pos two_pos (scale_pos hN)
  · intro x hx
    positivity
  · filter_upwards [eventually_ge_atTop 4] with N hN i _ x hx h1 h2
    have hN1 : 1 ≤ N := by omega
    have hL := scale_pos hN1
    have hm := mesh_le hN1
    have hcast : node N (2 * i) = (i : ℝ) * (2 / scale N) := by
      rw [node, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hu : node N (2 * i) ≤ x := by rw [hcast]; exact h1
    have hv : x ≤ node N (2 * i) + 1 := by
      rw [hcast]
      linarith
    have hn := node_nonneg N (2 * i)
    have hn' := node_nonneg N (2 * i + 1)
    have hu' : node N (2 * i + 1) ≤ x + 1 := by
      rw [node_succ]
      have : 1 / scale N ≤ 2 / scale N := by gcongr; norm_num
      linarith
    rw [difference_eq hN1 _ hl]
    have hexp := exp_neg_node_le hv
    have he := Real.exp_pos (-x)
    -- first summand
    have ha0 : 0 ≤ scale N * (top N (2 * i) - top N (2 * i + 1)) :=
      mul_nonneg hL.le (sub_nonneg.mpr (top_succ_le N _))
    have ha : scale N * (top N (2 * i) - top N (2 * i + 1)) ≤
        375 * (1 + x) ^ 2 * Real.exp (-x) := by
      refine (scale_mul_top_sub_le hN _).trans ?_
      have hsq : 5 * (1 + 5 * node N (2 * i)) ^ 2 ≤ 125 * (1 + x) ^ 2 := by nlinarith
      calc
        _ ≤ 125 * (1 + x) ^ 2 * (3 * Real.exp (-x)) :=
          mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hp : node N (2 * i) ^ l ≤ (1 + x) ^ 2 :=
      (pow_le_pow_left₀ hn (by linarith) l).trans (pow_le_pow_right₀ (by linarith) hl)
    have hA : scale N * (top N (2 * i) - top N (2 * i + 1)) * node N (2 * i) ^ l ≤
        375 * ((1 + x) ^ 4 * Real.exp (-x)) := by
      calc
        _ ≤ 375 * (1 + x) ^ 2 * Real.exp (-x) * (1 + x) ^ 2 :=
          mul_le_mul ha hp (pow_nonneg hn l) (by positivity)
        _ = _ := by ring
    have hA0 := mul_nonneg ha0 (pow_nonneg hn l)
    -- second summand
    have hs0 : 0 ≤ slope l (node N (2 * i)) (node N (2 * i + 1)) := by
      unfold slope
      split_ifs <;> linarith
    have hs : slope l (node N (2 * i)) (node N (2 * i + 1)) ≤ 2 * (1 + x) ^ 4 := by
      have hbig : 1 + x ≤ (1 + x) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      unfold slope
      split_ifs <;> linarith
    have hb : top N (2 * i + 1) ≤ 3 * Real.exp (-x) :=
      ((top_succ_le N _).trans (top_le hN1 _)).trans hexp
    have hB : top N (2 * i + 1) * slope l (node N (2 * i)) (node N (2 * i + 1)) ≤
        6 * ((1 + x) ^ 4 * Real.exp (-x)) := by
      calc
        _ ≤ 3 * Real.exp (-x) * (2 * (1 + x) ^ 4) := mul_le_mul hb hs hs0 (by positivity)
        _ = _ := by ring
    have hB0 := mul_nonneg (top_nonneg N (2 * i + 1)) hs0
    rw [abs_le]
    constructor <;> linarith
  · intro x hx
    have hj := tendsto_floor_node_two x hx
    have hinv : Tendsto (fun N => 1 / scale N) atTop (𝓝 0) := tendsto_scale.const_div_atTop 1
    have hj' : Tendsto (fun N => node N (2 * ⌊x / (2 / scale N)⌋₊ + 1)) atTop (𝓝 x) := by
      have := hj.add hinv
      rw [add_zero] at this
      exact this.congr fun N => (node_succ N _).symm
    have hs : Tendsto (fun N => slope l (node N (2 * ⌊x / (2 / scale N)⌋₊))
        (node N (2 * ⌊x / (2 / scale N)⌋₊ + 1))) atTop (𝓝 (slope l x x)) := by
      unfold slope
      split_ifs
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hj.add hj'
    have hlim := ((((tendsto_scale_mul_top_sub hj).mul (hj.pow l)).sub
      ((tendsto_top hj').mul hs)).div_const 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    split_ifs with h
    · rw [difference_eq hN _ hl]
    · rw [top, top, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

end OptimalApproximantsOq6MultipleZeros.CA02Proof
