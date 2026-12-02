/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Top
import OptimalApproximantsOq6MultipleZeros.CA02.StepLimit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The exponential moments and the top moments

With `h = 1/L`, `x_j = j h` and `g(x) = e^(−x) x^q`, the exponential moment
`R_q = h Σ_(j≥0) g(x_j)` is a left Riemann sum of `∫_0^∞ g = q!`. Each cell contributes an error
at most `h` times the variation of `g` over the cell, and `∫_0^∞ |g'| ≤ 2 q!`, so
`|R_q − q!| ≤ 2 q! / L`. The tail `τ_q` of `R_q` beyond `x_j > U/2` is at most
`3 (U/2)^q e^(−U/2)` once `U ≥ 4 q`. Finally the top moment `M_q = h Σ_(j≤N) b_j x_j^q` is
compared term by term with `R_q − (1 − α) R_(q+2) / (2U)` using the second-order expansion of
`b_j` for `2 j ≤ N` and the tails for `2 j > N`, which gives
`M_q = q! − (1 − α) (q + 2)! / (2U) + O(U^(−2) + L^(−1))`.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

variable {α : ℝ}

/-! ## Riemann sums of `e^(−x) x^q` -/

/-- `g(x) = e^(−x) x^q`. -/
private noncomputable def expPow (q : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ q

/-- The derivative of `g`. -/
private noncomputable def expPowDeriv (q : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ((q : ℝ) * x ^ (q - 1)) - Real.exp (-x) * x ^ q

/-- A majorant of `|g'|` on `[0, ∞)` whose integral is at most `2 q!`. -/
private noncomputable def expPowVar (q : ℕ) (x : ℝ) : ℝ :=
  (q : ℝ) * (Real.exp (-x) * x ^ (q - 1)) + Real.exp (-x) * x ^ q

private theorem continuous_expPow (q : ℕ) : Continuous (expPow q) := by
  unfold expPow
  fun_prop

private theorem continuous_expPowDeriv (q : ℕ) : Continuous (expPowDeriv q) := by
  unfold expPowDeriv
  fun_prop

private theorem continuous_expPowVar (q : ℕ) : Continuous (expPowVar q) := by
  unfold expPowVar
  fun_prop

private theorem hasDerivAt_expPow (q : ℕ) (x : ℝ) :
    HasDerivAt (expPow q) (expPowDeriv q x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  refine HasDerivAt.congr_deriv (f := expPow q) (h1.fun_mul (hasDerivAt_pow q x)) ?_
  unfold expPowDeriv
  ring

private theorem expPow_nonneg (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expPow q x := by
  unfold expPow
  positivity

private theorem expPowVar_nonneg (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expPowVar q x := by
  unfold expPowVar
  positivity

private theorem abs_expPowDeriv_le (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |expPowDeriv q x| ≤ expPowVar q x := by
  unfold expPowDeriv expPowVar
  have h1 : 0 ≤ Real.exp (-x) * ((q : ℝ) * x ^ (q - 1)) := by positivity
  have h2 : 0 ≤ Real.exp (-x) * x ^ q := by positivity
  rw [abs_le]
  constructor <;> nlinarith

private theorem integrableOn_expPowVar (q : ℕ) : IntegrableOn (expPowVar q) (Ioi 0) :=
  ((CA02Proof.integrableOn_exp_mul_pow (q - 1)).const_mul (q : ℝ)).fun_add
    (CA02Proof.integrableOn_exp_mul_pow q)

private theorem integral_expPowVar_le (q : ℕ) :
    ∫ x in Ioi (0 : ℝ), expPowVar q x ≤ 2 * (q.factorial : ℝ) := by
  have e : ∫ x in Ioi (0 : ℝ), expPowVar q x =
      (q : ℝ) * ((q - 1).factorial : ℝ) + q.factorial := by
    unfold expPowVar
    rw [integral_add ((CA02Proof.integrableOn_exp_mul_pow (q - 1)).const_mul (q : ℝ))
      (CA02Proof.integrableOn_exp_mul_pow q), integral_const_mul,
      CA02Proof.integral_exp_mul_pow, CA02Proof.integral_exp_mul_pow]
  have h : (q : ℝ) * ((q - 1).factorial : ℝ) ≤ q.factorial := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      simp
    · exact_mod_cast (Nat.mul_factorial_pred hq.ne').le
  rw [e]
  linarith

/-- One cell: `|h g(a) − ∫_a^(a+h) g| ≤ h ∫_a^(a+h) |g'|`. -/
private theorem cell_bound (q : ℕ) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    |h * expPow q a - ∫ x in a..a + h, expPow q x| ≤ h * ∫ x in a..a + h, expPowVar q x := by
  have hab : a ≤ a + h := by linarith
  have hint : ∀ c d : ℝ, IntervalIntegrable (expPowVar q) volume c d :=
    fun c d => (continuous_expPowVar q).intervalIntegrable c d
  have hpt : ∀ x ∈ Set.uIoc a (a + h),
      ‖expPow q a - expPow q x‖ ≤ ∫ y in a..a + h, expPowVar q y := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hftc : ∫ y in a..x, expPowDeriv q y = expPow q x - expPow q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_expPow q y)
        ((continuous_expPowDeriv q).intervalIntegrable a x)
    rw [Real.norm_eq_abs, abs_sub_comm, ← hftc]
    calc |∫ y in a..x, expPowDeriv q y| ≤ ∫ y in a..x, |expPowDeriv q y| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1.le
      _ ≤ ∫ y in a..x, expPowVar q y :=
          intervalIntegral.integral_mono_on hx.1.le
            ((continuous_expPowDeriv q).abs.intervalIntegrable a x) (hint a x)
            fun y hy => abs_expPowDeriv_le q (ha.trans hy.1)
      _ ≤ ∫ y in a..a + h, expPowVar q y := by
          refine intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2 ?_ (hint a (a + h))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact expPowVar_nonneg q (ha.trans hy.1.le)
  have heq : h * expPow q a - ∫ x in a..a + h, expPow q x =
      ∫ x in a..a + h, (expPow q a - expPow q x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_expPow q).intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, add_sub_cancel_left]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [add_sub_cancel_left, abs_of_pos hh] at this
  rw [heq, ← Real.norm_eq_abs]
  linarith

private theorem sum_cells (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫ x in (j : ℝ) * h..(j : ℝ) * h + h, f x =
      ∫ x in (0 : ℝ)..n * h, f x := by
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) * h) (n := n) fun k _ => hf.intervalIntegrable _ _
  simpa [add_mul] using this

/-- Partial sums: `|h Σ_(j<n) g(j h) − ∫_0^(n h) g| ≤ 2 q! h`. -/
private theorem partial_bound (q : ℕ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    |h * ∑ j ∈ Finset.range n, expPow q (j * h) - ∫ x in (0 : ℝ)..n * h, expPow q x| ≤
      2 * (q.factorial : ℝ) * h := by
  have hI : ∫ x in (0 : ℝ)..n * h, expPowVar q x ≤ 2 * (q.factorial : ℝ) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine (setIntegral_mono_set (integrableOn_expPowVar q) ?_
      Ioc_subset_Ioi_self.eventuallySubset).trans (integral_expPowVar_le q)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact expPowVar_nonneg q (le_of_lt hx)
  rw [← sum_cells _ (continuous_expPow q), Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range n,
          (h * expPow q (j * h) - ∫ x in (j : ℝ) * h..(j : ℝ) * h + h, expPow q x)|
      ≤ ∑ j ∈ Finset.range n,
          |h * expPow q (j * h) - ∫ x in (j : ℝ) * h..(j : ℝ) * h + h, expPow q x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, h * ∫ x in (j : ℝ) * h..(j : ℝ) * h + h, expPowVar q x :=
        Finset.sum_le_sum fun j _ => cell_bound q (by positivity) hh
    _ = h * ∫ x in (0 : ℝ)..n * h, expPowVar q x := by
        rw [← Finset.mul_sum, sum_cells _ (continuous_expPowVar q)]
    _ ≤ 2 * (q.factorial : ℝ) * h := by
        have := mul_le_mul_of_nonneg_left hI hh.le
        linarith

private theorem summable_expPow (q : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable (fun j : ℕ => expPow q (j * h)) := by
  refine ((Real.summable_pow_mul_exp_neg_nat_mul q hh).mul_left (h ^ q)).congr fun j => ?_
  simp only [expPow]
  rw [show -h * (j : ℝ) = -((j : ℝ) * h) by ring, mul_pow]
  ring

/-- The Riemann sum bound `|h Σ_(j≥0) g(j h) − q!| ≤ 2 q! h`. -/
private theorem abs_riemann_sub_le (q : ℕ) {h : ℝ} (hh : 0 < h) :
    |h * ∑' j : ℕ, expPow q (j * h) - (q.factorial : ℝ)| ≤ 2 * (q.factorial : ℝ) * h := by
  have h1 : Tendsto (fun n : ℕ => h * ∑ j ∈ Finset.range n, expPow q (j * h)) atTop
      (𝓝 (h * ∑' j : ℕ, expPow q (j * h))) :=
    (summable_expPow q hh).hasSum.tendsto_sum_nat.const_mul h
  have h2 : Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..n * h, expPow q x) atTop
      (𝓝 (q.factorial : ℝ)) := by
    rw [← CA02Proof.integral_exp_mul_pow q]
    exact intervalIntegral_tendsto_integral_Ioi 0 (CA02Proof.integrableOn_exp_mul_pow q)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  exact le_of_tendsto' (h1.sub h2).abs fun n => partial_bound q hh n

/-! ## The exponential moments -/

private theorem expMoment_eq (α : ℝ) (N q : ℕ) :
    expMoment α N q = (scaleL α N)⁻¹ * ∑' j : ℕ, expPow q (j * (scaleL α N)⁻¹) := by
  simp only [expMoment, topNode, expPow, div_eq_mul_inv]

/-- The series of `expMoment` converges. -/
theorem summable_expMoment (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    Summable (fun j : ℕ => Real.exp (-topNode α N j) * topNode α N j ^ q) := by
  have := summable_expPow q (inv_pos.mpr (scaleL_pos hα hN))
  simpa only [expPow, topNode, div_eq_mul_inv] using this

theorem expMoment_nonneg (hα : 0 < α) (N q : ℕ) : 0 ≤ expMoment α N q :=
  mul_nonneg (inv_nonneg.mpr (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hα.le))
    (tsum_nonneg fun j => mul_nonneg (Real.exp_pos _).le (pow_nonneg (topNode_nonneg hα N j) q))

/-- `|R_q − q!| ≤ 2 q! / L`. -/
theorem abs_expMoment_sub_le (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    |expMoment α N q - (q.factorial : ℝ)| ≤ 2 * (q.factorial : ℝ) / scaleL α N := by
  rw [expMoment_eq, div_eq_mul_inv]
  exact abs_riemann_sub_le q (inv_pos.mpr (scaleL_pos hα hN))

/-- `R_q ≤ 3 q!`. -/
theorem expMoment_le (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    expMoment α N q ≤ 3 * (q.factorial : ℝ) := by
  have h1 := (abs_le.mp (abs_expMoment_sub_le hα hN q)).2
  have h2 : 2 * (q.factorial : ℝ) / scaleL α N ≤ 2 * (q.factorial : ℝ) :=
    div_le_self (by positivity) (one_le_scaleL hα hα' hN)
  linarith

/-! ## The tail beyond `U/2` -/

/-- For `x ≥ a ≥ 2 q`, `e^(−x) x^q ≤ a^q e^(−a/2) e^(−x/2)`. -/
private theorem exp_mul_pow_le {q : ℕ} {a x : ℝ} (ha0 : 0 < a) (ha : 2 * (q : ℝ) ≤ a)
    (hx : a ≤ x) : Real.exp (-x) * x ^ q ≤ a ^ q * Real.exp (-(a / 2)) * Real.exp (-(x / 2)) := by
  have ha' := ha0.ne'
  have h1 : x / a ≤ Real.exp (x / a - 1) := by linarith [Real.add_one_le_exp (x / a - 1)]
  have h2 : (x / a) ^ q ≤ Real.exp (q * (x / a - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_nonneg (ha0.le.trans hx) ha0.le) h1 q
  have hqa : (q : ℝ) / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha0]
    linarith
  have h3 : (q : ℝ) * (x / a - 1) ≤ (x - a) / 2 := by
    have e : (q : ℝ) * (x / a - 1) = (q / a) * (x - a) := by
      rw [div_sub_one ha']
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hqa (sub_nonneg.mpr hx)]
  have h4 : x ^ q ≤ a ^ q * Real.exp ((x - a) / 2) := by
    have e : x ^ q = a ^ q * (x / a) ^ q := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.mpr h3)) (by positivity)
  have e5 : Real.exp (-x) * Real.exp ((x - a) / 2) =
      Real.exp (-(a / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-x) * x ^ q ≤ Real.exp (-x) * (a ^ q * Real.exp ((x - a) / 2)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = a ^ q * (Real.exp (-x) * Real.exp ((x - a) / 2)) := by ring
    _ = a ^ q * Real.exp (-(a / 2)) * Real.exp (-(x / 2)) := by
        rw [e5]
        ring

/-- `Σ_(j ≥ m) r^j = r^m / (1 − r)`. -/
private theorem hasSum_geometric_from {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    HasSum (fun j : ℕ => if m ≤ j then r ^ j else 0) (r ^ m * (1 - r)⁻¹) := by
  have hs : Summable (fun j : ℕ => if m ≤ j then r ^ j else 0) :=
    (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le
      (fun j => by
        split_ifs
        · exact pow_nonneg hr0 j
        · exact le_rfl)
      (fun j => by
        split_ifs
        · exact le_rfl
        · exact pow_nonneg hr0 j)
  have e := hs.sum_add_tsum_nat_add m
  have h0 : ∑ i ∈ Finset.range m, (if m ≤ i then r ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  have h1 : ∀ i : ℕ, (if m ≤ i + m then r ^ (i + m) else 0) = r ^ m * r ^ i := fun i => by
    rw [ite_eq_left (Nat.le_add_left m i), pow_add, mul_comm]
  simp only [h0, h1, zero_add, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at e
  rw [e]
  exact hs.hasSum

/-- `h / (1 − e^(−h/2)) ≤ 3` for `0 < h ≤ 1`. -/
private theorem mul_inv_one_sub_exp_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    h * (1 - Real.exp (-(h / 2)))⁻¹ ≤ 3 := by
  have h1 := Real.add_one_le_exp (h / 2)
  have he : Real.exp (-(h / 2)) * Real.exp (h / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE := Real.exp_pos (-(h / 2))
  have h2 : h / (2 + h) ≤ 1 - Real.exp (-(h / 2)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]
  have hpos : 0 < h / (2 + h) := by positivity
  have hne : (2 + h) ≠ 0 := by positivity
  have hne' := hh.ne'
  calc h * (1 - Real.exp (-(h / 2)))⁻¹ ≤ h * (h / (2 + h))⁻¹ := by gcongr
    _ = 2 + h := by field_simp
    _ ≤ 3 := by linarith

/-- The tail of a Riemann sum beyond `a ≥ 2 q`: `h Σ_(j h > a) g(j h) ≤ 3 a^q e^(−a)`. -/
private theorem tail_le (q : ℕ) {h a : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha0 : 0 < a)
    (ha : 2 * (q : ℝ) ≤ a) :
    h * ∑' j : ℕ, (if a < j * h then expPow q (j * h) else 0) ≤ 3 * a ^ q * Real.exp (-a) := by
  have hr0 : 0 ≤ Real.exp (-(h / 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(h / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo := hasSum_geometric_from hr0 hr1 ⌈a / h⌉₊
  have hK0 : 0 ≤ a ^ q * Real.exp (-(a / 2)) := by positivity
  have hpt : ∀ j : ℕ, (if a < j * h then expPow q (j * h) else 0) ≤
      a ^ q * Real.exp (-(a / 2)) * (if ⌈a / h⌉₊ ≤ j then Real.exp (-(h / 2)) ^ j else 0) := by
    intro j
    by_cases h1 : a < j * h
    · have h2 : ⌈a / h⌉₊ ≤ j := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr h1.le)
      have e : Real.exp (-(h / 2)) ^ j = Real.exp (-((j : ℝ) * h / 2)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [ite_eq_left h1, ite_eq_left h2, e]
      exact exp_mul_pow_le ha0 ha h1.le
    · rw [ite_eq_right h1]
      split_ifs <;> positivity
  have hs : Summable (fun j : ℕ => if a < j * h then expPow q (j * h) else 0) :=
    (hgeo.summable.mul_left _).of_nonneg_of_le
      (fun j => by
        split_ifs
        · exact expPow_nonneg q (by positivity)
        · exact le_rfl)
      hpt
  have h1 := hasSum_le hpt hs.hasSum (hgeo.mul_left (a ^ q * Real.exp (-(a / 2))))
  have h2 : Real.exp (-(h / 2)) ^ ⌈a / h⌉₊ ≤ Real.exp (-(a / 2)) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : a ≤ (⌈a / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
    linarith
  have h3 := mul_inv_one_sub_exp_le hh hh1
  have h4 : 0 ≤ h * (1 - Real.exp (-(h / 2)))⁻¹ :=
    mul_nonneg hh.le (inv_nonneg.mpr (by linarith))
  have e : Real.exp (-(a / 2)) * Real.exp (-(a / 2)) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc h * ∑' j : ℕ, (if a < j * h then expPow q (j * h) else 0)
      ≤ h * (a ^ q * Real.exp (-(a / 2)) *
          (Real.exp (-(h / 2)) ^ ⌈a / h⌉₊ * (1 - Real.exp (-(h / 2)))⁻¹)) :=
        mul_le_mul_of_nonneg_left h1 hh.le
    _ = a ^ q * Real.exp (-(a / 2)) * Real.exp (-(h / 2)) ^ ⌈a / h⌉₊ *
          (h * (1 - Real.exp (-(h / 2)))⁻¹) := by ring
    _ ≤ a ^ q * Real.exp (-(a / 2)) * Real.exp (-(a / 2)) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hK0) h3 h4 (by positivity)
    _ = 3 * a ^ q * Real.exp (-a) := by linear_combination (3 * a ^ q) * e

/-- The tail series converges. -/
theorem summable_expTail (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    Summable (fun j : ℕ => if scaleU α N / 2 < topNode α N j then
      Real.exp (-topNode α N j) * topNode α N j ^ q else 0) :=
  (summable_expMoment hα hN q).of_nonneg_of_le
    (fun j => by
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (topNode_nonneg hα N j) q)
      · exact le_rfl)
    (fun j => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (topNode_nonneg hα N j) q))

theorem expTail_nonneg (hα : 0 < α) (N q : ℕ) : 0 ≤ expTail α N q :=
  mul_nonneg (inv_nonneg.mpr (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hα.le))
    (tsum_nonneg fun j => by
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (topNode_nonneg hα N j) q)
      · exact le_rfl)

/-- The tail bound `τ_q ≤ 3 (U/2)^q e^(−U/2)`, valid as soon as `U ≥ 4 q`. -/
theorem expTail_le (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hU : 4 * (q : ℝ) ≤ scaleU α N) :
    expTail α N q ≤ 3 * (scaleU α N / 2) ^ q * Real.exp (-(scaleU α N / 2)) := by
  have hL := scaleL_pos hα hN
  have hU0 := scaleU_pos hα hN
  have := tail_le q (inv_pos.mpr hL) (inv_le_one_of_one_le₀ (one_le_scaleL hα hα' hN))
    (by linarith : 0 < scaleU α N / 2) (by linarith : 2 * (q : ℝ) ≤ scaleU α N / 2)
  simpa only [expTail, topNode, expPow, div_eq_mul_inv] using this

/-- `τ_q = O(U^q e^(−U/2))`. -/
theorem isBigO_expTail (hα : 0 < α) (hα' : α < 1) (q : ℕ) :
    (fun N : ℕ => expTail α N q) =O[atTop]
      (fun N : ℕ => scaleU α N ^ q * Real.exp (-(scaleU α N / 2))) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_scaleU hα).eventually_ge_atTop (4 * (q : ℝ))] with N hN hU
  have hU0 := scaleU_pos hα hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (expTail_nonneg hα N q),
    abs_of_nonneg (by positivity)]
  calc expTail α N q ≤ 3 * (scaleU α N / 2) ^ q * Real.exp (-(scaleU α N / 2)) :=
        expTail_le hα hα' hN hU
    _ ≤ 3 * (scaleU α N ^ q * Real.exp (-(scaleU α N / 2))) := by
        rw [← mul_assoc]
        gcongr
        linarith

/-- `u^k e^(−u) ≤ (k + 2)! / u²` for `u > 0`. -/
private theorem pow_mul_exp_neg_le (k : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ k * Real.exp (-u) ≤ ((k + 2).factorial : ℝ) / u ^ 2 := by
  have h := Real.pow_div_factorial_le_exp u hu.le (k + 2)
  have hf : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hf] at h
  rw [le_div_iff₀ (by positivity)]
  have he : Real.exp (-u) * (Real.exp u * ((k + 2).factorial : ℝ)) =
      ((k + 2).factorial : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-u)).le
  rw [he] at h2
  calc u ^ k * Real.exp (-u) * u ^ 2 = Real.exp (-u) * u ^ (k + 2) := by ring
    _ ≤ _ := h2

/-- The tail bound in the form used for the top moments: `τ_q ≤ 12 (q + 2)! / U²`. -/
theorem expTail_le_inv_sq (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hU : 4 * (q : ℝ) ≤ scaleU α N) :
    expTail α N q ≤ 12 * ((q + 2).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ := by
  have hU0 := scaleU_pos hα hN
  have h1 := expTail_le hα hα' hN hU
  have h2 := pow_mul_exp_neg_le q (by positivity : 0 < scaleU α N / 2)
  have e : ((q + 2).factorial : ℝ) / (scaleU α N / 2) ^ 2 =
      4 * ((q + 2).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ := by
    ring
  rw [e] at h2
  calc expTail α N q ≤ 3 * ((scaleU α N / 2) ^ q * Real.exp (-(scaleU α N / 2))) := by
        rw [← mul_assoc]
        exact h1
    _ ≤ 3 * (4 * ((q + 2).factorial : ℝ) * (scaleU α N ^ 2)⁻¹) := by gcongr
    _ = 12 * ((q + 2).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ := by ring

/-! ## The top moments -/

/-- The termwise comparison of `M_q` with `R_q − (1 − α) R_(q+2) / (2U)`. -/
private theorem pointwise_bound (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) (q j : ℕ) :
    |(if j ∈ Finset.range (N + 1) then topRatio α N j * topNode α N j ^ q else 0) -
          Real.exp (-topNode α N j) * topNode α N j ^ q +
          (1 - α) / (2 * scaleU α N) *
            (Real.exp (-topNode α N j) * topNode α N j ^ (q + 2))| ≤
      8 / 3 / scaleU α N ^ 2 * (Real.exp (-topNode α N j) * topNode α N j ^ (q + 3)) +
        2 / scaleU α N ^ 2 * (Real.exp (-topNode α N j) * topNode α N j ^ (q + 4)) +
        2 * (if scaleU α N / 2 < topNode α N j then
          Real.exp (-topNode α N j) * topNode α N j ^ q else 0) +
        1 / (2 * scaleU α N) * (if scaleU α N / 2 < topNode α N j then
          Real.exp (-topNode α N j) * topNode α N j ^ (q + 2) else 0) := by
  have hx0 := topNode_nonneg hα N j
  have hU := scaleU_pos hα hN
  have hp : ∀ k, 0 ≤ Real.exp (-topNode α N j) * topNode α N j ^ k :=
    fun k => mul_nonneg (Real.exp_pos _).le (pow_nonneg hx0 k)
  have hT : ∀ k, 0 ≤ (if scaleU α N / 2 < topNode α N j then
      Real.exp (-topNode α N j) * topNode α N j ^ k else 0) := fun k => by
    split_ifs
    · exact hp k
    · exact le_rfl
  have hc0 : 0 ≤ (1 - α) / (2 * scaleU α N) := div_nonneg (by linarith) (by positivity)
  have hc1 : (1 - α) / (2 * scaleU α N) ≤ 1 / (2 * scaleU α N) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hV0 : 0 ≤ 8 / 3 / scaleU α N ^ 2 := by positivity
  have hV1 : 0 ≤ 2 / scaleU α N ^ 2 := by positivity
  have hK : 0 ≤ 1 / (2 * scaleU α N) := by positivity
  have h3 := mul_nonneg hV0 (hp (q + 3))
  have h4 := mul_nonneg hV1 (hp (q + 4))
  by_cases hj : 2 * j ≤ N
  · rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hexp := (topRatio_expansion hα hα' hN hj).2
    have e : topRatio α N j * topNode α N j ^ q - Real.exp (-topNode α N j) * topNode α N j ^ q +
          (1 - α) / (2 * scaleU α N) *
            (Real.exp (-topNode α N j) * topNode α N j ^ (q + 2)) =
        (topRatio α N j - Real.exp (-topNode α N j) *
          (1 - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N))) * topNode α N j ^ q := by
      ring
    have e2 : Real.exp (-topNode α N j) * (8 / 3 * topNode α N j ^ 3 + 2 * topNode α N j ^ 4) /
          scaleU α N ^ 2 * topNode α N j ^ q =
        8 / 3 / scaleU α N ^ 2 * (Real.exp (-topNode α N j) * topNode α N j ^ (q + 3)) +
          2 / scaleU α N ^ 2 * (Real.exp (-topNode α N j) * topNode α N j ^ (q + 4)) := by
      ring
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg hx0 q)]
    have hm := mul_le_mul_of_nonneg_right hexp (pow_nonneg hx0 q)
    rw [e2] at hm
    have := mul_nonneg hK (hT (q + 2))
    linarith [hT q]
  · have hlt : scaleU α N / 2 < topNode α N j := (half_lt_topNode_iff hα hN j).mpr (by omega)
    rw [ite_eq_left hlt, ite_eq_left hlt]
    have hm0 : 0 ≤ (if j ∈ Finset.range (N + 1) then topRatio α N j * topNode α N j ^ q
        else 0) := by
      split_ifs
      · exact mul_nonneg (topRatio_pos α N j).le (pow_nonneg hx0 q)
      · exact le_rfl
    have hm1 : (if j ∈ Finset.range (N + 1) then topRatio α N j * topNode α N j ^ q else 0) ≤
        Real.exp (-topNode α N j) * topNode α N j ^ q := by
      split_ifs with hjN
      · have hjN' : j ≤ N := by
          rw [Finset.mem_range] at hjN
          omega
        exact mul_le_mul_of_nonneg_right (topRatio_le_exp_neg hα hα' hN hjN') (pow_nonneg hx0 q)
      · exact hp q
    have h1 := mul_le_mul_of_nonneg_right hc1 (hp (q + 2))
    have h2 := mul_nonneg hc0 (hp (q + 2))
    rw [abs_le]
    constructor <;> linarith [hp q]

/-- `|M_q − R_q + (1 − α) R_(q+2) / (2U)|` is bounded by the third and fourth exponential moments
over `U²` and by the tails beyond `U/2`. -/
theorem abs_topMoment_sub_le (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    |topMoment α N q - expMoment α N q +
        (1 - α) / (2 * scaleU α N) * expMoment α N (q + 2)| ≤
      (8 / 3 * expMoment α N (q + 3) + 2 * expMoment α N (q + 4)) / scaleU α N ^ 2 +
        2 * expTail α N q + expTail α N (q + 2) / (2 * scaleU α N) := by
  have hLi := inv_pos.mpr (scaleL_pos hα hN)
  have hA := fun k => (summable_expMoment hα hN k).hasSum
  have hT := fun k => (summable_expTail hα hN k).hasSum
  have hm : HasSum (fun j : ℕ => if j ∈ Finset.range (N + 1) then
      topRatio α N j * topNode α N j ^ q else 0)
      (∑ j ∈ Finset.range (N + 1), topRatio α N j * topNode α N j ^ q) := by
    have e : ∑ j ∈ Finset.range (N + 1), (if j ∈ Finset.range (N + 1) then
        topRatio α N j * topNode α N j ^ q else 0) =
        ∑ j ∈ Finset.range (N + 1), topRatio α N j * topNode α N j ^ q :=
      Finset.sum_congr rfl fun j hj => ite_eq_left hj
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
  have hD := (hm.sub (hA q)).add ((hA (q + 2)).mul_left ((1 - α) / (2 * scaleU α N)))
  have hB := (((hA (q + 3)).mul_left (8 / 3 / scaleU α N ^ 2)).add
    ((hA (q + 4)).mul_left (2 / scaleU α N ^ 2))).add ((hT q).mul_left 2) |>.add
    ((hT (q + 2)).mul_left (1 / (2 * scaleU α N)))
  have hle := hasSum_le (fun j => (abs_le.mp (pointwise_bound hα hα' hN q j)).2) hD hB
  have hge := hasSum_le (fun j => (abs_le.mp (pointwise_bound hα hα' hN q j)).1) hB.neg hD
  have h1 := mul_le_mul_of_nonneg_left hle hLi.le
  have h2 := mul_le_mul_of_nonneg_left hge hLi.le
  simp only [topMoment, expMoment, expTail]
  rw [abs_le]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  constructor <;> linarith

/-- `M_q = q! − (1 − α) (q + 2)! / (2U) + O(U^(−2) + L^(−1))`. -/
theorem isBigO_topMoment (hα : 0 < α) (hα' : α < 1) (q : ℕ) :
    (fun N : ℕ => topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N))) =O[atTop]
      (fun N : ℕ => (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹) := by
  refine IsBigO.of_bound (50 * ((q + 4).factorial : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_scaleU hα).eventually_ge_atTop (4 * ((q : ℝ) + 2))] with N hN hU4
  have hU := scaleU_pos hα hN
  have hL := scaleL_pos hα hN
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hU1 : 1 ≤ scaleU α N := by linarith
  have hV0 : 0 ≤ (scaleU α N ^ 2)⁻¹ := by positivity
  have hW0 : 0 ≤ (scaleL α N)⁻¹ := by positivity
  have hF : 0 ≤ ((q + 4).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hV0 hW0)]
  have f0 : (q.factorial : ℝ) ≤ (q + 4).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have f2 : ((q + 2).factorial : ℝ) ≤ (q + 4).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have f3 : ((q + 3).factorial : ℝ) ≤ (q + 4).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hX := abs_le.mp (abs_topMoment_sub_le hα hα' hN q)
  have hR0 := abs_le.mp (abs_expMoment_sub_le hα hN q)
  have hR2 := abs_expMoment_sub_le hα hN (q + 2)
  have hR3 := expMoment_le hα hα' hN (q + 3)
  have hR4 := expMoment_le hα hα' hN (q + 4)
  have ht0 := expTail_le_inv_sq hα hα' hN (q := q) (by linarith)
  have ht2 : expTail α N (q + 2) ≤ 12 * ((q + 4).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ :=
    expTail_le_inv_sq hα hα' hN (q := q + 2) (by push_cast; linarith)
  have ht2' := expTail_nonneg hα N (q + 2)
  have b1 : (8 / 3 * expMoment α N (q + 3) + 2 * expMoment α N (q + 4)) / scaleU α N ^ 2 ≤
      14 * ((q + 4).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ := by
    calc (8 / 3 * expMoment α N (q + 3) + 2 * expMoment α N (q + 4)) / scaleU α N ^ 2
        = (8 / 3 * expMoment α N (q + 3) + 2 * expMoment α N (q + 4)) *
            (scaleU α N ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 14 * ((q + 4).factorial : ℝ) * (scaleU α N ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hV0
  have b3 : expTail α N (q + 2) / (2 * scaleU α N) ≤ expTail α N (q + 2) :=
    div_le_self ht2' (by linarith)
  have b4 : 2 * (q.factorial : ℝ) / scaleL α N ≤
      2 * ((q + 4).factorial : ℝ) * (scaleL α N)⁻¹ := by
    calc 2 * (q.factorial : ℝ) / scaleL α N = 2 * (q.factorial : ℝ) * (scaleL α N)⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ 2 * ((q + 4).factorial : ℝ) * (scaleL α N)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hW0
  have b5 : |(1 - α) / (2 * scaleU α N) * (expMoment α N (q + 2) - ((q + 2).factorial : ℝ))| ≤
      ((q + 4).factorial : ℝ) * (scaleL α N)⁻¹ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    have hc : (1 - α) / (2 * scaleU α N) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (1 - α) / (2 * scaleU α N) * |expMoment α N (q + 2) - ((q + 2).factorial : ℝ)|
        ≤ 1 / 2 * (2 * ((q + 2).factorial : ℝ) / scaleL α N) :=
          mul_le_mul hc hR2 (abs_nonneg _) (by norm_num)
      _ = ((q + 2).factorial : ℝ) * (scaleL α N)⁻¹ := by ring
      _ ≤ ((q + 4).factorial : ℝ) * (scaleL α N)⁻¹ := mul_le_mul_of_nonneg_right f2 hW0
  have b5' := abs_le.mp b5
  have e : topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N)) =
      (topMoment α N q - expMoment α N q +
          (1 - α) / (2 * scaleU α N) * expMoment α N (q + 2)) +
        (expMoment α N q - q.factorial) -
        (1 - α) / (2 * scaleU α N) * (expMoment α N (q + 2) - ((q + 2).factorial : ℝ)) := by
    ring
  have g1 := mul_le_mul_of_nonneg_right f2 hV0
  have g2 := mul_nonneg hF hW0
  have g3 := mul_nonneg hF hV0
  rw [e, abs_le]
  constructor <;> linarith [hX.1, hX.2, hR0.1, hR0.2, b5'.1, b5'.2]

/-- The exponential moments are within `2 q! / L` of `q!`, their tails beyond `U/2` are
`O(U^q e^(−U/2))`, and the top moments satisfy
`M_q = q! − (1 − α) (q + 2)! / (2U) + O(U^(−2) + L^(−1))`. -/
theorem moments' (α : ℝ) (hα : 0 < α) (hα' : α < 1) (q : ℕ) :
    (∀ N : ℕ, 1 ≤ N →
      |expMoment α N q - (q.factorial : ℝ)| ≤ 2 * (q.factorial : ℝ) / scaleL α N) ∧
    (fun N : ℕ => expTail α N q) =O[atTop]
      (fun N : ℕ => scaleU α N ^ q * Real.exp (-(scaleU α N / 2))) ∧
    (fun N : ℕ => topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N))) =O[atTop]
      (fun N : ℕ => (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹) :=
  ⟨fun _ hN => abs_expMoment_sub_le hα hN q, isBigO_expTail hα hα' q, isBigO_topMoment hα hα' q⟩

end OptimalApproximantsOq6MultipleZeros.ThmBProof
