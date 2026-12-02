/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Riemann sums of step functions by dominated convergence

A finite sum `h * ∑ F i` is the integral over the positive half line of the step
function with the value `F i` on `[i h, (i + 1) h)`. A pointwise limit of the step
functions under an integrable bound therefore gives the limit of the sums.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

/-- The step function with value `F i` on `[i h, (i + 1) h)` for `i < m`. -/
private noncomputable def step (h : ℝ) (m : ℕ) (F : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h)).indicator (fun _ => F i) x

private theorem step_eq {h : ℝ} (hh : 0 < h) (m : ℕ) (F : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    step h m F x = if ⌊x / h⌋₊ < m then F ⌊x / h⌋₊ else 0 := by
  classical
  have key (i : ℕ) : x ∈ Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h) ↔ ⌊x / h⌋₊ = i := by
    rw [Nat.floor_eq_iff (div_nonneg hx hh.le), mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh]
  simp only [step, indicator_apply, key]
  rw [Finset.sum_ite_eq]
  simp

private theorem measurable_step (h : ℝ) (m : ℕ) (F : ℕ → ℝ) : Measurable (step h m F) := by
  unfold step
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator measurableSet_Ico

private theorem integral_step {h : ℝ} (hh : 0 < h) (m : ℕ) (F : ℕ → ℝ) :
    ∫ x in Ioi (0 : ℝ), step h m F x = h * ∑ i ∈ Finset.range m, F i := by
  unfold step
  rw [← integral_Ici_eq_integral_Ioi, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico]
    have hs : Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h) ∩ Ici 0 =
        Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h) := by
      apply inter_eq_left.mpr
      intro x hx
      exact (mul_nonneg (Nat.cast_nonneg i) hh.le).trans hx.1
    rw [hs, Real.volume_real_Ico_of_le (by nlinarith), smul_eq_mul]
    ring
  · intro i _
    refine (integrable_indicator_iff measurableSet_Ico).mpr ?_
    refine integrableOn_const ?_ (by simp)
    rw [Measure.restrict_apply measurableSet_Ico]
    exact ((measure_mono inter_subset_left).trans_lt measure_Ico_lt_top).ne

/-- Sums with a mesh converge to the integral of the pointwise limit, under an
integrable bound on each mesh interval. -/
theorem tendsto_step_sum {h : ℕ → ℝ} {m : ℕ → ℕ} {F : ℕ → ℕ → ℝ} {D f : ℝ → ℝ}
    (hh : ∀ᶠ N in atTop, 0 < h N) (hD : IntegrableOn D (Ioi 0)) (hD0 : ∀ x, 0 < x → 0 ≤ D x)
    (hb : ∀ᶠ N in atTop, ∀ i < m N, ∀ x : ℝ, 0 < x → (i : ℝ) * h N ≤ x →
      x < ((i : ℝ) + 1) * h N → |F N i| ≤ D x)
    (hf : ∀ x : ℝ, 0 < x → Tendsto
      (fun N => if ⌊x / h N⌋₊ < m N then F N ⌊x / h N⌋₊ else 0) atTop (𝓝 (f x))) :
    Tendsto (fun N => h N * ∑ i ∈ Finset.range (m N), F N i) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have hlim : Tendsto (fun N => ∫ x in Ioi (0 : ℝ), step (h N) (m N) (F N) x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun N => (measurable_step _ _ _).aestronglyMeasurable) ?_ hD ?_
    · filter_upwards [hh, hb] with N hN hbN
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      rw [step_eq hN _ _ (le_of_lt hx), Real.norm_eq_abs]
      split_ifs with hm
      · have hx' : 0 ≤ x / h N := div_nonneg (le_of_lt hx) hN.le
        exact hbN _ hm x hx ((le_div_iff₀ hN).mp (Nat.floor_le hx'))
          ((div_lt_iff₀ hN).mp (Nat.lt_floor_add_one _))
      · rw [abs_zero]
        exact hD0 x hx
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      refine (hf x hx).congr' ?_
      filter_upwards [hh] with N hN
      rw [step_eq hN _ _ (le_of_lt hx)]
  refine hlim.congr' ?_
  filter_upwards [hh] with N hN
  exact integral_step hN _ _

theorem integrableOn_exp_mul_pow (q : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ q) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (q : ℝ) + 1) (by positivity)
  simpa using h

theorem integral_exp_mul_pow (q : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ q = (q.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (q : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa using h.symm

/-- The common integrable bound. -/
theorem integrableOn_bound (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * ((1 + x) ^ 4 * Real.exp (-x))) (Ioi 0) := by
  have h := ((((integrableOn_exp_mul_pow 0).add ((integrableOn_exp_mul_pow 1).const_mul 4)).add
    ((integrableOn_exp_mul_pow 2).const_mul 6)).add
      ((integrableOn_exp_mul_pow 3).const_mul 4)).add (integrableOn_exp_mul_pow 4)
  refine (h.const_mul C).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

end OptimalApproximantsOq6MultipleZeros.CA02Proof
