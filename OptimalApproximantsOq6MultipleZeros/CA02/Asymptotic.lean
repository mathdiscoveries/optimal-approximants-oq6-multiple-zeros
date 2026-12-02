/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
import OptimalApproximantsOq6MultipleZeros.Support
import OptimalApproximantsOq6MultipleZeros.CA02.Gram
import OptimalApproximantsOq6MultipleZeros.CA02.Sums
import OptimalApproximantsOq6MultipleZeros.CA02.Kernel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The endpoint asymptotic, cyclicity and the Wiener norm of the cubic residuals
-/

public section

open Filter Polynomial Matrix
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros.CA02Proof

open Support

private theorem shift_tendsto : Tendsto (fun n : ℕ => n + 3) atTop atTop :=
  tendsto_add_atTop_nat 3

private theorem node_self {N : ℕ} (hN : 1 ≤ N) : node N N = 2 / 5 * (N : ℝ) ^ (2 / 5 : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (N : ℝ) = (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hN']
    norm_num
  have h3 := (Real.rpow_pos_of_pos hN' (3 / 5)).ne'
  rw [node, div_eq_iff (scale_pos hN).ne', scale]
  linear_combination h

private theorem tendsto_natRpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ s) atTop atTop :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).comp shift_tendsto

private theorem tendsto_node_self : Tendsto (fun n : ℕ => node (n + 3) (n + 3)) atTop atTop := by
  refine ((tendsto_natRpow (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2 / 5)).congr fun n => ?_
  rw [node_self (by omega)]

/-- The kernel coefficients divided by the square of the top node converge to the last
column of the inverse limiting Gram matrix. -/
private theorem tendsto_kernel (κ : ℕ → Fin 3 → ℂ)
    (h : ∀ n, ∀ i : Fin 3, ∑ l : Fin 3, ((moment (n + 3) (i + l) : ℝ) : ℂ) * κ n l =
      ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ (i : ℕ)) (l : Fin 3) :
    Tendsto (fun n => κ n l / ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ 2) atTop
      (𝓝 ((gramInv : Matrix (Fin 3) (Fin 3) ℂ) l 2)) := by
  let A (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i l => ((moment (n + 3) (i + l) : ℝ) : ℂ)
  let U (n : ℕ) : ℂ := ((node (n + 3) (n + 3) : ℝ) : ℂ)
  let v (n : ℕ) : Fin 3 → ℂ := fun i => U n ^ (i : ℕ) / U n ^ 2
  have hA : Tendsto A atTop (𝓝 gram) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
    have hm := (tendsto_moment (q := i + l) (by omega)).comp shift_tendsto
    have := (Complex.continuous_ofReal.tendsto _).comp hm
    simpa [A, gram, Function.comp_def] using this
  have hdet : Tendsto (fun n => (A n).det) atTop (𝓝 (4 : ℂ)) := by
    rw [← gram_det (K := ℂ)]
    exact ((continuous_id.matrix_det).tendsto _).comp hA
  have hdet0 : ∀ᶠ n in atTop, (A n).det ≠ 0 := hdet.eventually_ne (by norm_num)
  have hAinv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 gramInv) := by
    rw [← gram_inv (K := ℂ)]
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    refine Tendsto.smul ?_ (((continuous_id.matrix_adjugate).tendsto _).comp hA)
    have := hdet.inv₀ (by norm_num)
    rwa [gram_det]
  have hUtop := tendsto_node_self
  have hUinv : Tendsto (fun n => (U n)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto _).comp hUtop.inv_tendsto_atTop
    simpa [U, Function.comp_def] using this
  have hU0 : ∀ᶠ n in atTop, U n ≠ 0 := by
    filter_upwards [hUtop.eventually_gt_atTop 0] with n hn
    exact Complex.ofReal_ne_zero.mpr hn.ne'
  have hv : Tendsto v atTop (𝓝 ![0, 0, 1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have := hUinv.pow 2
      simpa [v, div_eq_mul_inv] using this
    · refine Tendsto.congr' (f₁ := fun n => (U n)⁻¹) ?_ (by simpa using hUinv)
      filter_upwards [hU0] with n hn
      simp only [v]
      field_simp
    · refine Tendsto.congr' (f₁ := fun _ => (1 : ℂ)) ?_ (by simp)
      filter_upwards [hU0] with n hn
      simp only [v]
      field_simp
  have hprod : Tendsto (fun n => (A n)⁻¹ *ᵥ v n) atTop (𝓝 (gramInv *ᵥ ![0, 0, 1])) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun l _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hAinv i) l).mul (tendsto_pi_nhds.mp hv l)
  have hl := tendsto_pi_nhds.mp hprod l
  have hval : (gramInv *ᵥ ![0, 0, 1] : Fin 3 → ℂ) l = (gramInv : Matrix (Fin 3) (Fin 3) ℂ) l 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hval] at hl
  refine hl.congr' ?_
  filter_upwards [hdet0] with n hn
  have hsys : A n *ᵥ (fun l => κ n l / U n ^ 2) = v n := by
    funext i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, v]
    rw [← h n i, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.one_mulVec]

/-- The exact leading asymptotic of the signed residual at `-1`. -/
theorem cubicAsymptotic {q : ℕ → Poly} (hq : OptimalSequence cubicWeight cubic q) :
    CubicAsymptotic q := by
  choose κ hκ hsys using fun n => exists_kernel (hq n)
  have hK := tendsto_kernel κ hsys
  have hT (l : Fin 3) : Tendsto (fun n => ((altMoment (n + 3) l : ℝ) : ℂ)) atTop
      (𝓝 (((if (l : ℕ) = 0 then 1 / 2 else 0 : ℝ) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_altMoment (l := l) (by omega)).comp shift_tendsto)
  have hsum : Tendsto (fun n => 4 * ∑ l : Fin 3,
      κ n l / ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ 2 * ((altMoment (n + 3) l : ℝ) : ℂ)) atTop
      (𝓝 1) := by
    have := (tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
      (hK l).mul (hT l)).const_mul 4
    refine this.trans (le_of_eq ?_)
    congr 1
    simp only [Fin.sum_univ_three]
    simp [gramInv]
    norm_num
  refine hsum.congr fun n => ?_
  have hN : 1 ≤ n + 3 := by omega
  have hN' : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by exact_mod_cast hN
  have hdeg : (residual cubic (q n)).natDegree ≤ n + 3 := by
    have := natDegree_residual_le cubic (q n) n (hq n).1
    rwa [natDegree_cubic] at this
  have hend := endpoint_eq hdeg (κ n) (hκ n)
  change _ = (-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) /
    (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)
  rw [hend]
  have hden : (2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) =
      node (n + 3) (n + 3) ^ 2 / (4 * scale (n + 3)) := by
    have hs := scale_pos hN
    have hp : ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (3 / 5 : ℝ) =
        (((n + 3 : ℕ) : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := by
      rw [← Real.rpow_add hN', ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
      norm_num
    rw [eq_div_iff (by positivity), node_self hN, scale, mul_pow, ← hp]
    ring
  rw [hden]
  have hs : ((scale (n + 3) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hN).ne'
  have hnode : 0 < node (n + 3) (n + 3) := div_pos hN' (scale_pos hN)
  have hU : ((node (n + 3) (n + 3) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnode.ne'
  simp only [Fin.sum_univ_three]
  push_cast
  field_simp

/-- The modulus of the residual at `-1` tends to infinity. -/
theorem tendsto_norm_eval {q : ℕ → Poly} (hq : OptimalSequence cubicWeight cubic q) :
    Tendsto (fun n => ‖(residual cubic (q n)).eval (-1)‖) atTop atTop := by
  have h1 : Tendsto (fun n => ‖(-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) /
      (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)‖) atTop (𝓝 1) := by
    have := (cubicAsymptotic hq).norm
    rwa [norm_one] at this
  have h2 := (tendsto_natRpow (by norm_num : (0 : ℝ) < 1 / 5)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2 / 125)
  refine (h1.pos_mul_atTop one_pos h2).congr fun n => ?_
  have hp : 0 < (2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by positivity
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hp.le, div_mul_cancel₀ _ hp.ne']

theorem tendsto_wienerNorm {q : ℕ → Poly} (hq : OptimalSequence cubicWeight cubic q) :
    Tendsto (fun n => wienerNorm (residual cubic (q n))) atTop atTop :=
  tendsto_atTop_mono (fun n => norm_eval_le_wiener _ _ (by simp)) (tendsto_norm_eval hq)

/-- The minimal energy tends to zero. -/
theorem tendsto_energy {q : ℕ → Poly} (hq : OptimalSequence cubicWeight cubic q) :
    Tendsto (fun n => energy cubicWeight (residual cubic (q n))) atTop (𝓝 0) := by
  choose κ hκ hsys using fun n => exists_kernel (hq n)
  have hK := tendsto_kernel κ hsys
  have hterm (l : Fin 3) : Tendsto (fun n => top (n + 3) (n + 3) / scale (n + 3) *
      node (n + 3) (n + 3) ^ (2 + (l : ℕ))) atTop (𝓝 0) := by
    have hexp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 + (l : ℕ))).comp
      (tendsto_natRpow (by norm_num : (0 : ℝ) < 2 / 5))).const_mul ((2 / 5 : ℝ) ^ (2 + (l : ℕ)))
    have hs : Tendsto (fun n => (scale (n + 3))⁻¹) atTop (𝓝 0) :=
      (tendsto_scale.comp shift_tendsto).inv_tendsto_atTop
    have := hexp.mul hs
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have h0 : ((0 : ℕ) : ℝ) ^ (2 / 5 : ℝ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [node_self (by omega), top, ite_eq_left le_rfl, Nat.sub_self, h0, zero_sub, mul_pow]
    simp only [Function.comp_apply]
    ring
  have hlim : Tendsto (fun n => ∑ l : Fin 3,
      κ n l / ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ 2 *
        ((top (n + 3) (n + 3) / scale (n + 3) * node (n + 3) (n + 3) ^ (2 + (l : ℕ)) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
      (hK l).mul ((Complex.continuous_ofReal.tendsto _).comp (hterm l))
    simpa [Function.comp_def] using this
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  refine hnorm.congr fun n => ?_
  have he := (hq n).energy_eq (fun k => (cubic_weight_positive k).le) cubic_weight_normalized.1
  have hc := hκ n (n + 3) le_rfl
  rw [Nat.sub_self, ← he] at hc
  have hnode : 0 < node (n + 3) (n + 3) :=
    div_pos (by exact_mod_cast (by omega : 0 < n + 3)) (scale_pos (by omega))
  have hU : ((node (n + 3) (n + 3) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnode.ne'
  have hsum : ∑ l : Fin 3, κ n l / ((node (n + 3) (n + 3) : ℝ) : ℂ) ^ 2 *
      ((top (n + 3) (n + 3) / scale (n + 3) * node (n + 3) (n + 3) ^ (2 + (l : ℕ)) : ℝ) : ℂ) =
      ((energy cubicWeight (residual cubic (q n)) : ℝ) : ℂ) := by
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    rw [pow_add]
    field_simp
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg
    (energy_nonneg _ (fun k => (cubic_weight_positive k).le) _)]

theorem cubic_cyclic : Cyclic cubicWeight cubic := by
  intro ε hε
  obtain ⟨q, hq⟩ := exists_optimalSequence cubicWeight
    (fun k => (cubic_weight_positive k).le) cubic
  obtain ⟨n, hn⟩ := ((tendsto_energy hq).eventually (gt_mem_nhds hε)).exists
  exact ⟨q n, hn⟩

/-- The square-root window condition for the cubic weight. -/
theorem cubic_sqrtWindow : SqrtWindow cubicWeight := by
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 5 : ℝ) -
      ((n - Nat.sqrt n : ℕ) : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(1 / 10) : ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine Eventually.of_forall fun n => sub_nonneg.mpr ?_
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) (by norm_num)
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hs : 2 * Nat.sqrt n ≤ n := by
        have h1 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
        have h2 := Nat.sqrt_le n
        nlinarith
      have hk : (n : ℝ) / 4 ≤ ((n - Nat.sqrt n : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : n ≤ (n - Nat.sqrt n) * 4)
      have hkpos : (0 : ℝ) < ((n - Nat.sqrt n : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hk
      have ht := rpow_tangent hkpos hn'.le
      have hc : (n : ℝ) - ((n - Nat.sqrt n : ℕ) : ℝ) = Nat.sqrt n := by
        rw [Nat.cast_sub (Nat.sqrt_le_self n)]
        ring
      rw [hc] at ht
      have hslope : ((n - Nat.sqrt n : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) ≤
          4 * (n : ℝ) ^ (-(3 / 5) : ℝ) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hk (by norm_num)).trans ?_
        rw [Real.div_rpow hn'.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (4 : ℝ) ^ (-(-(3 / 5)) : ℝ) ≤ 4 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      have hsq : ((Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.nat_sqrt_le_real_sqrt
      have hmul : ((n - Nat.sqrt n : ℕ) : ℝ) ^ (-(3 / 5) : ℝ) * (Nat.sqrt n : ℝ) ≤
          4 * (n : ℝ) ^ (-(3 / 5) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hslope hsq (Nat.cast_nonneg _) (by positivity)
      rw [mul_assoc 4, ← Real.rpow_add hn'] at hmul
      norm_num at hmul ht ⊢
      have hpos : 0 < (n : ℝ) ^ (-(1 / 10) : ℝ) := by positivity
      norm_num at hpos
      linarith
  have := (Real.continuous_exp.tendsto _).comp hdiff.neg
  rw [neg_zero, Real.exp_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, cubicWeight]
  rw [← Real.exp_sub]
  congr 1
  ring

end OptimalApproximantsOq6MultipleZeros.CA02Proof
