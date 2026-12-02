/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
import OptimalApproximantsOq6MultipleZeros.Support
public import OptimalApproximantsOq6MultipleZeros.CA01.Trial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The doubling criterion

The normal equations say that the weighted residual coefficients satisfy the conjugate
recurrence of `f`. The conjugate reverse of `f` has the same modulus as `f` on the unit
circle. Since the weight varies slowly, the product of the conjugate reverse with the
residual has small absolute coefficient sum, and the maximum principle for `f` times the
residual gives uniform convergence away from the zeros of `f`.
-/

public section

open Polynomial Filter
open scoped BigOperators Topology ComplexConjugate

namespace OptimalApproximantsOq6MultipleZeros.CA01Proof

open Support

/-- The conjugate reverse `∑ conj (f_i) X ^ (d - i)`. -/
private noncomputable def conjReverse (f : Poly) : Poly :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial (f.natDegree - i) (conj (f.coeff i))

private theorem norm_eval_conjReverse (f : Poly) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(conjReverse f).eval z‖ = ‖f.eval z‖ := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have h : (conjReverse f).eval z = z ^ f.natDegree * conj (f.eval z) := by
    rw [conjReverse, eval_finsetSum, eval_eq_sum_range, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ f.natDegree := by
      rw [Finset.mem_range] at hi
      omega
    rw [eval_monomial, map_mul, map_pow]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi'
    rw [hm, Nat.add_sub_cancel_left, pow_add]
    have : z ^ i * conj z ^ i = 1 := by rw [← mul_pow, hzz, one_pow]
    linear_combination (-(conj (f.coeff i)) * z ^ m) * this
  rw [h, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj]

private theorem conjReverse_mul_coeff (f r : Poly) (k : ℕ) :
    (conjReverse f * r).coeff k = ∑ i ∈ Finset.range (f.natDegree + 1),
      if f.natDegree - i ≤ k then conj (f.coeff i) * r.coeff (k - (f.natDegree - i)) else 0 := by
  rw [conjReverse, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · rfl
  · rw [mul_zero]

/-- Slowly vanishing multipliers kill bounded sums that vanish termwise. -/
private theorem tendsto_sum_mul {a : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {m : ℕ → ℕ} {B : ℝ}
    (ha0 : ∀ n j, 0 ≤ a n j) (hB : ∀ n, ∑ j ∈ Finset.range (m n), a n j ≤ B)
    (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 0)) (he0 : ∀ j, 0 ≤ e j)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (m n), e j * a n j) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => ha0 0 j).trans (hB 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hδ))
  have hprefix : Tendsto (fun n => ∑ j ∈ Finset.range M, e j * a n j) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range M) fun j (_ : j ∈ Finset.range M) =>
      (ha j).const_mul (e j)
    simpa using this
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hprefix.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hnn : 0 ≤ ∑ j ∈ Finset.range (m n), e j * a n j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (he0 j) (ha0 n j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hterm : ∑ j ∈ Finset.range (m n), e j * a n j ≤
      ∑ j ∈ Finset.range (m n), ((if j < M then e j * a n j else 0) +
        ε / (2 * (B + 1)) * a n j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact le_add_of_nonneg_right (mul_nonneg hδ.le (ha0 n j))
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (hM j (not_lt.mp hj)).le (ha0 n j)
  have hhead : ∑ j ∈ Finset.range (m n), (if j < M then e j * a n j else 0) ≤
      ∑ j ∈ Finset.range M, e j * a n j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun j _ _ => mul_nonneg (he0 j) (ha0 n j)
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
  have htail : ε / (2 * (B + 1)) * ∑ j ∈ Finset.range (m n), a n j ≤ ε / 2 := by
    calc
      _ ≤ ε / (2 * (B + 1)) * (B + 1) :=
        mul_le_mul_of_nonneg_left ((hB n).trans (by linarith)) hδ.le
      _ = ε / 2 := by field_simp
  linarith [hn₀ n hn]

private theorem coeff_sq_le {ω : Weight} (hω : ∀ k, 0 < ω k) (p : Poly) (j : ℕ) :
    ‖p.coeff j‖ ^ 2 ≤ (ω j)⁻¹ * energy ω p := by
  have h : ω j * ‖p.coeff j‖ ^ 2 ≤ energy ω p := by
    by_cases hj : j ∈ p.support
    · exact Finset.single_le_sum (f := fun k => ω k * ‖p.coeff k‖ ^ 2)
        (fun k _ => mul_nonneg (hω k).le (sq_nonneg _)) hj
    · rw [notMem_support_iff.mp hj, norm_zero]
      have := energy_nonneg ω (fun k => (hω k).le) p
      simpa using this
  rw [← div_eq_inv_mul, le_div_iff₀ (hω j), mul_comm]
  exact h

private theorem wiener_sq_le {ω : Weight} (hω : ∀ k, 0 < ω k) (p : Poly) {N : ℕ}
    (hN : p.natDegree ≤ N) : wienerNorm p ^ 2 ≤ recip ω N * energy ω p := by
  refine (wiener_sq_le_reciprocal_mul_energy ω hω p).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg ω (fun k => (hω k).le) p)
  exact Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range (Nat.lt_succ_of_le hN))
    fun k _ _ => (inv_pos.mpr (hω k)).le

private theorem adjacent_iterate {ω : Weight} (hω : ∀ k, 0 < ω k) (hr : AdjacentRatio ω)
    (i : ℕ) : Tendsto (fun l => ω (l + i) / ω l) atTop (𝓝 1) := by
  induction i with
  | zero =>
    refine tendsto_const_nhds.congr fun l => ?_
    rw [add_zero, div_self (hω l).ne']
  | succ i ih =>
    have h1 := ((hr.comp (tendsto_add_atTop_nat i)).inv₀ one_ne_zero).mul ih
    rw [inv_one, one_mul] at h1
    refine h1.congr fun l => ?_
    have ha := (hω (l + i)).ne'
    have hb := (hω l).ne'
    simp only [Function.comp_apply, inv_div]
    rw [add_assoc]
    field_simp

/-- The absolute coefficient sum of the conjugate reverse times the residual tends to zero
when the reciprocal sums diverge. -/
private theorem tendsto_wienerNorm_conjReverse {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ}
    (hD1 : 1 ≤ D) (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    (hr : AdjacentRatio ω) {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hdiv : ReciprocalDiverges ω) {q : ℕ → Poly} (hq : OptimalSequence ω f q) :
    Tendsto (fun n => wienerNorm (conjReverse f * residual f (q n))) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_energy_mul_recip_le hω hD1 hD hf hi
  set d := f.natDegree with hd
  let c (n j : ℕ) : ℂ := (residual f (q n)).coeff j
  have hdeg (n : ℕ) : (residual f (q n)).natDegree ≤ n + d :=
    natDegree_residual_le f (q n) n (hq n).1
  have hEK (n : ℕ) : energy ω (residual f (q n)) * recip ω (n + d) ≤ K := hK n (q n) (hq n)
  have hE0 (n : ℕ) : 0 ≤ energy ω (residual f (q n)) :=
    energy_nonneg ω (fun k => (hω k).le) _
  have hrecip : Tendsto (fun n => recip ω (n + d)) atTop atTop :=
    hdiv.comp (tendsto_add_atTop_nat d)
  have hE : Tendsto (fun n => energy ω (residual f (q n))) atTop (𝓝 0) := by
    refine squeeze_zero hE0 (fun n => (le_div_iff₀ (recip_pos hω _)).mpr (hEK n)) ?_
    exact hrecip.const_div_atTop K
  have hc (j : ℕ) : Tendsto (fun n => ‖c n j‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt ((ω j)⁻¹ * energy ω (residual f (q n))))
        atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hE.const_mul (ω j)⁻¹)
      rwa [mul_zero, Real.sqrt_zero] at this
    exact squeeze_zero (fun n => norm_nonneg _)
      (fun n => Real.le_sqrt_of_sq_le (coeff_sq_le hω _ j)) h1
  have hwiener (n : ℕ) : wienerNorm (residual f (q n)) ≤ Real.sqrt K := by
    refine Real.le_sqrt_of_sq_le ((wiener_sq_le hω _ (hdeg n)).trans ?_)
    rw [mul_comm]
    exact hEK n
  -- uniform smallness of the top coefficients
  have htop (n j : ℕ) (hj : n < j) (hj' : j ≤ n + d) :
      ‖c n j‖ ≤ Real.sqrt (2 * D * K / ((n : ℝ) + 1)) := by
    refine Real.le_sqrt_of_sq_le ((coeff_sq_le hω _ j).trans ?_)
    have h1 := index_mul_inv_le hω hD1 hD j
    have hW : 0 < (ω j)⁻¹ := inv_pos.mpr (hω j)
    have hjn : (n : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have hmono := recip_mono hω hj'
    rw [le_div_iff₀ (by positivity)]
    have e1 : (ω j)⁻¹ * ((n : ℝ) + 1) ≤ 2 * D * recip ω (n + d) := by nlinarith
    calc
      (ω j)⁻¹ * energy ω (residual f (q n)) * ((n : ℝ) + 1) =
          (ω j)⁻¹ * ((n : ℝ) + 1) * energy ω (residual f (q n)) := by ring
      _ ≤ 2 * D * recip ω (n + d) * energy ω (residual f (q n)) :=
        mul_le_mul_of_nonneg_right e1 (hE0 n)
      _ = 2 * D * (energy ω (residual f (q n)) * recip ω (n + d)) := by ring
      _ ≤ 2 * D * K := mul_le_mul_of_nonneg_left (hEK n) (by linarith)
  have htoplim : Tendsto (fun n : ℕ => Real.sqrt (2 * D * K / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (Real.continuous_sqrt.tendsto _).comp (h1.const_div_atTop (2 * D * K))
    rwa [Real.sqrt_zero] at this
  -- the three parts of the bound
  let head (n : ℕ) : ℝ := ∑ k ∈ Finset.range d, ∑ i ∈ Finset.range (d + 1),
    ‖f.coeff i‖ * ‖c n (k - (d - i))‖
  let mid (n : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 1), ‖f.coeff i‖ *
    ∑ l ∈ Finset.range (n + 1), |1 - ω (l + i) / ω l| * ‖c n (l + i)‖
  let tail (n : ℕ) : ℝ := ∑ _l ∈ Finset.range d, ∑ i ∈ Finset.range (d + 1),
    ‖f.coeff i‖ * Real.sqrt (2 * D * K / ((n : ℝ) + 1))
  have hhead : Tendsto head atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range d) fun k (_ : k ∈ Finset.range d) =>
      tendsto_finsetSum (Finset.range (d + 1)) fun i (_ : i ∈ Finset.range (d + 1)) =>
        (hc (k - (d - i))).const_mul ‖f.coeff i‖
    simpa [head] using this
  have hmid : Tendsto mid atTop (𝓝 0) := by
    have key (i : ℕ) : Tendsto (fun n => ∑ l ∈ Finset.range (n + 1),
        |1 - ω (l + i) / ω l| * ‖c n (l + i)‖) atTop (𝓝 0) := by
      refine tendsto_sum_mul (B := Real.sqrt K) (fun n j => norm_nonneg _) (fun n => ?_)
        (fun j => hc (j + i)) (fun j => abs_nonneg _) ?_
      · refine le_trans ?_ (hwiener n)
        refine le_trans (le_of_eq ?_) (sum_norm_coeff_le (residual f (q n))
          ((Finset.range (n + 1)).image (· + i)))
        rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
      · have := ((adjacent_iterate hω hr i).const_sub 1).abs
        rwa [sub_self, abs_zero] at this
    have := tendsto_finsetSum (Finset.range (d + 1)) fun i (_ : i ∈ Finset.range (d + 1)) =>
      (key i).const_mul ‖f.coeff i‖
    simpa [mid] using this
  have htail : Tendsto tail atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range d) fun k (_ : k ∈ Finset.range d) =>
      tendsto_finsetSum (Finset.range (d + 1)) fun i (_ : i ∈ Finset.range (d + 1)) =>
        htoplim.const_mul ‖f.coeff i‖
    simpa [tail] using this
  have hsum := (hhead.add hmid).add htail
  rw [add_zero, add_zero] at hsum
  refine squeeze_zero (fun n => wienerNorm_nonneg _) (fun n => ?_) hsum
  have hrevdeg : (conjReverse f).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hprod : (conjReverse f * residual f (q n)).natDegree ≤ d + (n + 1) + d - 1 + 0 := by
    refine natDegree_mul_le.trans ?_
    have := hdeg n
    omega
  rw [wienerNorm_eq_range _ _ hprod, show d + (n + 1) + d - 1 + 0 + 1 = d + (n + 1) + d by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hshift (l : ℕ) : (conjReverse f * residual f (q n)).coeff (d + l) =
      ∑ i ∈ Finset.range (d + 1), conj (f.coeff i) * c n (l + i) := by
    rw [conjReverse_mul_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [← hd, ite_eq_left (by omega), show d + l - (d - i) = l + i by omega]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [conjReverse_mul_coeff]
    refine norm_sum_le_of_le _ fun i _ => ?_
    split_ifs
    · rw [norm_mul, Complex.norm_conj]
    · rw [norm_zero]
      positivity
  · change _ ≤ ∑ i ∈ Finset.range (d + 1), ‖f.coeff i‖ *
      ∑ l ∈ Finset.range (n + 1), |1 - ω (l + i) / ω l| * ‖c n (l + i)‖
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl' : l ≤ n := by
      rw [Finset.mem_range] at hl
      omega
    have hrec := (hq n).recurrence (fun k => (hω k).le) hl'
    have he : (conjReverse f * residual f (q n)).coeff (d + l) =
        ∑ i ∈ Finset.range (d + 1),
          conj (f.coeff i) * (((1 - ω (l + i) / ω l : ℝ) : ℂ) * c n (l + i)) := by
      rw [hshift, ← sub_zero (∑ i ∈ Finset.range (d + 1), conj (f.coeff i) * c n (l + i)),
        ← mul_zero ((ω l : ℂ)⁻¹), ← hrec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (residual f (q n)).coeff (l + i) = c n (l + i) from rfl]
      push_cast
      ring
    rw [he]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  · refine Finset.sum_le_sum fun l hl => ?_
    rw [add_assoc, hshift]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hj : n + 1 + l + i ≤ n + d
    · exact htop n _ (by omega) hj
    · have : c n (n + 1 + l + i) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg n) (by omega))
      rw [this, norm_zero]
      exact Real.sqrt_nonneg _

/-- Maximum principle step: a sup bound for `f` times a polynomial on the closed disk. -/
private theorem norm_mul_eval_le (f r : Poly) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f.eval z * r.eval z‖ ≤ wienerNorm (conjReverse f * r) := by
  have hdiff : DiffContOnCl ℂ (fun w => f.eval w * r.eval w) (Metric.ball 0 1) :=
    (f.differentiable.mul r.differentiable).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff ?_ ?_
  · intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [norm_mul, ← norm_eval_conjReverse f hw, ← norm_mul, ← eval_mul]
    exact norm_eval_le_wiener _ _ hw.le
  · rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hz

private theorem compactConvergence_of_tendsto_mul {f : Poly} {q : ℕ → Poly} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n z, ‖z‖ ≤ 1 → ‖f.eval z * (residual f (q n)).eval z‖ ≤ b n) :
    CompactConvergence f q := by
  intro K hK hKf
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne f.continuous.norm.continuousOn
  have hδ : 0 < ‖f.eval w‖ := norm_pos_iff.mpr (hKf w hw).2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds (mul_pos hε hδ))] with n hn z hz
  rw [dist_zero_left]
  have h1 := h n z (hKf z hz).1
  rw [norm_mul] at h1
  have h2 : ‖f.eval w‖ ≤ ‖f.eval z‖ := hmin hz
  have h3 : ‖f.eval w‖ * ‖(residual f (q n)).eval z‖ < ε * ‖f.eval w‖ :=
    ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1).trans_lt hn
  rw [mul_comm ε] at h3
  exact lt_of_mul_lt_mul_left h3 hδ.le

theorem compactConvergence_of_diverges {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ}
    (hD1 : 1 ≤ D) (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    (hr : AdjacentRatio ω) {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hdiv : ReciprocalDiverges ω) {q : ℕ → Poly} (hq : OptimalSequence ω f q) :
    CompactConvergence f q :=
  compactConvergence_of_tendsto_mul
    (tendsto_wienerNorm_conjReverse hω hD1 hD hr hf hi hdiv hq)
    fun _ _ hz => norm_mul_eval_le f _ hz

theorem recip_bounded_of_not_diverges {ω : Weight} (hω : ∀ k, 0 < ω k)
    (h : ¬ ReciprocalDiverges ω) : ∃ B, ∀ N, recip ω N ≤ B := by
  rcases tendsto_atTop_of_monotone (recip_mono hω) with h' | ⟨B, hB⟩
  · exact absurd h' h
  · exact ⟨B, fun N => (recip_mono hω).ge_of_tendsto hB N⟩

theorem compactConvergence_of_exterior {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ}
    (hD1 : 1 ≤ D) (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    (hr : AdjacentRatio ω) {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hb : NoBoundaryZero f) (hdiv : ¬ ReciprocalDiverges ω) {q : ℕ → Poly}
    (hq : OptimalSequence ω f q) : CompactConvergence f q := by
  obtain ⟨B, hB⟩ := recip_bounded_of_not_diverges hω hdiv
  have hE := tendsto_energy_of_exterior hω hD1 hD hr hf hi hb hB hq
  have hlim : Tendsto (fun n => wienerNorm f * Real.sqrt (B * energy ω (residual f (q n))))
      atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto _).comp (hE.const_mul B)).const_mul (wienerNorm f)
    rwa [mul_zero, Real.sqrt_zero, mul_zero] at this
  refine compactConvergence_of_tendsto_mul hlim fun n z hz => ?_
  rw [norm_mul]
  have hw : wienerNorm (residual f (q n)) ≤ Real.sqrt (B * energy ω (residual f (q n))) := by
    refine Real.le_sqrt_of_sq_le
      ((wiener_sq_le hω _ (natDegree_residual_le f (q n) n (hq n).1)).trans ?_)
    exact mul_le_mul_of_nonneg_right (hB _) (energy_nonneg ω (fun k => (hω k).le) _)
  exact mul_le_mul (norm_eval_le_wiener f z hz) ((norm_eval_le_wiener _ z hz).trans hw)
    (norm_nonneg _) (wienerNorm_nonneg _)

/-- Necessity: at a boundary root, convergence at the origin forces divergence of the
reciprocal sums. No doubling is needed. -/
theorem diverges_of_compactConvergence {ω : Weight} (hω : NormalizedPositive ω) {f : Poly}
    (hi : NoInteriorZero f) {q : ℕ → Poly} (hq : OptimalSequence ω f q)
    (hc : CompactConvergence f q) (hb : ¬ NoBoundaryZero f) : ReciprocalDiverges ω := by
  have hpos := hω.2
  have hnn := fun k => (hpos k).le
  obtain ⟨z, hz, hfz⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ f.eval z = 0 := by
    unfold NoBoundaryZero at hb
    push Not at hb
    exact hb
  have h0 := (compact_convergence_at_zero f q hi hc).norm
  rw [norm_zero] at h0
  have hE : Tendsto (fun n => energy ω (residual f (q n))) atTop (𝓝 0) := by
    refine h0.congr fun n => ?_
    rw [← coeff_zero_eq_eval_zero, ← (hq n).energy_eq hnn hω.1, Complex.norm_real,
      Real.norm_of_nonneg (energy_nonneg ω hnn _)]
  change Tendsto (recip ω) atTop atTop
  refine tendsto_atTop_atTop_of_monotone (recip_mono hpos) fun b => ?_
  have hb1 : 0 < |b| + 1 := by positivity
  obtain ⟨n, hn⟩ := (hE.eventually (gt_mem_nhds (inv_pos.mpr hb1))).exists
  refine ⟨n + f.natDegree, ?_⟩
  have h1 := boundary_energy_obstruction ω hpos f (q n) z hz hfz
  have h2 : ∑ k ∈ (residual f (q n)).support, (ω k)⁻¹ ≤ recip ω (n + f.natDegree) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (supp_subset_range (Nat.lt_succ_of_le (natDegree_residual_le f (q n) n (hq n).1)))
      fun k _ _ => (inv_pos.mpr (hpos k)).le
  have h3 : 1 ≤ recip ω (n + f.natDegree) * energy ω (residual f (q n)) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (energy_nonneg ω hnn _))
  have hS := recip_pos hpos (n + f.natDegree)
  have h4 : recip ω (n + f.natDegree) * energy ω (residual f (q n)) ≤
      recip ω (n + f.natDegree) * (|b| + 1)⁻¹ := mul_le_mul_of_nonneg_left hn.le hS.le
  have h5 : |b| + 1 ≤ recip ω (n + f.natDegree) := by
    have := h3.trans h4
    rwa [← div_eq_mul_inv, le_div_iff₀ hb1, one_mul] at this
  linarith [le_abs_self b]

/-- The doubling criterion for every optimal sequence. -/
theorem criterion {ω : Weight} {f : Poly} (hω : NormalizedPositive ω) (hr : AdjacentRatio ω)
    (hD : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal ω f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ ReciprocalDiverges ω := by
  obtain ⟨D, hD1, hD⟩ := hD
  refine ⟨exists_optimalSequence ω (fun k => (hω.2 k).le) f, fun q hq => ⟨fun hc => ?_, ?_⟩⟩
  · by_cases hb : NoBoundaryZero f
    · exact Or.inl hb
    · exact Or.inr (diverges_of_compactConvergence hω hi hq hc hb)
  · intro h
    by_cases hdiv : ReciprocalDiverges ω
    · exact compactConvergence_of_diverges hω.2 hD1 hD hr hf hi hdiv hq
    · exact compactConvergence_of_exterior hω.2 hD1 hD hr hf hi (h.resolve_right hdiv) hdiv hq

end OptimalApproximantsOq6MultipleZeros.CA01Proof
