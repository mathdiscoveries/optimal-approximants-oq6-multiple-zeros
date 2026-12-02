/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Main
public import OptimalApproximantsOq6MultipleZeros.PolynomialDensity
import OptimalApproximantsOq6MultipleZeros.Support
import OptimalApproximantsOq6MultipleZeros.SupportingLemmas
import OptimalApproximantsOq6MultipleZeros.Lemma11
import OptimalApproximantsOq6MultipleZeros.Lemma12
import OptimalApproximantsOq6MultipleZeros.Lemma13
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Filter Polynomial
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros

theorem residual_eval_at_root (f q : Poly) (z : ℂ) (hz : f.eval z = 0) :
    (residual f q).eval z = 1 :=
  Support.residual_eval_at_root f q z hz

theorem energy_nonneg (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (p : Poly) :
    0 ≤ energy ω p :=
  Support.energy_nonneg ω hω p

theorem norm_eval_le_wiener (p : Poly) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ wienerNorm p :=
  Support.norm_eval_le_wiener p z hz

theorem wiener_sq_le_reciprocal_mul_energy (ω : Weight) (hω : ∀ k, 0 < ω k)
    (p : Poly) : wienerNorm p ^ 2 ≤ (∑ k ∈ p.support, (ω k)⁻¹) * energy ω p :=
  Support.wiener_sq_le_reciprocal_mul_energy ω hω p

/-- A boundary zero forces a quantitative lower bound for every competitor.
The sum over support can be enlarged to the entire inverse-weight sum. -/
theorem boundary_energy_obstruction (ω : Weight) (hω : ∀ k, 0 < ω k)
    (f q : Poly) (z : ℂ) (hz : ‖z‖ = 1) (hf : f.eval z = 0) :
    1 ≤ (∑ k ∈ (residual f q).support, (ω k)⁻¹) * energy ω (residual f q) :=
  Support.boundary_energy_obstruction ω hω f q z hz hf

theorem not_cyclic_of_boundary_of_summable (ω : Weight) (hω : ∀ k, 0 < ω k)
    (hs : Summable fun k => (ω k)⁻¹) (f : Poly) (z : ℂ) (hz : ‖z‖ = 1)
    (hf : f.eval z = 0) : ¬ Cyclic ω f := by
  let S := ∑' k, (ω k)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun k => inv_nonneg.mpr (hω k).le
  have hpos : 0 < S + 1 := by positivity
  intro hc
  obtain ⟨q, hq⟩ := hc (S + 1)⁻¹ (inv_pos.mpr hpos)
  have hm : (∑ k ∈ (residual f q).support, (ω k)⁻¹) ≤ S :=
    hs.sum_le_tsum _ (fun k _ => inv_nonneg.mpr (hω k).le)
  have he := energy_nonneg ω (fun k => (hω k).le) (residual f q)
  apply lt_irrefl (1 : ℝ)
  calc
    1 ≤ (∑ k ∈ (residual f q).support, (ω k)⁻¹) * energy ω (residual f q) :=
      boundary_energy_obstruction ω hω f q z hz hf
    _ ≤ (S + 1) * energy ω (residual f q) :=
      mul_le_mul_of_nonneg_right (hm.trans (le_add_of_nonneg_right zero_le_one)) he
    _ < (S + 1) * (S + 1)⁻¹ := mul_lt_mul_of_pos_left hq hpos
    _ = 1 := mul_inv_cancel₀ hpos.ne'

theorem compact_convergence_at_zero (f : Poly) (q : ℕ → Poly)
    (hf : NoInteriorZero f) (hc : CompactConvergence f q) :
    Tendsto (fun n => (residual f (q n)).eval 0) atTop (𝓝 0) :=
  Support.compact_convergence_at_zero f q hf hc

theorem constant_one_optimal (ω : Weight) (hω : ∀ k, 0 ≤ ω k) :
    OptimalSequence ω 1 (fun _ => 1) := by
  intro n
  refine ⟨by simp, fun p _ => ?_⟩
  simpa [residual, energy] using energy_nonneg ω hω (residual 1 p)

theorem constant_one_converges : CompactConvergence 1 (fun _ => 1) := by
  intro K _ _
  simp only [residual, mul_one, sub_self, eval_zero]
  exact tendsto_const_nhds.tendstoUniformlyOn_const K

theorem cubic_boundary_value (q : Poly) : (residual cubic q).eval 1 = 1 := by
  apply residual_eval_at_root
  simp [cubic]

theorem cubic_weight_positive (k : ℕ) : 0 < cubicWeight k :=
  Support.cubic_weight_positive k

theorem cubic_weight_normalized : NormalizedPositive cubicWeight :=
  Support.cubic_weight_normalized

theorem cubic_weight_antitone : Antitone cubicWeight :=
  Support.cubic_weight_antitone

theorem cubic_reciprocal_diverges : ReciprocalDiverges cubicWeight :=
  Support.cubic_reciprocal_diverges


/-- The polynomial multiples of `f` are dense among all complex coefficient
sequences of finite weighted square norm. `HasSum` certifies convergence of
the squared error as well as its value. -/
def HardyCyclic (ω : Weight) (f : Poly) : Prop :=
  ∀ a : ℕ → ℂ, Summable (fun k => ω k * ‖a k‖ ^ 2) →
    ∀ ε : ℝ, 0 < ε → ∃ (q : Poly) (E : ℝ), E < ε ∧
      HasSum (fun k => ω k * ‖a k - (q * f).coeff k‖ ^ 2) E

private theorem hasSum_energy (ω : Weight) (p : Poly) :
    HasSum (fun k => ω k * ‖p.coeff k‖ ^ 2) (energy ω p) := by
  apply hasSum_sum_of_ne_finset_zero (s := p.support)
  intro k hk
  simp [notMem_support_iff.mp hk]

/-- Truncation on a finite set gives an arbitrarily small weighted tail. -/
private theorem exists_polynomial_approx (ω : Weight) (a : ℕ → ℂ)
    (ha : Summable (fun k => ω k * ‖a k‖ ^ 2)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (p : Poly) (E : ℝ), E < δ ∧ HasSum (fun k => ω k * ‖a k - p.coeff k‖ ^ 2) E := by
  classical
  let u := fun k => ω k * ‖a k‖ ^ 2
  have hu : HasSum u (∑' k, u k) := ha.hasSum
  have hlim : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, u k) atTop (𝓝 (∑' k, u k)) := hu
  obtain ⟨s, hs⟩ := (hlim.eventually (lt_mem_nhds (show (∑' k, u k) - δ < ∑' k, u k by linarith))).exists
  let p : Poly := ∑ k ∈ s, monomial k (a k)
  have hc (k : ℕ) : p.coeff k = if k ∈ s then a k else 0 := by
    classical
    simp [p, finsetSum_coeff, coeff_monomial]
  have hh : HasSum (fun k => if k ∈ s then u k else 0) (∑ k ∈ s, u k) := by
    have head : HasSum (fun k => if k ∈ s then u k else 0)
        (∑ k ∈ s, if k ∈ s then u k else 0) :=
      hasSum_sum_of_ne_finset_zero (s := s) (fun k hk => by simp [hk])
    simpa using head
  refine ⟨p, (∑' k, u k) - ∑ k ∈ s, u k, ?_, ?_⟩
  · change (∑' k, u k) - δ < ∑ k ∈ s, u k at hs
    linarith
  · apply (hu.sub hh).congr_fun
    intro k
    by_cases hk : k ∈ s <;> simp [u, hc, hk]

/-- Polynomial targets suffice for density in the full weighted coefficient space. -/
theorem hardyCyclic_iff_polynomial_density (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (f : Poly) :
    HardyCyclic ω f ↔ ∀ (p : Poly) (ε : ℝ), 0 < ε →
      ∃ q : Poly, energy ω (p - q * f) < ε := by
  constructor
  · intro hc p ε hε
    obtain ⟨q, E, he, hs⟩ := hc p.coeff (hasSum_energy ω p).summable ε hε
    have hh : HasSum (fun k => ω k * ‖p.coeff k - (q*f).coeff k‖ ^ 2)
        (energy ω (p - q*f)) := by simpa using hasSum_energy ω (p-q*f)
    exact ⟨q, (hh.unique hs).trans_lt he⟩
  · intro hp a ha ε hε
    have hδ : 0 < ε / 4 := by linarith
    obtain ⟨p, A, hA, hsum⟩ := exists_polynomial_approx ω a ha _ hδ
    obtain ⟨q, hq⟩ := hp p _ hδ
    have hB := hasSum_energy ω (p - q*f)
    let err := fun k => ω k * ‖a k - (q*f).coeff k‖ ^ 2
    have bound (k : ℕ) : err k ≤ 2 * (ω k * ‖a k - p.coeff k‖ ^ 2) +
        2 * (ω k * ‖(p - q*f).coeff k‖ ^ 2) := by
      simp only [err, coeff_sub]
      have ht := dist_triangle (a k) (p.coeff k) ((q*f).coeff k)
      simp only [dist_eq_norm] at ht
      have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
      have h := sq_nonneg (‖a k - p.coeff k‖ - ‖p.coeff k - (q*f).coeff k‖)
      calc
        _ ≤ ω k * (2 * ‖a k - p.coeff k‖ ^ 2 + 2 * ‖p.coeff k - (q*f).coeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (hω k)
        _ = _ := by ring
    have hmajor := (hsum.mul_left 2).add (hB.mul_left 2)
    have herr : Summable err :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hω k) (sq_nonneg _)) bound hmajor.summable
    refine ⟨q, ∑' k, err k, ?_, herr.hasSum⟩
    have hle := herr.tsum_le_tsum bound hmajor.summable
    rw [hmajor.tsum_eq] at hle
    linarith

/-- For a positive nonincreasing weight, approximating the constant one
is equivalent to density of polynomial multiples in the full weighted space. -/
theorem cyclic_iff_hardyCyclic (ω : Weight) (hω : ∀ k, 0 < ω k)
    (ha : Antitone ω) (f : Poly) : Cyclic ω f ↔ HardyCyclic ω f :=
  (cyclic_iff_polynomial_density ω (fun k => (hω k).le) ha f).trans
    (hardyCyclic_iff_polynomial_density ω (fun k => (hω k).le) f).symm

theorem cubic_cyclic_iff_hardyCyclic : Cyclic cubicWeight cubic ↔ HardyCyclic cubicWeight cubic :=
  cyclic_iff_hardyCyclic cubicWeight cubic_weight_positive cubic_weight_antitone cubic

/-- The ratio of the weights at the endpoints of `[j, 2j]` is unbounded. -/
theorem cubicWeight_not_doubling : ¬ Doubling cubicWeight :=
  Support.cubicWeight_not_doubling

/-! ### Non-vacuity of the hypotheses -/

theorem constant_weight_normalizedPositive : NormalizedPositive (fun _ => 1) :=
  ⟨rfl, fun _ => one_pos⟩

theorem constant_weight_adjacentRatio : AdjacentRatio (fun _ => 1) := by
  simp [AdjacentRatio]

theorem constant_weight_doubling : Doubling (fun _ => 1) :=
  ⟨1, le_rfl, fun _ _ _ _ => by simp⟩

theorem one_sub_X_ne_zero : (1 - X : Poly) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem one_sub_X_noInteriorZero : NoInteriorZero (1 - X) := by
  intro z hz h
  rw [eval_sub, eval_one, eval_X, sub_eq_zero] at h
  rw [← h, norm_one] at hz
  exact lt_irrefl _ hz

/-- The constant weight one and `1 - X`, which has a zero on the unit circle and none inside,
satisfy every hypothesis of `doubling_criterion`. -/
theorem doubling_criterion_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω)
      (_ : Doubling ω) (_ : f ≠ 0) (_ : NoInteriorZero f), True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, constant_weight_adjacentRatio,
    constant_weight_doubling, one_sub_X_ne_zero, one_sub_X_noInteriorZero, trivial⟩

/-- `1 - X` is a nonzero polynomial, the only hypothesis of `optimal_existsUnique`. -/
theorem optimal_existsUnique_nonvacuous : ∃ (f : Poly) (_ : f ≠ 0), True :=
  ⟨1 - X, one_sub_X_ne_zero, trivial⟩

/-- The constant weight one satisfies every hypothesis of `all_polynomials_criterion`. -/
theorem all_polynomials_criterion_nonvacuous :
    ∃ (ω : Weight) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω) (_ : Doubling ω), True :=
  ⟨fun _ => 1, constant_weight_normalizedPositive, constant_weight_adjacentRatio,
    constant_weight_doubling, trivial⟩

/-- The exponent two and `1 - X`, which has a zero on the unit circle and none inside,
satisfy every hypothesis of `power_weight_criterion`. -/
theorem power_weight_criterion_nonvacuous :
    ∃ (_ : ℝ) (f : Poly) (_ : f ≠ 0) (_ : NoInteriorZero f), True :=
  ⟨2, 1 - X, one_sub_X_ne_zero, one_sub_X_noInteriorZero, trivial⟩

/-! ### Affirmative and negative tests of the definitions -/

/-- The zero multiplier leaves the residual one. -/
theorem residual_zero_ne_zero : residual cubic 0 ≠ 0 := by
  simp [residual]

/-- The energy of one is the weight at zero. -/
theorem energy_one (ω : Weight) : energy ω 1 = ω 0 := by
  have h : (1 : Poly).support = {0} := by
    rw [← C_1]
    exact support_C one_ne_zero
  rw [energy, h]
  simp

theorem energy_one_ne_zero : energy (fun _ => 1) 1 ≠ 0 := by
  rw [energy_one]
  exact one_ne_zero

theorem wienerNorm_one_ne_zero : wienerNorm 1 ≠ 0 := by
  have h : (1 : Poly).support = {0} := by
    rw [← C_1]
    exact support_C one_ne_zero
  rw [wienerNorm, h]
  simp

/-- For `f = 1` the constant one is optimal at degree zero. -/
theorem isOptimal_one : IsOptimal (fun _ => 1) 1 0 1 :=
  constant_one_optimal _ (fun _ => zero_le_one) 0

/-- For `f = 1` the zero polynomial has energy one, while the minimum is zero. -/
theorem not_isOptimal_zero : ¬ IsOptimal (fun _ => 1) 1 0 0 := by
  intro h
  have h1 := h.2 1 (by simp)
  have h2 : residual 1 0 = 1 := by simp [residual]
  have h3 : energy (fun _ => 1) (residual 1 1) = 0 := by simp [residual, energy]
  rw [h2, h3, energy_one] at h1
  linarith

theorem not_optimalSequence_zero : ¬ OptimalSequence (fun _ => 1) 1 (fun _ => 0) :=
  fun h => not_isOptimal_zero (h 0)

/-- For `f = 1` every optimal sequence has zero energy. -/
theorem forOptimal_energy_zero :
    ForOptimal (fun _ => 1) 1 fun q => ∀ n, energy (fun _ => 1) (residual 1 (q n)) = 0 := by
  refine ⟨⟨_, constant_one_optimal _ fun _ => zero_le_one⟩, fun q hq n => ?_⟩
  have h1 := (hq n).2 1 (by simp)
  have h2 : energy (fun _ => 1) (residual 1 1) = 0 := by simp [residual, energy]
  rw [h2] at h1
  exact le_antisymm h1 (energy_nonneg _ (fun _ => zero_le_one) _)

/-- The constant one is an optimal sequence for `f = 1`, so not all of them start at zero. -/
theorem not_forOptimal_zero : ¬ ForOptimal (fun _ => 1) 1 fun q => q 0 = 0 := by
  intro h
  exact one_ne_zero (h.2 _ (constant_one_optimal _ fun _ => zero_le_one))

theorem not_normalizedPositive_two : ¬ NormalizedPositive (fun _ => 2) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-- The adjacent ratios of `2 ^ k` are one half. -/
theorem not_adjacentRatio_two_pow : ¬ AdjacentRatio (fun k => 2 ^ k) := by
  intro h
  have h1 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 1) := by
    refine Tendsto.congr (fun k => ?_) h
    change (2 : ℝ) ^ k / 2 ^ (k + 1) = 1 / 2
    rw [pow_succ, div_mul_cancel_left₀ (by positivity), one_div]
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at h2

/-- The reciprocals of `2 ^ k` have a convergent sum. -/
theorem not_reciprocalDiverges_two_pow : ¬ ReciprocalDiverges (fun k => 2 ^ k) := by
  intro h
  have h1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 2) := by
    have h2 := hasSum_geometric_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    rw [one_div, inv_pow]
  exact not_tendsto_nhds_of_tendsto_atTop h 2 h1

/-- The only zero of `X - 2` is two. -/
theorem noBoundaryZero_X_sub_two : NoBoundaryZero (X - 2) := by
  intro z hz h
  rw [eval_sub, eval_X, eval_ofNat, sub_eq_zero] at h
  rw [h] at hz
  norm_num at hz

theorem not_noBoundaryZero_one_sub_X : ¬ NoBoundaryZero (1 - X) :=
  fun h => h 1 norm_one (by simp)

theorem not_noInteriorZero_X : ¬ NoInteriorZero X :=
  fun h => h 0 (by simp) (by simp)

/-- For `f = 1` and the zero sequence the residual is the constant one. -/
theorem not_compactConvergence_zero : ¬ CompactConvergence 1 (fun _ => 0) := by
  intro h
  have h1 := (h {0} isCompact_singleton (by simp)).tendsto_at (Set.mem_singleton 0)
  simp only [residual, zero_mul, sub_zero, eval_one] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem cubic_ne_one : cubic ≠ 1 := by
  intro h
  have h1 := congrArg (eval 1) h
  simp [cubic] at h1

theorem constant_weight_sqrtWindow : SqrtWindow (fun _ => 1) := by
  simp [SqrtWindow]

/-- For `2 ^ n` the window ratio is `2 ^ √n`, at least two from `n = 1` on. -/
theorem not_sqrtWindow_two_pow : ¬ SqrtWindow (fun k => 2 ^ k) := by
  intro h
  have h1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ 2 ^ n / 2 ^ (n - Nat.sqrt n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    refine pow_le_pow_right₀ one_le_two ?_
    have h2 : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
    omega
  have h3 := ge_of_tendsto h h1
  norm_num at h3

/-- The constant multipliers chosen here give a signed residual equal to its model. -/
theorem cubicAsymptotic_model : CubicAsymptotic fun n =>
    C ((1 - (-1) ^ (n + 3) * (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)) / 8) := by
  refine Tendsto.congr (f₁ := fun _ => (1 : ℂ)) (fun n => ?_) tendsto_const_nhds
  have hpos : 0 < (2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have hne : (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsq : ((-1 : ℂ) ^ (n + 3)) * (-1) ^ (n + 3) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [residual, cubic, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  rw [eq_comm, div_eq_one_iff_eq hne]
  linear_combination
    (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) * hsq

/-- The zero sequence has residual one, whose ratio to the model tends to zero. -/
theorem not_cubicAsymptotic_zero : ¬ CubicAsymptotic fun _ => 0 := by
  intro h
  have h1 := h.norm
  rw [norm_one] at h1
  have hg : Tendsto (fun n : ℕ => (2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ))
      atTop atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 3)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2 / 125)
  have h2 : Tendsto (fun n : ℕ => ((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ))⁻¹)
      atTop (𝓝 1) := by
    refine h1.congr fun n => ?_
    have hpos : 0 < (2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by positivity
    simp only [residual, zero_mul, sub_zero, eval_one, mul_one]
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, one_div]
  exact zero_ne_one (tendsto_nhds_unique hg.inv_tendsto_atTop h2)

/-! ## Revision 2026-12-01: witnesses and definition tests -/

/-- `m = 3` and `α = 2/5` satisfy every hypothesis of `endpoint_two_term` and `threshold`. -/
theorem endpoint_two_term_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : ℝ) (_ : 0 < α) (_ : α < 1), True :=
  ⟨3, by norm_num, 2 / 5, by norm_num, by norm_num, trivial⟩

/-- `m = 3` and `α = 2/5` satisfy every hypothesis of `threshold`. -/
theorem threshold_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : ℝ) (_ : 0 < α) (_ : α < 1), True :=
  ⟨3, by norm_num, 2 / 5, by norm_num, by norm_num, trivial⟩

/-- `α = 2/5` and `N = 1` satisfy every hypothesis of `top_weight`. -/
theorem top_weight_nonvacuous :
    ∃ (α : ℝ) (_ : 0 < α) (_ : α < 1) (N : ℕ) (_ : 1 ≤ N), True :=
  ⟨2 / 5, by norm_num, by norm_num, 1, le_rfl, trivial⟩

/-- `α = 2/5` and `q = 0` satisfy every hypothesis of `moments`. -/
theorem moments_nonvacuous : ∃ (α : ℝ) (_ : 0 < α) (_ : α < 1) (_q : ℕ), True :=
  ⟨2 / 5, by norm_num, by norm_num, 0, trivial⟩

theorem scaleU_half_hundred : scaleU (1 / 2) 100 = 5 := by
  have h : ((100 : ℕ) : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [scaleU, h, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  norm_num

/-- For every `l`, the value `α = 1/2`, `N = 100` (so `U = 5`) and the bound `B = l!` satisfy
every hypothesis of the first part of `alternating`. -/
theorem alternating_bound_nonvacuous (l : ℕ) :
    ∃ (α : ℝ) (_ : 0 < α) (_ : α < 1) (N : ℕ) (_ : 20 ≤ N) (_ : 1 ≤ scaleU α N) (B : ℝ),
      ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B := by
  refine ⟨1 / 2, by norm_num, by norm_num, 100, by norm_num, by rw [scaleU_half_hundred]; norm_num,
    l.factorial, fun x hx => ?_⟩
  rw [scaleU_half_hundred] at hx
  have hx0 : 0 ≤ x := by linarith
  have h := Real.pow_div_factorial_le_exp x hx0 l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [div_le_iff₀ hf] at h
  calc x ^ l * Real.exp (-x) ≤ Real.exp x * l.factorial * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = l.factorial := by rw [mul_comm (Real.exp x), mul_assoc, ← Real.exp_add]; simp

/-! ### Affirmative and negative tests of the 2026-12-01 definitions -/

/-- The cubic weight is the stretched exponential weight at `α = 2/5`. -/
theorem cubicWeight_eq_stretchedWeight : cubicWeight = stretchedWeight (2 / 5) := rfl

/-- The cubic is `(1 − X)^3`. -/
theorem cubic_eq_onePow : cubic = onePow 3 := rfl

theorem stretchedWeight_zero (α : ℝ) (hα : 0 < α) : stretchedWeight α 0 = 1 := by
  simp [stretchedWeight, Real.zero_rpow hα.ne']

/-- For the cubic, the leading term is `(2/125) N^(1/5)`. -/
theorem endpointLead_cubic (N : ℕ) :
    endpointLead 3 (2 / 5) N = 2 / 125 * (N : ℝ) ^ (1 / 5 : ℝ) := by
  rw [endpointLead, show ((3 : ℕ) : ℝ) * (2 / 5) - 1 = 1 / 5 by norm_num]
  norm_num [Nat.factorial]
  ring

/-- For the cubic, `c₁ = 6/5`. -/
theorem endpointSecond_cubic : endpointSecond 3 (2 / 5) = 6 / 5 := by
  norm_num [endpointSecond]

/-- For the cubic, `c₁/U = 3 N^(−2/5)`. -/
theorem endpointSecond_div_scaleU_cubic (N : ℕ) (hN : 1 ≤ N) :
    endpointSecond 3 (2 / 5) / scaleU (2 / 5) N = 3 * (N : ℝ) ^ (-(2 / 5) : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [endpointSecond_cubic, scaleU, Real.rpow_neg hN'.le]
  have : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hN' _
  field_simp
  norm_num

/-- For `m = 1`, the leading term is `α N^(α−1)/2` and `c₁ = 1 − α`. -/
theorem endpointLead_one (α : ℝ) (N : ℕ) :
    endpointLead 1 α N = α * (N : ℝ) ^ (α - 1) / 2 := by
  simp [endpointLead]

theorem endpointSecond_one (α : ℝ) : endpointSecond 1 α = 1 - α := by
  norm_num [endpointSecond]

/-- For `m = 2` the leading term is negative. -/
theorem endpointLead_two_neg (α : ℝ) (hα : 0 < α) (N : ℕ) (hN : 1 ≤ N) :
    endpointLead 2 α N < 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < α ^ 2 * (N : ℝ) ^ ((2 : ℝ) * α - 1) := by positivity
  have key : endpointLead 2 α N = -(α ^ 2 * (N : ℝ) ^ ((2 : ℝ) * α - 1)) / 2 := by
    simp [endpointLead]
  rw [key]
  linarith

theorem topRatio_zero (α : ℝ) (N : ℕ) : topRatio α N 0 = 1 := by
  simp [topRatio, topExponent]

/-- The node of `j = N` (the coefficient `k = 0`) is `U`. -/
theorem topNode_self (α : ℝ) (hα : 0 < α) (N : ℕ) (hN : 1 ≤ N) : topNode α N N = scaleU α N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < scaleL α N := div_pos (Real.rpow_pos_of_pos hN' _) hα
  rw [topNode, div_eq_iff hL.ne', scaleU, scaleL]
  field_simp
  rw [← Real.rpow_add hN']
  norm_num

theorem factorialHankel_two_zero :
    factorialHankel 2 0 = !![1, 1, 2; 1, 2, 6; 2, 6, 24] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [factorialHankel, Nat.factorial]

/-- At `N = 0` the alternating sum is `0^l`. -/
theorem topAlternating_zero (α : ℝ) (l : ℕ) :
    topAlternating α 0 l = if l = 0 then 1 else 0 := by
  rcases l with _ | l <;> simp [topAlternating, topRatio, topExponent, topNode]

/-- `G` is not the identity matrix. -/
theorem factorialHankel_one_ne_one : factorialHankel 1 0 ≠ 1 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [factorialHankel, Nat.factorial] at this

/-- `(1 − X)^2` is not `1 − X^2`. -/
theorem onePow_two_ne : onePow 2 ≠ 1 - X ^ 2 := by
  intro h
  have := congrArg (fun p : Poly => p.coeff 1) h
  simp [onePow, sub_sq, coeff_X, coeff_one] at this

/-! ### Witnesses with the exact binders, and further definition tests -/

/-- Every exponent `0 < α < 1` and every `l` meet the leading hypotheses of `alternating`. -/
theorem alternating_nonvacuous : ∃ (α : ℝ) (_ : 0 < α) (_ : α < 1) (_l : ℕ), True :=
  ⟨1 / 2, by norm_num, by norm_num, 0, trivial⟩

/-- Every size `s` is allowed in `laguerre_entries`. -/
theorem laguerre_entries_nonvacuous : ∃ (_s : ℕ), True := ⟨2, trivial⟩

theorem scaleL_half_one : scaleL (1 / 2) 1 = 2 := by norm_num [scaleL]

/-- `L` is `N^(1−α)/α`, not `N^(1−α)` (the `1/α` is kept). -/
theorem scaleL_half_one_ne : scaleL (1 / 2) 1 ≠ 1 := by rw [scaleL_half_one]; norm_num

/-- `U` is `α N^α`, not `N^α`. -/
theorem scaleU_half_one_ne : scaleU (1 / 2) 1 ≠ 1 := by norm_num [scaleU]

/-- `c₁` for the cubic is not `3/5` (the factor `m` is kept). -/
theorem endpointSecond_cubic_ne : endpointSecond 3 (2 / 5) ≠ 3 / 5 := by
  norm_num [endpointSecond]

/-- For `m = 1`, `α = 1/2`, `N = 1` the leading term is `1/4`, not `1/2` (the `2` is kept). -/
theorem endpointLead_one_half_ne : endpointLead 1 (1 / 2) 1 ≠ 1 / 2 := by
  norm_num [endpointLead]

/-- The weight at `k = 1` is `e^(−1)`, not `1`. -/
theorem stretchedWeight_half_one_ne : stretchedWeight (1 / 2) 1 ≠ 1 := by
  simp [stretchedWeight, Real.exp_eq_one_iff]

theorem topExponent_half_one_one : topExponent (1 / 2) 1 1 = 1 := by
  norm_num [topExponent, Real.zero_rpow]

/-- `ψ(N) = N^α`, not `0`. -/
theorem topExponent_half_one_one_ne : topExponent (1 / 2) 1 1 ≠ 0 := by
  rw [topExponent_half_one_one]; norm_num

/-- `b_N = e^(−1)` here, not `1`. -/
theorem topRatio_half_one_one_ne : topRatio (1 / 2) 1 1 ≠ 1 := by
  rw [topRatio, topExponent_half_one_one, Ne, Real.exp_eq_one_iff]; norm_num

/-- `x_1 = 1/L = 1/2` here, not `1`. -/
theorem topNode_half_one_one_ne : topNode (1 / 2) 1 1 ≠ 1 := by
  rw [topNode, scaleL_half_one]; norm_num

theorem topNode_half_one (j : ℕ) : topNode (1 / 2) 1 j = j / 2 := by
  rw [topNode, scaleL_half_one]

/-- `M_0 = (1 + e^(−1))/2` at `α = 1/2`, `N = 1`. -/
theorem topMoment_half_one_zero : topMoment (1 / 2) 1 0 = (1 + Real.exp (-1)) / 2 := by
  rw [topMoment, scaleL_half_one, Finset.sum_range_succ, Finset.sum_range_one, topRatio, topRatio,
    topExponent_half_one_one]
  simp [topExponent]
  ring

theorem topMoment_half_one_zero_ne : topMoment (1 / 2) 1 0 ≠ 1 := by
  rw [topMoment_half_one_zero]
  have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  intro h; linarith

/-- `T_0 = 1 − e^(−1)` at `α = 1/2`, `N = 1`: the sign alternates. -/
theorem topAlternating_half_one_zero_ne : topAlternating (1 / 2) 1 0 ≠ 1 := by
  rw [topAlternating, Finset.sum_range_succ, Finset.sum_range_one, topRatio, topRatio,
    topExponent_half_one_one]
  have := Real.exp_pos (-1)
  simp [topExponent]

private theorem exp_neg_topNode_half_one (j : ℕ) :
    Real.exp (-topNode (1 / 2) 1 j) = Real.exp (-(1 / 2)) ^ j := by
  rw [topNode_half_one, ← Real.exp_nat_mul]; ring_nf

/-- `R_0 = (1/2)/(1 − e^(−1/2))` at `α = 1/2`, `N = 1` (a geometric series). -/
theorem expMoment_half_one_zero :
    expMoment (1 / 2) 1 0 = 2⁻¹ * (1 - Real.exp (-(1 / 2)))⁻¹ := by
  simp only [expMoment, scaleL_half_one, pow_zero, mul_one, exp_neg_topNode_half_one]
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num))]

/-- `R_0` is not `0!` exactly at this small size. -/
theorem expMoment_half_one_zero_ne : expMoment (1 / 2) 1 0 ≠ 0 := by
  rw [expMoment_half_one_zero]
  have : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have : 0 < 1 - Real.exp (-(1 / 2)) := by linarith
  positivity

/-- `τ_0` drops exactly the `j = 0` term here, since `U/2 = 1/4 < x_j` iff `j ≥ 1`. -/
theorem expTail_half_one_zero :
    expTail (1 / 2) 1 0 = expMoment (1 / 2) 1 0 - 2⁻¹ := by
  have hs : Summable (fun j : ℕ => Real.exp (-topNode (1 / 2) 1 j) * topNode (1 / 2) 1 j ^ 0) := by
    simp only [pow_zero, mul_one, exp_neg_topNode_half_one]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
  have hg : Summable (fun j : ℕ => if scaleU (1 / 2) 1 / 2 < topNode (1 / 2) 1 j then
      Real.exp (-topNode (1 / 2) 1 j) * topNode (1 / 2) 1 j ^ 0 else 0) :=
    hs.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by split_ifs <;> [exact le_rfl; positivity])
  have hU : scaleU (1 / 2) 1 / 2 = 1 / 4 := by norm_num [scaleU]
  have h0 : ¬ scaleU (1 / 2) 1 / 2 < topNode (1 / 2) 1 0 := by
    rw [hU, topNode_half_one]; norm_num
  have hshift (j : ℕ) : (if scaleU (1 / 2) 1 / 2 < topNode (1 / 2) 1 (j + 1) then
      Real.exp (-topNode (1 / 2) 1 (j + 1)) * topNode (1 / 2) 1 (j + 1) ^ 0 else 0) =
      Real.exp (-topNode (1 / 2) 1 (j + 1)) * topNode (1 / 2) 1 (j + 1) ^ 0 := by
    rw [if_pos]
    rw [hU, topNode_half_one]
    push_cast
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [expTail, expMoment, hg.tsum_eq_zero_add, hs.tsum_eq_zero_add, if_neg h0]
  simp only [hshift]
  rw [scaleL_half_one, topNode_half_one 0]
  simp
  ring

/-- `τ_0` is not the whole series `R_0`: the terms with `x_j ≤ U/2` are left out. -/
theorem expTail_half_one_zero_ne : expTail (1 / 2) 1 0 ≠ expMoment (1 / 2) 1 0 := by
  rw [expTail_half_one_zero]
  norm_num

/-! ## Supporting Lemmas 7 to 14: witnesses with the exact binders

Appended 2026-12-02. One witness per lemma: each states the lemma's hypotheses in its own
binder order and exhibits a weight and a polynomial meeting all of them. The witness for
Lemma 12 also meets the block-bound premise of its conclusion, by Lemma 11. -/

theorem constant_weight_reciprocalDiverges : ReciprocalDiverges (fun _ => 1) := by
  unfold ReciprocalDiverges
  simp only [inv_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem constant_weight_doublingConst : DoublingConst (fun _ => 1) 1 :=
  ⟨le_rfl, fun _ _ _ _ => by simp⟩

theorem one_sub_X_circleZero : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (1 - X : Poly).eval ζ = 0 :=
  ⟨1, norm_one, by simp⟩

theorem X_sub_two_ne_zero : (X - 2 : Poly) ≠ 0 := X_sub_C_ne_zero 2

theorem X_sub_two_natDegree_pos : 0 < (X - 2 : Poly).natDegree := by
  have h : (X - 2 : Poly) = X - C 2 := by rw [map_ofNat]
  rw [h, natDegree_X_sub_C]
  exact one_pos

theorem X_sub_two_noInteriorZero : NoInteriorZero (X - 2) := by
  intro z hz h
  rw [eval_sub, eval_X, eval_ofNat, sub_eq_zero] at h
  rw [h] at hz
  norm_num at hz

/-- The constant weight one and `1 - X` satisfy every hypothesis of
`lemma7_gram_representation`. -/
theorem lemma7_gram_representation_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : f ≠ 0) (_ : NoInteriorZero f),
      True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, one_sub_X_ne_zero,
    one_sub_X_noInteriorZero, trivial⟩

/-- The constant weight one and `1 - X`, with its zero `1` on the circle, satisfy every
hypothesis of `lemma8_necessity`. -/
theorem lemma8_necessity_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : f ≠ 0) (_ : NoInteriorZero f)
      (_ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0), True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, one_sub_X_ne_zero,
    one_sub_X_noInteriorZero, one_sub_X_circleZero, trivial⟩

/-- The constant weight one with `C = 1` satisfies every hypothesis of
`lemma9_polynomial_growth`. -/
theorem lemma9_polynomial_growth_nonvacuous :
    ∃ (ω : Weight) (_ : NormalizedPositive ω) (C : ℝ) (_ : DoublingConst ω C), True :=
  ⟨fun _ => 1, constant_weight_normalizedPositive, 1, constant_weight_doublingConst, trivial⟩

/-- The constant weight one and `X - 2`, nonconstant with its only zero at `2`, satisfy every
hypothesis of `lemma10_no_circle_zero`. -/
theorem lemma10_no_circle_zero_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : Doubling ω) (_ : f ≠ 0)
      (_ : NoInteriorZero f) (_ : 0 < f.natDegree) (_ : NoBoundaryZero f), True :=
  ⟨fun _ => 1, X - 2, constant_weight_normalizedPositive, constant_weight_doubling,
    X_sub_two_ne_zero, X_sub_two_noInteriorZero, X_sub_two_natDegree_pos,
    noBoundaryZero_X_sub_two, trivial⟩

/-- The constant weight one and `1 - X` satisfy every hypothesis of
`lemma11_block_gram_bound`. -/
theorem lemma11_block_gram_bound_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω)
      (_ : Doubling ω) (_ : f ≠ 0) (_ : NoInteriorZero f)
      (_ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (_ : ReciprocalDiverges ω), True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, constant_weight_adjacentRatio,
    constant_weight_doubling, one_sub_X_ne_zero, one_sub_X_noInteriorZero,
    one_sub_X_circleZero, constant_weight_reciprocalDiverges, trivial⟩

/-- The constant weight one and `1 - X` satisfy every hypothesis of `lemma12_dyadic_blocks`,
and, by Lemma 11, its premise `∃ L0 ≥ 2, ∃ c C₁ > 0, BlockGramBound f L0 c C₁`. -/
theorem lemma12_dyadic_blocks_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω)
      (_ : Doubling ω) (_ : f ≠ 0) (_ : NoInteriorZero f)
      (_ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (_ : ReciprocalDiverges ω)
      (L0 : ℕ) (_ : 2 ≤ L0) (_ : ∃ (c : ℝ) (C₁ : ℝ), 0 < c ∧ 0 < C₁ ∧ BlockGramBound f L0 c C₁),
      True := by
  obtain ⟨L0, hL0, c, hc, C, hC, hB⟩ := lemma11_block_gram_bound (fun _ => 1) (1 - X)
    constant_weight_normalizedPositive constant_weight_adjacentRatio constant_weight_doubling
    one_sub_X_ne_zero one_sub_X_noInteriorZero one_sub_X_circleZero
    constant_weight_reciprocalDiverges
  exact ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive,
    constant_weight_adjacentRatio, constant_weight_doubling, one_sub_X_ne_zero,
    one_sub_X_noInteriorZero, one_sub_X_circleZero, constant_weight_reciprocalDiverges,
    L0, hL0, ⟨c, C, hc, hC, hB⟩, trivial⟩

/-- The constant weight one and `1 - X` satisfy every hypothesis of `lemma13_exterior_zeros`. -/
theorem lemma13_exterior_zeros_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω)
      (_ : Doubling ω) (_ : f ≠ 0) (_ : NoInteriorZero f)
      (_ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (_ : ReciprocalDiverges ω), True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, constant_weight_adjacentRatio,
    constant_weight_doubling, one_sub_X_ne_zero, one_sub_X_noInteriorZero,
    one_sub_X_circleZero, constant_weight_reciprocalDiverges, trivial⟩

/-- The constant weight one and `1 - X` satisfy every hypothesis of
`lemma14_convergence_off_circle_zeros`. -/
theorem lemma14_convergence_off_circle_zeros_nonvacuous :
    ∃ (ω : Weight) (f : Poly) (_ : NormalizedPositive ω) (_ : AdjacentRatio ω)
      (_ : Doubling ω) (_ : f ≠ 0) (_ : NoInteriorZero f)
      (_ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (_ : ReciprocalDiverges ω), True :=
  ⟨fun _ => 1, 1 - X, constant_weight_normalizedPositive, constant_weight_adjacentRatio,
    constant_weight_doubling, one_sub_X_ne_zero, one_sub_X_noInteriorZero,
    one_sub_X_circleZero, constant_weight_reciprocalDiverges, trivial⟩

/-! ### Definition tests for the supporting-lemma surface (Lemmas 7 to 14) -/

private theorem gramSpace_one_eq_bot (N : ℕ) : gramSpace (1 : Poly) N = ⊥ := by
  rw [gramSpace, eq_bot_iff, Submodule.span_le]
  rintro a ⟨z, h, hh, -⟩
  have h0 : (1 : Poly).rootMultiplicity z = 0 := by rw [← C_1, rootMultiplicity_C]
  omega

private theorem circleZeros_one_sub_X : circleZeros (1 - X : Poly) = {1} := by
  ext z
  simp only [circleZeros, zeroSet, Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots one_sub_X_ne_zero, IsRoot.def, eval_sub, eval_one, eval_X,
    sub_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; exact h.symm
  · rintro rfl; exact ⟨rfl, norm_one⟩

private theorem rootMultiplicity_one_sub_X : (1 - X : Poly).rootMultiplicity 1 = 1 := by
  have h : (1 - X : Poly) = C (-1 : ℂ) * (X - C 1) := by simp
  have hne : C (-1 : ℂ) * (X - C 1) ≠ 0 := mul_ne_zero (by simp) (X_sub_C_ne_zero 1)
  rw [h, rootMultiplicity_mul hne, rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C]
  simp

private theorem exteriorZeros_X_sub_two : exteriorZeros (X - 2 : Poly) = {2} := by
  ext z
  simp only [exteriorZeros, zeroSet, Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots X_sub_two_ne_zero, IsRoot.def, eval_sub, eval_X, eval_ofNat,
    sub_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro rfl; exact ⟨rfl, by norm_num⟩

private theorem rootMultiplicity_X_sub_two : (X - 2 : Poly).rootMultiplicity 2 = 1 := by
  have h : (X - 2 : Poly) = X - C 2 := by rw [map_ofNat]
  rw [h, rootMultiplicity_X_sub_C]
  simp

theorem recipWeight_two_zero : recipWeight (fun _ => 2) 0 = 1 / 2 := by
  norm_num [recipWeight]

theorem recipWeight_two_zero_ne : recipWeight (fun _ => 2) 0 ≠ 1 := by
  norm_num [recipWeight]

theorem partialSum_one_one : partialSum (fun _ => 1) 1 = 2 := by
  simp [partialSum, recipWeight]

theorem partialSum_one_one_ne : partialSum (fun _ => 1) 1 ≠ 1 := by
  rw [partialSum_one_one]; norm_num

theorem not_doublingConst_zero : ¬ DoublingConst (fun _ => 1) 0 := by
  intro h; linarith [h.1]

theorem zeroMode_one_zero : zeroMode 1 1 0 0 = 1 := by
  simp [zeroMode]

theorem zeroMode_one_zero_ne : zeroMode 1 1 0 0 ≠ 0 := by
  rw [zeroMode_one_zero]; exact one_ne_zero

theorem zero_mem_gramSpace : (0 : Fin 1 → ℂ) ∈ gramSpace (1 : Poly) 0 :=
  Submodule.zero_mem _

theorem one_not_mem_gramSpace_one : (fun _ : Fin 1 => (1 : ℂ)) ∉ gramSpace (1 : Poly) 0 := by
  rw [gramSpace_one_eq_bot, Submodule.mem_bot]
  intro h
  have := congrFun h 0
  simp at this

theorem gramInner_one_zero :
    gramInner (fun _ => 1) 0 (fun _ => 1) (fun _ => 1) = 1 := by
  simp [gramInner, recipWeight]

theorem gramInner_one_zero_ne :
    gramInner (fun _ => 1) 0 (fun _ => 1) (fun _ => 1) ≠ 0 := by
  rw [gramInner_one_zero]; exact one_ne_zero

theorem gramNorm_one_zero : gramNorm (fun _ => 1) 0 (fun _ => 1) = 1 := by
  simp [gramNorm, recipWeight]

theorem gramNorm_one_zero_ne : gramNorm (fun _ => 1) 0 (fun _ => 1) ≠ 0 := by
  rw [gramNorm_one_zero]; exact one_ne_zero

theorem isRepresenter_one_zero : IsRepresenter (fun _ => 1) (1 : Poly) 0 0 := by
  refine ⟨Submodule.zero_mem _, fun a ha => ?_⟩
  rw [gramSpace_one_eq_bot, Submodule.mem_bot] at ha
  subst ha
  simp [gramInner]

theorem not_isRepresenter_one_const :
    ¬ IsRepresenter (fun _ => 1) (1 : Poly) 0 (fun _ => 1) :=
  fun h => one_not_mem_gramSpace_one h.1

theorem zero_mem_evalSqSet : (0 : ℝ) ∈ evalSqSet (fun _ => 1) (1 : Poly) 0 :=
  ⟨0, Submodule.zero_mem _, by simp [gramNorm], by simp⟩

theorem one_not_mem_evalSqSet_one : (1 : ℝ) ∉ evalSqSet (fun _ => 1) (1 : Poly) 0 := by
  rintro ⟨a, ha, -, h1⟩
  rw [gramSpace_one_eq_bot, Submodule.mem_bot] at ha
  subst ha
  simp at h1

theorem restrictN_const_one : restrictN 0 (fun _ => (1 : ℂ)) 0 = 1 := rfl

theorem restrictN_const_one_ne : restrictN 0 (fun _ => (1 : ℂ)) 0 ≠ 0 := by
  simp [restrictN]

theorem one_mem_zeroSet_one_sub_X : (1 : ℂ) ∈ zeroSet (1 - X) := by
  simp [zeroSet, one_sub_X_ne_zero]

theorem zero_not_mem_zeroSet_one_sub_X : (0 : ℂ) ∉ zeroSet (1 - X) := by
  simp [zeroSet, one_sub_X_ne_zero]

theorem one_mem_circleZeros_one_sub_X : (1 : ℂ) ∈ circleZeros (1 - X) := by
  rw [circleZeros_one_sub_X]; exact Finset.mem_singleton_self 1

theorem two_not_mem_circleZeros_X_sub_two : (2 : ℂ) ∉ circleZeros (X - 2) := by
  simp [circleZeros]

theorem two_mem_exteriorZeros_X_sub_two : (2 : ℂ) ∈ exteriorZeros (X - 2) := by
  rw [exteriorZeros_X_sub_two]; exact Finset.mem_singleton_self 2

theorem one_not_mem_exteriorZeros_one_sub_X : (1 : ℂ) ∉ exteriorZeros (1 - X) := by
  simp [exteriorZeros]

theorem circleFamily_zero_one_sub_X : CircleFamily (1 - X) (fun _ => 0) := by
  intro ζ hζ
  rw [circleZeros_one_sub_X, Finset.mem_singleton] at hζ
  subst hζ
  simp [rootMultiplicity_one_sub_X]

theorem not_circleFamily_X_one_sub_X : ¬ CircleFamily (1 - X) (fun _ => X) := by
  intro h
  have h1 := h 1 one_mem_circleZeros_one_sub_X
  rw [rootMultiplicity_one_sub_X, degree_X] at h1
  exact lt_irrefl _ h1

theorem circlePart_one_zero : circlePart (1 : Poly) (fun _ => 0) 0 = 0 := by
  simp [circlePart]

theorem circlePart_one_sub_X_ne : circlePart (1 - X) (fun _ => 1) 0 ≠ 0 := by
  simp [circlePart, circleZeros_one_sub_X]

theorem blockBeta_one_zero : blockBeta (fun _ => 1) 0 1 1 0 = 1 := by
  simp [blockBeta]

theorem blockBeta_one_zero_ne : blockBeta (fun _ => 1) 0 1 1 0 ≠ 0 := by
  rw [blockBeta_one_zero]; exact one_ne_zero

theorem blockBetaSq_one_zero : blockBetaSq (1 : Poly) (fun _ => 0) 0 1 = 0 := by
  simp [blockBetaSq, circleZeros, zeroSet]

theorem blockBetaSq_one_sub_X_ne : blockBetaSq (1 - X) (fun _ => 1) 0 1 ≠ 0 := by
  simp [blockBetaSq, circleZeros_one_sub_X, rootMultiplicity_one_sub_X, blockBeta]

theorem blockRms_const_one : blockRms (fun _ => 1) 0 1 = 1 := by
  simp [blockRms]

theorem blockRms_const_one_ne : blockRms (fun _ => 1) 0 1 ≠ 0 := by
  rw [blockRms_const_one]; exact one_ne_zero

theorem blockGramBound_one : BlockGramBound (1 : Poly) 2 1 1 := by
  intro L _ a pj _
  refine ⟨by simp [blockBetaSq, circlePart, circleZeros, zeroSet], fun _ ζ hζ => ?_⟩
  simp [circleZeros, zeroSet] at hζ

theorem not_blockGramBound_too_large_c : ¬ BlockGramBound (1 - X) 2 2 1 := by
  intro h
  have hcf : CircleFamily (1 - X) (fun _ => 1) := by
    intro ζ hζ
    rw [circleZeros_one_sub_X, Finset.mem_singleton] at hζ
    subst hζ
    simp [rootMultiplicity_one_sub_X]
  have hb := (h 2 le_rfl 0 (fun _ => 1) hcf).1
  simp [blockBetaSq, circlePart, circleZeros_one_sub_X, rootMultiplicity_one_sub_X, blockBeta] at hb

theorem dyadicBlocksAux_base : dyadicBlocksAux 2 0 1 = [(0, 1)] := rfl

theorem dyadicBlocksAux_base_ne : dyadicBlocksAux 2 0 1 ≠ [] := by
  simp [dyadicBlocksAux]

theorem dyadicBlocks_two_two : dyadicBlocks 2 2 = [(0, 2)] := by
  simp [dyadicBlocks, dyadicBlocksAux]

theorem dyadicBlocks_two_two_ne : dyadicBlocks 2 2 ≠ [] := by
  rw [dyadicBlocks_two_two]; simp

theorem blockMass_one_pair : blockMass (fun _ => 1) (0, 1) = 2 := by
  simp [blockMass, recipWeight]

theorem blockMass_one_pair_ne : blockMass (fun _ => 1) (0, 1) ≠ 1 := by
  rw [blockMass_one_pair]; norm_num

theorem blockLength_pair : blockLength (0, 1) = 2 := by
  norm_num [blockLength]

theorem blockLength_pair_ne : blockLength (0, 1) ≠ 1 := by
  rw [blockLength_pair]; norm_num

theorem blockSupAbs_one_zero : blockSupAbs (1 : Poly) (0, 0) = 1 := by
  simp [blockSupAbs]

theorem blockSupAbs_one_zero_ne : blockSupAbs (1 : Poly) (0, 0) ≠ 0 := by
  rw [blockSupAbs_one_zero]; exact one_ne_zero

theorem blockSupDiff_X_zero : blockSupDiff (X : Poly) (0, 0) = 1 := by
  simp [blockSupDiff]

theorem blockSupDiff_X_zero_ne : blockSupDiff (X : Poly) (0, 0) ≠ 0 := by
  rw [blockSupDiff_X_zero]; exact one_ne_zero

theorem exteriorPart_one_zero : exteriorPart (1 : Poly) 0 (fun _ _ => 0) 0 = 0 := by
  simp [exteriorPart, exteriorZeros, zeroSet]

theorem exteriorPart_X_sub_two_ne : exteriorPart (X - 2) 0 (fun _ _ => 1) 0 ≠ 0 := by
  rw [exteriorPart, exteriorZeros_X_sub_two, Finset.sum_singleton, rootMultiplicity_X_sub_two]
  simp

theorem gammaNorm_one_zero : gammaNorm (1 : Poly) (fun _ _ => 0) = 0 := by
  simp [gammaNorm, exteriorZeros, zeroSet]

theorem gammaNorm_X_sub_two_ne : gammaNorm (X - 2) (fun _ _ => 1) ≠ 0 := by
  simp [gammaNorm, exteriorZeros_X_sub_two, rootMultiplicity_X_sub_two]

theorem exteriorRho_X_sub_two : exteriorRho (X - 2) = 1 / 2 := by
  simp [exteriorRho, exteriorZeros_X_sub_two]

theorem exteriorRho_X_sub_two_ne : exteriorRho (X - 2) ≠ 1 := by
  rw [exteriorRho_X_sub_two]; norm_num

end OptimalApproximantsOq6MultipleZeros
