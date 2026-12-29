/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.Projection
import OptimalApproximantsOq6MultipleZeros.Support
import OptimalApproximantsOq6MultipleZeros.CA01.Criterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! This module proves Lemmas 7–10 and 14. The proofs of Lemmas 11–13 appear in
`Lemma11.lean`, `Lemma12.lean` and `Lemma13.lean`, respectively. -/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

/-! ### Lemma 14 -/

theorem lemma14_convergence_off_circle_zeros (ω : Weight) (f : Poly)
    (hω : NormalizedPositive ω) (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0)
    (hS : ReciprocalDiverges ω) :
    ForOptimal ω f fun q => ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      (∀ z ∈ K, ‖z‖ ≤ 1 ∧ f.eval z ≠ 0) →
        TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop K := by
  have _ := hζ
  obtain ⟨C, hC1, hC⟩ := hd
  refine ⟨exists_optimalSequence ω (fun k => (hω.2 k).le) f, fun q hq K _ hK hKs => ?_⟩
  exact CA01Proof.compactConvergence_of_diverges hω.2 hC1 hC ha hf hi hS hq K hK hKs

/-! ### Lemma 8 -/

/-- The residual's value at `0` is its weighted energy, a real number. -/
private theorem eval_zero_eq_energy {ω : Weight} (hω : NormalizedPositive ω) {f q : Poly}
    {n : ℕ} (h : IsOptimal ω f n q) :
    (residual f q).eval 0 = ((energy ω (residual f q) : ℝ) : ℂ) := by
  rw [← coeff_zero_eq_eval_zero]
  exact (IsOptimal.energy_eq (fun k => (hω.2 k).le) hω.1 h).symm

/-- A circle zero gives `1 ≤ S_N ‖r_n‖²_ω`. -/
private theorem one_le_partialSum_mul_energy {ω : Weight} (hω : NormalizedPositive ω)
    {f q : Poly} {n : ℕ} (h : IsOptimal ω f n q) {ζ : ℂ} (hζ1 : ‖ζ‖ = 1)
    (hζ0 : f.eval ζ = 0) :
    1 ≤ partialSum ω (n + f.natDegree) * energy ω (residual f q) := by
  have hob := Support.boundary_energy_obstruction ω hω.2 f q ζ hζ1 hζ0
  have hdeg := natDegree_residual_le f q n h.1
  have hsub : (residual f q).support ⊆ Finset.range (n + f.natDegree + 1) := by
    intro k hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hdeg))
  have hsum : ∑ k ∈ (residual f q).support, (ω k)⁻¹ ≤ partialSum ω (n + f.natDegree) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (inv_pos.2 (hω.2 k)).le
  have hE : 0 ≤ energy ω (residual f q) :=
    Support.energy_nonneg ω (fun k => (hω.2 k).le) _
  exact hob.trans (mul_le_mul_of_nonneg_right hsum hE)

private theorem partialSum_pos {ω : Weight} (hω : NormalizedPositive ω) (N : ℕ) :
    0 < partialSum ω N :=
  Finset.sum_pos (fun k _ => inv_pos.2 (hω.2 k)) ⟨0, by simp⟩

theorem lemma8_necessity (ω : Weight) (f : Poly) (hω : NormalizedPositive ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) :
    ForOptimal ω f fun q =>
      (∀ n : ℕ, ((residual f (q n)).eval 0).im = 0 ∧
        1 / partialSum ω (n + f.natDegree) ≤ ((residual f (q n)).eval 0).re) ∧
      (Summable (fun k => (ω k)⁻¹) →
        ¬ TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop
          ({0} : Set ℂ)) := by
  have _ := hf
  have _ := hi
  obtain ⟨ζ, hζ1, hζ0⟩ := hζ
  refine ⟨exists_optimalSequence ω (fun k => (hω.2 k).le) f, fun q hq => ?_⟩
  have hlow (n : ℕ) : 1 / partialSum ω (n + f.natDegree) ≤ energy ω (residual f (q n)) := by
    rw [div_le_iff₀' (partialSum_pos hω _)]
    exact one_le_partialSum_mul_energy hω (hq n) hζ1 hζ0
  refine ⟨fun n => ?_, fun hsum hconv => ?_⟩
  · rw [eval_zero_eq_energy hω (hq n), Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hlow n⟩
  · set B := ∑' k, (ω k)⁻¹
    have hS (N : ℕ) : partialSum ω N ≤ B :=
      hsum.sum_le_tsum _ fun k _ => (inv_pos.2 (hω.2 k)).le
    have hB : 0 < B := (partialSum_pos hω 0).trans_le (hS 0)
    have ht := hconv.tendsto_at (Set.mem_singleton (0 : ℂ))
    have hev := (Metric.tendsto_nhds.1 ht) (1 / B) (by positivity)
    obtain ⟨n, hn⟩ := hev.exists
    rw [dist_zero_right, eval_zero_eq_energy hω (hq n), Complex.norm_real,
      Real.norm_of_nonneg (Support.energy_nonneg ω (fun k => (hω.2 k).le) _)] at hn
    have h1 : 1 / B ≤ 1 / partialSum ω (n + f.natDegree) :=
      one_div_le_one_div_of_le (partialSum_pos hω _) (hS _)
    linarith [hlow n]

/-! ### Lemma 9 -/

/-- Halving bound: `ω_k / ω_0` and `ω_0 / ω_k` are at most `C max(k, 1) ^ {log₂ C}`; each
halving step `k ↦ ⌊k/2⌋` costs a factor `C = 2 ^ {log₂ C}`. -/
private theorem ratio_zero_le_max {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) (k : ℕ) :
    ω k / ω 0 ≤ C * max (k : ℝ) 1 ^ Real.logb 2 C ∧
      ω 0 / ω k ≤ C * max (k : ℝ) 1 ^ Real.logb 2 C := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC.1
  have ha : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC.1
  have h2a : (2 : ℝ) ^ Real.logb 2 C = C := Real.rpow_logb (by norm_num) (by norm_num) hC0
  have hpos := hω.2
  have hone (x : ℝ) : 1 ≤ max x 1 ^ Real.logb 2 C :=
    Real.one_le_rpow (le_max_right _ _) ha
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [div_self (hpos 0).ne']
      have h := one_le_mul_of_one_le_of_one_le hC.1 (hone ((0 : ℕ) : ℝ))
      exact ⟨h, h⟩
    · set j := k / 2
      have hjk : j < k := Nat.div_lt_self hk (by norm_num)
      obtain ⟨hj1, hj2⟩ := hC.2 j k (Nat.div_le_self _ _) (by omega)
      have hω0 := hpos 0
      have hωk := hpos k
      have hωj := hpos j
      -- one halving step costs a factor `C`
      have hs1 : ω k / ω 0 ≤ C * (ω j / ω 0) := by
        calc ω k / ω 0 ≤ C * ω j / ω 0 := div_le_div_of_nonneg_right hj2 hω0.le
          _ = C * (ω j / ω 0) := by ring
      have hs2 : ω 0 / ω k ≤ C * (ω 0 / ω j) := by
        calc ω 0 / ω k ≤ ω 0 / (ω j / C) := by
              apply div_le_div_of_nonneg_left hω0.le (by positivity)
              rw [div_le_iff₀ hC0]; linarith
          _ = C * (ω 0 / ω j) := by field_simp
      have hX := hone (k : ℝ)
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · -- `k = 1`: one step from `0`
        rw [hj0, div_self hω0.ne', mul_one] at hs1 hs2
        exact ⟨hs1.trans (le_mul_of_one_le_right hC0.le hX),
          hs2.trans (le_mul_of_one_le_right hC0.le hX)⟩
      · obtain ⟨ih1, ih2⟩ := ih j hjk
        have h2j : (2 : ℝ) * j ≤ k := by
          have : 2 * j ≤ k := Nat.mul_div_le k 2
          exact_mod_cast this
        have hjm : max (j : ℝ) 1 = j := max_eq_left (by exact_mod_cast hj0)
        have hkm : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk)
        rw [hjm] at ih1 ih2
        rw [hkm]
        have hg : C * (j : ℝ) ^ Real.logb 2 C ≤ (k : ℝ) ^ Real.logb 2 C := by
          calc C * (j : ℝ) ^ Real.logb 2 C = (2 * (j : ℝ)) ^ Real.logb 2 C := by
                rw [Real.mul_rpow (by norm_num) (by positivity), h2a]
            _ ≤ (k : ℝ) ^ Real.logb 2 C := Real.rpow_le_rpow (by positivity) h2j ha
        have hg' : C * (C * (j : ℝ) ^ Real.logb 2 C) ≤ C * (k : ℝ) ^ Real.logb 2 C :=
          mul_le_mul_of_nonneg_left hg hC0.le
        exact ⟨hs1.trans ((mul_le_mul_of_nonneg_left ih1 hC0.le).trans hg'),
          hs2.trans ((mul_le_mul_of_nonneg_left ih2 hC0.le).trans hg')⟩

/-- `ω_k / ω_0` and `ω_0 / ω_k` are at most `C (k + 1) ^ {log₂ C}`. -/
private theorem ratio_zero_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) (k : ℕ) :
    ω k / ω 0 ≤ C * ((k : ℝ) + 1) ^ Real.logb 2 C ∧
      ω 0 / ω k ≤ C * ((k : ℝ) + 1) ^ Real.logb 2 C := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC.1
  have ha : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC.1
  have hm : max (k : ℝ) 1 ^ Real.logb 2 C ≤ ((k : ℝ) + 1) ^ Real.logb 2 C :=
    Real.rpow_le_rpow (by positivity)
      (max_le (by linarith) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) ha
  obtain ⟨h1, h2⟩ := ratio_zero_le_max hω hC k
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

theorem lemma9_polynomial_growth (ω : Weight) (hω : NormalizedPositive ω) (C : ℝ)
    (hC : DoublingConst ω C) :
    (∀ k : ℕ, C⁻¹ * ω (k / 2) ≤ ω k ∧ ω k ≤ C * ω (k / 2)) ∧
    (∀ N k : ℕ, k ≤ N →
      recipWeight ω k / recipWeight ω N ≤ C ^ 2 * ((N : ℝ) + 1) ^ (2 * Real.logb 2 C) ∧
      recipWeight ω N / recipWeight ω k ≤ C ^ 2 * ((N : ℝ) + 1) ^ (2 * Real.logb 2 C)) ∧
    (∀ N k : ℕ, N / 2 < k → k ≤ N →
      (C ^ 2)⁻¹ ≤ recipWeight ω k / recipWeight ω N ∧
      recipWeight ω k / recipWeight ω N ≤ C ^ 2) := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC.1
  have ha : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC.1
  have hpos := hω.2
  have hrec (k N : ℕ) : recipWeight ω k / recipWeight ω N = ω N / ω k := by
    simp only [recipWeight]
    field_simp [(hpos k).ne', (hpos N).ne']
  refine ⟨fun k => ?_, fun N k hkN => ?_, fun N k hk1 hk2 => ?_⟩
  · obtain ⟨h1, h2⟩ := hC.2 (k / 2) k (Nat.div_le_self _ _) (by omega)
    refine ⟨?_, h2⟩
    rw [inv_mul_le_iff₀ hC0]; exact h1
  · -- `(N + 1)^{2a} = ((N + 1)^a)^2` and `(k + 1)^a ≤ (N + 1)^a`.
    set a := Real.logb 2 C
    have hpow : ((N : ℝ) + 1) ^ (2 * a) = ((N : ℝ) + 1) ^ a * ((N : ℝ) + 1) ^ a := by
      rw [two_mul, Real.rpow_add (by positivity)]
    have hkN' : ((k : ℝ) + 1) ^ a ≤ ((N : ℝ) + 1) ^ a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hkN 1) ha
    obtain ⟨hk1, hk2⟩ := ratio_zero_le hω hC k
    obtain ⟨hN1, hN2⟩ := ratio_zero_le hω hC N
    have hkpos : 0 ≤ C * ((k : ℝ) + 1) ^ a := by positivity
    have hNpos : 0 ≤ C * ((N : ℝ) + 1) ^ a := by positivity
    have e1 : ω N / ω k = ω N / ω 0 * (ω 0 / ω k) := by
      field_simp [(hpos 0).ne', (hpos k).ne']
    have e2 : ω k / ω N = ω k / ω 0 * (ω 0 / ω N) := by
      field_simp [(hpos 0).ne', (hpos N).ne']
    rw [hrec, hrec, e1, e2, hpow]
    constructor
    · calc ω N / ω 0 * (ω 0 / ω k)
          ≤ (C * ((N : ℝ) + 1) ^ a) * (C * ((k : ℝ) + 1) ^ a) :=
            mul_le_mul hN1 hk2 (div_nonneg (hpos 0).le (hpos k).le) hNpos
        _ ≤ (C * ((N : ℝ) + 1) ^ a) * (C * ((N : ℝ) + 1) ^ a) := by gcongr
        _ = C ^ 2 * (((N : ℝ) + 1) ^ a * ((N : ℝ) + 1) ^ a) := by ring
    · calc ω k / ω 0 * (ω 0 / ω N)
          ≤ (C * ((k : ℝ) + 1) ^ a) * (C * ((N : ℝ) + 1) ^ a) :=
            mul_le_mul hk1 hN2 (div_nonneg (hpos 0).le (hpos N).le) hkpos
        _ ≤ (C * ((N : ℝ) + 1) ^ a) * (C * ((N : ℝ) + 1) ^ a) := by gcongr
        _ = C ^ 2 * (((N : ℝ) + 1) ^ a * ((N : ℝ) + 1) ^ a) := by ring
  · set j := N / 2
    obtain ⟨hjk1, hjk2⟩ := hC.2 j k (by omega) (by omega)
    obtain ⟨hjN1, hjN2⟩ := hC.2 j N (Nat.div_le_self _ _) (by omega)
    have hk := hpos k
    have hN := hpos N
    have hj := hpos j
    rw [hrec]
    constructor
    · rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_left hjk2 hC0.le]
    · rw [div_le_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_left hjk1 hC0.le]

/-! ### Lemma 10 -/

/-- The trial factor `(X / z) ^ M` for a root `z`. -/
private noncomputable def powTrial (M : ℕ) (z : ℂ) : Poly := Polynomial.C (z⁻¹ ^ M) * X ^ M

private theorem powTrial_coeff (M : ℕ) (z : ℂ) (k : ℕ) :
    (powTrial M z).coeff k = if k = M then z⁻¹ ^ M else 0 := by
  simp [powTrial]

private theorem powTrial_props {ω : Weight} (hω : ∀ k, 0 < ω k) {M : ℕ} {z : ℂ}
    (hz : z ≠ 0) {τ : ℝ} (hzτ : ‖z‖⁻¹ ≤ τ) (hτ1 : τ ≤ 1) :
    (powTrial M z).eval z = 1 ∧ (powTrial M z).natDegree ≤ M ∧
      wienerNorm (powTrial M z) ≤ 1 ∧
      ∀ k, ‖(powTrial M z).coeff k‖ ≤ (τ ^ M * ω M) * (ω k)⁻¹ := by
  have hzi : ‖z⁻¹‖ ≤ τ := by rw [norm_inv]; exact hzτ
  have hpow : ‖z⁻¹ ^ M‖ ≤ τ ^ M := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzi M
  have hdeg : (powTrial M z).natDegree ≤ M := natDegree_C_mul_X_pow_le _ _
  refine ⟨?_, hdeg, ?_, fun k => ?_⟩
  · simp only [powTrial, eval_mul, eval_C, eval_pow, eval_X]
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  · rw [CA01Proof.wienerNorm_eq_range _ M hdeg]
    simp only [powTrial_coeff]
    rw [Finset.sum_eq_single M (fun b _ hb => by simp [hb]) (fun h => absurd
      (Finset.self_mem_range_succ M) h)]
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
    exact hpow.trans (pow_le_one₀ ((norm_nonneg _).trans hzi) hτ1)
  · rw [powTrial_coeff]
    split_ifs with hk
    · subst hk
      rw [mul_assoc, mul_inv_cancel₀ (hω k).ne', mul_one]
      exact hpow
    · rw [norm_zero]
      have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hzi
      have := (hω M).le
      have := (hω k).le
      positivity

/-- The sequence `(n + d + 1) ^ b ρ ^ n` with `0 < ρ < 1` is bounded above. -/
private theorem bdd_poly_mul_pow (d : ℕ) {b ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ B : ℝ, ∀ n : ℕ, ((n : ℝ) + d + 1) ^ b * ρ ^ n ≤ B := by
  set m := ⌈b⌉₊
  have hlim : Tendsto (fun n : ℕ => ((n + (d + 1) : ℕ) : ℝ) ^ m * ρ ^ (n + (d + 1)))
      atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rw [abs_of_pos hρ0]; exact hρ1)).comp
      (tendsto_add_atTop_nat (d + 1))
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  refine ⟨B / ρ ^ (d + 1), fun n => ?_⟩
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + d + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hle : ((n : ℝ) + d + 1) ^ b ≤ ((n : ℝ) + d + 1) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil b)
  have hBn := hB ⟨n, rfl⟩
  simp only [Nat.cast_add, Nat.cast_one] at hBn
  rw [le_div_iff₀ (pow_pos hρ0 _)]
  have hcast : ((n : ℝ) + d + 1) ^ (m : ℝ) = ((n : ℝ) + (d + 1)) ^ m := by
    rw [Real.rpow_natCast]; ring_nf
  calc ((n : ℝ) + d + 1) ^ b * ρ ^ n * ρ ^ (d + 1)
      ≤ ((n : ℝ) + d + 1) ^ (m : ℝ) * ρ ^ n * ρ ^ (d + 1) := by gcongr
    _ = ((n : ℝ) + (d + 1)) ^ m * ρ ^ (n + (d + 1)) := by rw [hcast, pow_add]; ring
    _ ≤ B := hBn

theorem lemma10_no_circle_zero (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f) (hnc : 0 < f.natDegree)
    (hb : NoBoundaryZero f) :
    ForOptimal ω f fun q => ∃ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(residual f (q n)).eval z‖ ≤ C * ρ ^ n := by
  obtain ⟨D, hD1, hD⟩ := hd
  have hDc : DoublingConst ω D := ⟨hD1, hD⟩
  have hpos := hω.2
  refine ⟨exists_optimalSequence ω (fun k => (hpos k).le) f, fun q hq => ?_⟩
  set d := f.natDegree with hd_def
  -- every root lies outside the closed disk
  have hroot : ∀ z ∈ f.roots, 1 < ‖z‖ := by
    intro z hz
    have h0 : f.eval z = 0 := (mem_roots hf).1 hz
    by_contra hgt
    have hle : ‖z‖ ≤ 1 := not_lt.1 hgt
    rcases hle.lt_or_eq with hlt | heq
    · exact hi z hlt h0
    · exact hb z heq h0
  -- a common bound `τ < 1` for the reciprocal moduli of the roots
  obtain ⟨τ, hτ0, hτ1, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ z ∈ f.roots, ‖z‖⁻¹ ≤ τ := by
    by_cases hs : f.roots.toFinset.Nonempty
    · obtain ⟨z0, hz0, hmax⟩ := f.roots.toFinset.exists_max_image (fun z => ‖z‖⁻¹) hs
      have h1 := hroot z0 (Multiset.mem_toFinset.1 hz0)
      refine ⟨‖z0‖⁻¹, by positivity, inv_lt_one_of_one_lt₀ h1, fun z hz => ?_⟩
      exact hmax z (Multiset.mem_toFinset.2 hz)
    · refine ⟨1 / 2, by norm_num, by norm_num, fun z hz => ?_⟩
      exact absurd ⟨z, Multiset.mem_toFinset.2 hz⟩ hs
  obtain ⟨C0, hC0, hE⟩ := CA01Proof.exists_energy_le hpos hD1 hD hf
  set a := Real.logb 2 D
  have ha : 0 ≤ a := Real.logb_nonneg (by norm_num) hD1
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hnc
  -- `σ = τ ^ (1/d)`, so `τ = σ ^ d`
  set σ := τ ^ (1 / (d : ℝ))
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hτ0 _
  have hσ1 : σ < 1 := Real.rpow_lt_one hτ0.le hτ1 (by positivity)
  have hστ : σ ^ d = τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, one_div, inv_mul_cancel₀ hdpos.ne',
      Real.rpow_one]
  set ρ := Real.sqrt σ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hσ0
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt hσ0.le hσ1).trans_eq Real.sqrt_one
  have hρσ : ρ ^ 2 = σ := Real.sq_sqrt hσ0.le
  obtain ⟨B, hB⟩ := bdd_poly_mul_pow d (b := 2 * a + 1) hρ0 hρ1
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  refine ⟨Real.sqrt C0 * D ^ 2 * (σ ^ d)⁻¹ * B, ρ, hρ0, hρ1, fun n z hz => ?_⟩
  set N := n + d
  set M := n / d + 1
  have hM : d * M ≤ n + d := by
    simp only [M, Nat.mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n d) d
  have hMN : M ≤ N := by
    have : n / d ≤ n := Nat.div_le_self n d
    omega
  -- the trial bound on the energy
  have hτ1' : τ ≤ 1 := hτ1.le
  have hEn := hE (powTrial M) M n (τ ^ M * ω M) (q n)
    (mul_nonneg (pow_nonneg hτ0.le _) (hpos M).le) hM (hq n)
    (fun z hz => powTrial_props hpos (fun h => by
      have := hroot z hz; rw [h, norm_zero] at this; linarith) (hτ z hz) hτ1')
  -- polynomial bounds on `ω_M` and on `S_N`
  have hωM : ω M ≤ D * ((N : ℝ) + 1) ^ a := by
    have h := (ratio_zero_le hω hDc M).1
    rw [hω.1, div_one] at h
    exact h.trans (by gcongr)
  have hrec : CA01Proof.recip ω N ≤ ((N : ℝ) + 1) * (D * ((N : ℝ) + 1) ^ a) := by
    unfold CA01Proof.recip
    calc ∑ k ∈ Finset.range (N + 1), (ω k)⁻¹
        ≤ ∑ _k ∈ Finset.range (N + 1), D * ((N : ℝ) + 1) ^ a := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h := (ratio_zero_le hω hDc k).2
          rw [hω.1, one_div] at h
          refine h.trans (by gcongr; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk))
      _ = ((N : ℝ) + 1) * (D * ((N : ℝ) + 1) ^ a) := by simp
  have hrec0 : 0 ≤ CA01Proof.recip ω N := (CA01Proof.recip_pos hpos N).le
  -- `|r_n(z)| ≤ wiener ≤ sqrt(S_N * energy) ≤ sqrt(C0) η S_N`
  set r := residual f (q n)
  have hdegr : r.natDegree ≤ N := natDegree_residual_le f (q n) n (hq n).1
  have hw2 : wienerNorm r ^ 2 ≤ CA01Proof.recip ω N * energy ω r := by
    have h := Support.wiener_sq_le_reciprocal_mul_energy ω hpos r
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Support.energy_nonneg ω
      (fun k => (hpos k).le) r))
    unfold CA01Proof.recip
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hdegr)))
      fun k _ _ => (inv_pos.2 (hpos k)).le
  have hE0 : 0 ≤ energy ω r := Support.energy_nonneg ω (fun k => (hpos k).le) r
  set η := τ ^ M * ω M
  have hη0 : 0 ≤ η := by have := (hpos M).le; positivity
  -- `wiener ≤ sqrt C0 * η * S_N`
  have hwien : wienerNorm r ≤ Real.sqrt C0 * η * CA01Proof.recip ω N := by
    have h2 : wienerNorm r ^ 2 ≤ (Real.sqrt C0 * η * CA01Proof.recip ω N) ^ 2 := by
      calc wienerNorm r ^ 2 ≤ CA01Proof.recip ω N * energy ω r := hw2
        _ ≤ CA01Proof.recip ω N * (C0 * η ^ 2 * CA01Proof.recip ω N) :=
          mul_le_mul_of_nonneg_left hEn hrec0
        _ = (Real.sqrt C0 * η * CA01Proof.recip ω N) ^ 2 := by
          rw [show (Real.sqrt C0 * η * CA01Proof.recip ω N) ^ 2 =
            Real.sqrt C0 ^ 2 * η ^ 2 * CA01Proof.recip ω N ^ 2 by ring, Real.sq_sqrt hC0]
          ring
    exact (pow_le_pow_iff_left₀ (CA01Proof.wienerNorm_nonneg r) (by positivity)
      two_ne_zero).1 h2
  -- `τ ^ M ≤ σ ^ n / σ ^ d`
  have hτM : τ ^ M ≤ σ ^ n * (σ ^ d)⁻¹ := by
    have h1 : τ ^ M ≤ τ ^ (n / d) := pow_le_pow_of_le_one hτ0.le hτ1' (Nat.le_succ _)
    have h2 : τ ^ (n / d) = σ ^ (d * (n / d)) := by rw [← hστ, ← pow_mul]
    have h3 : n ≤ d * (n / d) + d := by
      have := Nat.lt_mul_div_succ n (show 0 < d from hnc)
      rw [Nat.mul_add, mul_one] at this
      exact this.le
    have h4 : σ ^ (d * (n / d) + d) ≤ σ ^ n := pow_le_pow_of_le_one hσ0.le hσ1.le h3
    rw [pow_add] at h4
    calc τ ^ M ≤ τ ^ (n / d) := h1
      _ = σ ^ (d * (n / d)) := h2
      _ ≤ σ ^ n * (σ ^ d)⁻¹ := by rw [le_mul_inv_iff₀ (pow_pos hσ0 d)]; exact h4
  have hNb : ((N : ℝ) + 1) ^ (2 * a + 1) = ((n : ℝ) + d + 1) ^ (2 * a + 1) := by
    simp only [N, Nat.cast_add]
  have hpow2 : ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ a * ((N : ℝ) + 1) ^ a) =
      ((N : ℝ) + 1) ^ (2 * a + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, two_mul, Real.rpow_add (by positivity)]
    ring
  have hσρ : σ ^ n = ρ ^ n * ρ ^ n := by rw [← hρσ, ← pow_mul, ← mul_pow]; ring_nf
  have hBn := hB n
  have hfin : η * CA01Proof.recip ω N ≤ D ^ 2 * (σ ^ d)⁻¹ * B * ρ ^ n := by
    calc η * CA01Proof.recip ω N
        ≤ (σ ^ n * (σ ^ d)⁻¹ * (D * ((N : ℝ) + 1) ^ a)) *
            (((N : ℝ) + 1) * (D * ((N : ℝ) + 1) ^ a)) := by
          apply mul_le_mul _ hrec hrec0 (by positivity)
          exact mul_le_mul hτM hωM (hpos M).le (by positivity)
      _ = D ^ 2 * (σ ^ d)⁻¹ * (((N : ℝ) + 1) ^ (2 * a + 1) * σ ^ n) := by
          rw [← hpow2]; ring
      _ = D ^ 2 * (σ ^ d)⁻¹ * ((((n : ℝ) + d + 1) ^ (2 * a + 1) * ρ ^ n) * ρ ^ n) := by
          rw [hNb, hσρ]; ring
      _ ≤ D ^ 2 * (σ ^ d)⁻¹ * (B * ρ ^ n) := by gcongr
      _ = D ^ 2 * (σ ^ d)⁻¹ * B * ρ ^ n := by ring
  calc ‖r.eval z‖ ≤ wienerNorm r := Support.norm_eval_le_wiener r z hz
    _ ≤ Real.sqrt C0 * η * CA01Proof.recip ω N := hwien
    _ = Real.sqrt C0 * (η * CA01Proof.recip ω N) := by ring
    _ ≤ Real.sqrt C0 * (D ^ 2 * (σ ^ d)⁻¹ * B * ρ ^ n) := by gcongr
    _ = Real.sqrt C0 * D ^ 2 * (σ ^ d)⁻¹ * B * ρ ^ n := by ring


/-! ### Lemma 7 -/

namespace Lemma7Proof

/-- The recurrence of `f` at shift `j`: `Σ_{i ≤ d} f_i w(i + j)`. -/
noncomputable def rec (f : Poly) (w : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * w (i + j)

/-- The mode `k ↦ z ^ k k ^ h` on all of `ℕ`. -/
noncomputable def pmode (z : ℂ) (h : ℕ) (k : ℕ) : ℂ := z ^ k * (k : ℂ) ^ h

/-- `θ p = X p'`, which multiplies the `k`-th coefficient by `k`. -/
noncomputable def theta (p : Poly) : Poly := X * derivative p

theorem coeff_theta_iter (t : ℕ) (p : Poly) (k : ℕ) :
    (theta^[t] p).coeff k = (k : ℂ) ^ t * p.coeff k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases k with _ | k
    · simp [theta]
    · rw [theta, coeff_X_mul, coeff_derivative, ih]
      push_cast; ring

theorem dvd_theta_iter {z : ℂ} {p : Poly} {m : ℕ} (hp : (X - C z) ^ m ∣ p) (t : ℕ) :
    (X - C z) ^ (m - t) ∣ theta^[t] p := by
  induction t with
  | zero => simpa using hp
  | succ t ih =>
    rw [Function.iterate_succ_apply', theta, show m - (t + 1) = m - t - 1 by omega]
    exact (pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left X

/-- `Σ_i f_i z^i i^t = 0` for `t` below the multiplicity of `z`. -/
theorem sum_coeff_mul_pow_eq_zero {f : Poly} {z : ℂ} {t : ℕ} (ht : t < f.rootMultiplicity z) :
    ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * z ^ i * (i : ℂ) ^ t = 0 := by
  have hdvd := dvd_theta_iter (pow_rootMultiplicity_dvd f z) t
  have h1 : (X - C z) ∣ theta^[t] f := (dvd_pow_self _ (by omega)).trans hdvd
  have hroot : (theta^[t] f).eval z = 0 := IsRoot.def.1 (dvd_iff_isRoot.1 h1)
  have hdeg : (theta^[t] f).natDegree < f.natDegree + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro M hM
    rw [coeff_theta_iter, coeff_eq_zero_of_natDegree_lt hM, mul_zero]
  rw [eval_eq_sum_range' hdeg] at hroot
  rw [← hroot]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_theta_iter]; ring

/-- Every mode with `h < m_z` solves the recurrence of `f`. -/
theorem rec_pmode {f : Poly} {z : ℂ} {h : ℕ} (hh : h < f.rootMultiplicity z) (j : ℕ) :
    rec f (pmode z h) j = 0 := by
  unfold rec pmode
  have e : ∀ i, f.coeff i * (z ^ (i + j) * ((i + j : ℕ) : ℂ) ^ h) =
      ∑ t ∈ Finset.range (h + 1), (z ^ j * (j : ℂ) ^ (h - t) * (h.choose t : ℂ)) *
        (f.coeff i * z ^ i * (i : ℂ) ^ t) := by
    intro i
    rw [Nat.cast_add, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [← Finset.mul_sum,
    sum_coeff_mul_pow_eq_zero (by have := Finset.mem_range.1 ht; omega), mul_zero]

theorem rec_sub (f : Poly) (w₁ w₂ : ℕ → ℂ) (j : ℕ) :
    rec f (fun k => w₁ k - w₂ k) j = rec f w₁ j - rec f w₂ j := by
  unfold rec
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A solution of the recurrence on `{0,…,K}` that vanishes below `d` vanishes. -/
theorem eq_zero_of_rec {f : Poly} (hf : f ≠ 0) {w : ℕ → ℂ} {K : ℕ}
    (hrec : ∀ j, j + f.natDegree ≤ K → rec f w j = 0)
    (h0 : ∀ k < f.natDegree, w k = 0) : ∀ k ≤ K, w k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkd : k < f.natDegree
    · exact h0 k hkd
    · have hr := hrec (k - f.natDegree) (by omega)
      unfold rec at hr
      have hz : ∑ i ∈ Finset.range f.natDegree, f.coeff i * w (i + (k - f.natDegree)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi' := Finset.mem_range.1 hi
          rw [ih _ (by omega) (by omega), mul_zero]
      rw [Finset.sum_range_succ, hz, zero_add,
        show f.natDegree + (k - f.natDegree) = k by omega] at hr
      exact (mul_eq_zero.1 hr).resolve_left (leadingCoeff_ne_zero.2 hf)

/-- Pairing the coefficients of `X ^ j f` with `w` gives the recurrence at `j`. -/
theorem sum_coeff_X_pow_mul (f : Poly) (w : ℕ → ℂ) {j N : ℕ} (hj : j + f.natDegree ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (X ^ j * f).coeff k * w k = rec f w j := by
  have hN : N + 1 = j + (N + 1 - j) := by omega
  rw [hN, Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => by
    have hjk : ¬ j ≤ k := by have := Finset.mem_range.1 hk; omega
    simp [coeff_X_pow_mul', hjk]), zero_add]
  simp only [coeff_X_pow_mul', Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have hsub : ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * w (i + j) =
      ∑ i ∈ Finset.range (N + 1 - j), f.coeff i * w (i + j) := by
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [rec, hsub]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

/-- Pairing the coefficients of `q f` (`deg q ≤ n`) with a solution `w` gives `0`. -/
theorem sum_coeff_mul_eq_zero (f q : Poly) (w : ℕ → ℂ) {n : ℕ} (hq : q.natDegree ≤ n)
    (hrec : ∀ j, j ≤ n → rec f w j = 0) :
    ∑ k ∈ Finset.range (n + f.natDegree + 1), (q * f).coeff k * w k = 0 := by
  rw [as_sum_range' q (n + 1) (Nat.lt_succ_of_le hq)]
  simp only [Finset.sum_mul, finsetSum_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]
  rw [← Finset.mul_sum, sum_coeff_X_pow_mul f w (by omega), hrec j hj', mul_zero]

/-! #### Polynomial-exponential sequences are independent -/

/-- `k ↦ Σ_{z ∈ s} z ^ k P_z(k)`. -/
noncomputable def expPoly (s : Finset ℂ) (P : ℂ → Poly) (k : ℕ) : ℂ :=
  ∑ z ∈ s, z ^ k * (P z).eval (k : ℂ)

/-- The polynomials after one application of `S - μ`. -/
noncomputable def diffStep (μ : ℂ) (P : ℂ → Poly) (z : ℂ) : Poly :=
  C z * (P z).comp (X + C 1) - C μ * P z

theorem expPoly_diffStep (s : Finset ℂ) (P : ℂ → Poly) (μ : ℂ) (k : ℕ) :
    expPoly s (diffStep μ P) k = expPoly s P (k + 1) - μ * expPoly s P k := by
  unfold expPoly diffStep
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one]
  ring

theorem coeff_comp_natDegree (Q : Poly) :
    (Q.comp (X + C 1)).coeff Q.natDegree = Q.leadingCoeff := by
  have h1 : (X + C (1 : ℂ)).natDegree = 1 := natDegree_X_add_C 1
  have hdeg : (Q.comp (X + C 1)).natDegree = Q.natDegree := by
    rw [natDegree_comp, h1, mul_one]
  have := leadingCoeff_comp (p := Q) (q := X + C 1) (by rw [h1]; exact one_ne_zero)
  rw [leadingCoeff_X_add_C, one_pow, mul_one] at this
  rw [← this, leadingCoeff, hdeg]

theorem diffStep_ne_zero {μ z : ℂ} {P : ℂ → Poly} (hz : z ≠ μ) (hP : P z ≠ 0) :
    diffStep μ P z ≠ 0 := by
  intro h0
  have h := congrArg (fun p => p.coeff (P z).natDegree) h0
  simp only [diffStep, coeff_sub, coeff_C_mul, coeff_comp_natDegree, coeff_zero] at h
  have h' : (z - μ) * (P z).leadingCoeff = 0 := by rw [sub_mul]; exact h
  rcases mul_eq_zero.1 h' with h2 | h2
  · exact hz (sub_eq_zero.1 h2)
  · exact hP (leadingCoeff_eq_zero.1 h2)

theorem diffStep_self {μ : ℂ} {P : ℂ → Poly} {n : ℕ} (hP : P μ ≠ 0)
    (hn : (P μ).natDegree < n + 1) :
    diffStep μ P μ = 0 ∨ (diffStep μ P μ).natDegree < n := by
  set Q := P μ with hQ
  have e : diffStep μ P μ = C μ * (Q.comp (X + C 1) - Q) := by rw [diffStep, mul_sub]
  rw [e]
  by_cases hD : Q.comp (X + C 1) - Q = 0
  · left; rw [hD, mul_zero]
  · right
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    have hQ1 : Q.natDegree ≠ 0 := by
      intro h0
      apply hD
      rw [eq_C_of_natDegree_eq_zero h0, C_comp, sub_self]
    have h1 : (X + C (1 : ℂ)).natDegree = 1 := natDegree_X_add_C 1
    have hcd : (Q.comp (X + C 1)).natDegree = Q.natDegree := by
      rw [natDegree_comp, h1, mul_one]
    have hc0 : Q.comp (X + C 1) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hcd; exact hQ1 hcd.symm
    have hlt := degree_sub_lt_left (p := Q.comp (X + C 1)) (q := Q)
      (by rw [degree_eq_natDegree hc0, degree_eq_natDegree hP, hcd]) hc0
      (by rw [leadingCoeff, hcd, coeff_comp_natDegree])
    have hdeg : (Q.comp (X + C 1) - Q).degree < Q.degree :=
      hlt.trans_eq (by rw [degree_eq_natDegree hc0, degree_eq_natDegree hP, hcd])
    have := natDegree_lt_natDegree hD hdeg
    omega

theorem expPoly_insert_of_zero {μ : ℂ} {s : Finset ℂ} (hμ : μ ∉ s) {P : ℂ → Poly}
    (hPμ : P μ = 0) (k : ℕ) : expPoly (insert μ s) P k = expPoly s P k := by
  rw [expPoly, Finset.sum_insert hμ, hPμ, eval_zero, mul_zero, zero_add, expPoly]

/-- If `Σ_{z ∈ s} z ^ k P_z(k) = 0` for every `k` (distinct nonzero `z`), every `P_z = 0`. -/
theorem expPoly_eq_zero (s : Finset ℂ) : ∀ P : ℂ → Poly, (∀ z ∈ s, z ≠ 0) →
    (∀ k, expPoly s P k = 0) → ∀ z ∈ s, P z = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert μ s hμ ih =>
    have hzero : ∀ P : ℂ → Poly, P μ = 0 → (∀ z ∈ insert μ s, z ≠ 0) →
        (∀ k, expPoly (insert μ s) P k = 0) → ∀ z ∈ insert μ s, P z = 0 := by
      intro P hPμ h0 hk z hz
      have hs := ih P (fun z hz => h0 z (Finset.mem_insert_of_mem hz))
        (fun k => by rw [← expPoly_insert_of_zero hμ hPμ]; exact hk k)
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hPμ
      · exact hs z hz
    suffices H : ∀ n : ℕ, ∀ P : ℂ → Poly, (P μ = 0 ∨ (P μ).natDegree < n) →
        (∀ z ∈ insert μ s, z ≠ 0) → (∀ k, expPoly (insert μ s) P k = 0) →
        ∀ z ∈ insert μ s, P z = 0 from
      fun P h0 hk => H _ P (Or.inr (Nat.lt_succ_self _)) h0 hk
    intro n
    induction n with
    | zero =>
      intro P hP h0 hk
      exact hzero P (hP.resolve_right (Nat.not_lt_zero _)) h0 hk
    | succ n ihn =>
      intro P hP h0 hk
      by_cases hPμ : P μ = 0
      · exact hzero P hPμ h0 hk
      · have hdec := diffStep_self hPμ (hP.resolve_left hPμ)
        have hk' : ∀ k, expPoly (insert μ s) (diffStep μ P) k = 0 := fun k => by
          rw [expPoly_diffStep, hk, hk, mul_zero, sub_zero]
        have hD := ihn (diffStep μ P) hdec h0 hk'
        have hs : ∀ z ∈ s, P z = 0 := fun z hz => by
          by_contra hne
          exact diffStep_ne_zero (fun h => hμ (by rw [← h]; exact hz)) hne
            (hD z (Finset.mem_insert_of_mem hz))
        exfalso
        apply hPμ
        apply eq_zero_of_infinite_isRoot
        apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ))
          Nat.cast_injective
        intro k
        have h := hk k
        rw [expPoly, Finset.sum_insert hμ, Finset.sum_eq_zero (fun z hz => by
          rw [hs z hz, eval_zero, mul_zero]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left
          (pow_ne_zero _ (h0 μ (Finset.mem_insert_self _ _)))

/-! #### The modes span the solutions -/

/-- The index set `{(λ, h) : λ a zero of f, h < m_λ}`. -/
noncomputable def idx (f : Poly) : Finset (Σ _ : ℂ, ℕ) :=
  (zeroSet f).sigma fun z => Finset.range (f.rootMultiplicity z)

theorem card_idx (f : Poly) : (idx f).card = f.natDegree := by
  rw [idx, Finset.card_sigma]
  simp only [Finset.card_range, zeroSet]
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree (k := ℂ)]

theorem lt_of_mem_idx {f : Poly} {x : Σ _ : ℂ, ℕ} (hx : x ∈ idx f) :
    x.2 < f.rootMultiplicity x.1 :=
  Finset.mem_range.1 (Finset.mem_sigma.1 hx).2

/-- A combination of the modes, as a sequence on `ℕ`. -/
noncomputable def comb (f : Poly) (c : ↥(idx f) → ℂ) (k : ℕ) : ℂ :=
  ∑ x : ↥(idx f), c x * pmode x.1.1 x.1.2 k

theorem rec_comb (f : Poly) (c : ↥(idx f) → ℂ) (j : ℕ) : rec f (comb f c) j = 0 := by
  unfold comb
  rw [rec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (c x * pmode x.1.1 x.1.2 (i + j))
      = c x * rec f (pmode x.1.1 x.1.2) j := by
        rw [rec, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [rec_pmode (lt_of_mem_idx x.2), mul_zero]

/-- The initial values `w(0), …, w(d - 1)` of a combination. -/
noncomputable def initMap (f : Poly) : (↥(idx f) → ℂ) →ₗ[ℂ] (Fin f.natDegree → ℂ) where
  toFun c i := comb f c i.val
  map_add' a b := by
    funext i; simp only [comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    funext i
    simp only [comb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem initMap_apply (f : Poly) (c : ↥(idx f) → ℂ) (i : Fin f.natDegree) :
    initMap f c i = comb f c i.val := by
  simp only [initMap, LinearMap.coe_mk, AddHom.coe_mk]

noncomputable def cext (f : Poly) (c : ↥(idx f) → ℂ) (y : Σ _ : ℂ, ℕ) : ℂ :=
  if hy : y ∈ idx f then c ⟨y, hy⟩ else 0

noncomputable def polyOf (f : Poly) (c : ↥(idx f) → ℂ) (z : ℂ) : Poly :=
  ∑ h ∈ Finset.range (f.rootMultiplicity z), C (cext f c ⟨z, h⟩) * X ^ h

theorem comb_eq_expPoly (f : Poly) (c : ↥(idx f) → ℂ) (k : ℕ) :
    comb f c k = expPoly (zeroSet f) (polyOf f c) k := by
  have h1 : comb f c k = ∑ y ∈ idx f, cext f c y * pmode y.1 y.2 k := by
    rw [comb, ← Finset.sum_coe_sort (idx f)]
    exact Finset.sum_congr rfl fun x _ => by simp only [cext, x.2, ↓reduceDIte]
  rw [h1, idx, Finset.sum_sigma, expPoly]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, pmode]
  exact Finset.sum_congr rfl fun h _ => by ring

theorem initMap_injective {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f) :
    Function.Injective (initMap f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h0 : ∀ k < f.natDegree, comb f c k = 0 := fun k hk => by
    rw [← initMap_apply f c ⟨k, hk⟩, hc]; rfl
  have hall : ∀ k, comb f c k = 0 := fun k =>
    eq_zero_of_rec hf (K := k) (fun j _ => rec_comb f c j) h0 k le_rfl
  have hnz : ∀ z ∈ zeroSet f, z ≠ 0 := by
    intro z hz h
    have hroot : f.eval z = 0 := (mem_roots hf).1 (Multiset.mem_toFinset.1 hz)
    exact hi z (by rw [h, norm_zero]; norm_num) hroot
  have hP := expPoly_eq_zero (zeroSet f) (polyOf f c) hnz
    (fun k => by rw [← comb_eq_expPoly]; exact hall k)
  funext x
  have hz := congrArg (fun p => p.coeff x.1.2) (hP x.1.1 (Finset.mem_sigma.1 x.2).1)
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Finset.sum_ite_eq,
    Finset.mem_range, lt_of_mem_idx x.2, ↓reduceIte, cext, Sigma.eta, x.2, ↓reduceDIte] at hz
  simpa using hz

theorem initMap_surjective {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f) :
    Function.Surjective (initMap f) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (initMap_injective hf hi)
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_fin, card_idx]

/-- Every solution of the recurrence on `{0,…,N}` is a combination of the modes there. -/
theorem exists_comb {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f) {w : ℕ → ℂ} {N : ℕ}
    (hrec : ∀ j, j + f.natDegree ≤ N → rec f w j = 0) :
    ∃ c : ↥(idx f) → ℂ, ∀ k ≤ N, w k = comb f c k := by
  obtain ⟨c, hc⟩ := initMap_surjective hf hi (fun i => w i.val)
  refine ⟨c, fun k hk => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_rec hf (w := fun k => w k - comb f c k) (K := N)
    (fun j hj => by rw [rec_sub, hrec j hj, rec_comb, sub_zero]) (fun k hk => ?_) k hk
  have := congrFun hc ⟨k, hk⟩
  rw [initMap_apply] at this
  simp only [this, sub_self]

/-! #### The Gram inner product -/

theorem gramInner_self (ω : Weight) (N : ℕ) (a : Fin (N + 1) → ℂ) :
    gramInner ω N a a = ((∑ k : Fin (N + 1), recipWeight ω k.val * ‖a k‖ ^ 2 : ℝ) : ℂ) := by
  rw [gramInner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

theorem gramInner_sub_left (ω : Weight) (N : ℕ) (a b c : Fin (N + 1) → ℂ) :
    gramInner ω N (a - b) c = gramInner ω N a c - gramInner ω N b c := by
  simp only [gramInner, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gramInner_add_right (ω : Weight) (N : ℕ) (a b c : Fin (N + 1) → ℂ) :
    gramInner ω N a (b + c) = gramInner ω N a b + gramInner ω N a c := by
  simp only [gramInner, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gramInner_smul_right (ω : Weight) (N : ℕ) (a b : Fin (N + 1) → ℂ) (t : ℂ) :
    gramInner ω N a (t • b) = starRingEnd ℂ t * gramInner ω N a b := by
  simp only [gramInner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem representer_unique {ω : Weight} (hpos : ∀ k, 0 < ω k) {f : Poly} {N : ℕ}
    {p p' : Fin (N + 1) → ℂ} (hp : IsRepresenter ω f N p) (hp' : IsRepresenter ω f N p') :
    p = p' := by
  have hd : p - p' ∈ gramSpace f N := Submodule.sub_mem _ hp.1 hp'.1
  have h0 : gramInner ω N (p - p') (p - p') = 0 := by
    rw [gramInner_sub_left, hp.2 _ hd, hp'.2 _ hd, sub_self]
  rw [gramInner_self, Complex.ofReal_eq_zero] at h0
  have hW (k : Fin (N + 1)) : 0 < recipWeight ω k.val := inv_pos.2 (hpos _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hW k).le (sq_nonneg ‖(p - p') k‖))).1 h0
  funext k
  have hk := hall k (Finset.mem_univ _)
  rcases mul_eq_zero.1 hk with h | h
  · exact absurd h (hW k).ne'
  · rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h
    exact h

theorem norm_gramInner_sq_le {ω : Weight} (hpos : ∀ k, 0 < ω k) (N : ℕ)
    (p a : Fin (N + 1) → ℂ) :
    ‖gramInner ω N p a‖ ^ 2 ≤ (∑ k : Fin (N + 1), recipWeight ω k.val * ‖p k‖ ^ 2) *
      (∑ k : Fin (N + 1), recipWeight ω k.val * ‖a k‖ ^ 2) := by
  have hW (k : Fin (N + 1)) : 0 ≤ recipWeight ω k.val := (inv_pos.2 (hpos _)).le
  have h1 : ‖gramInner ω N p a‖ ≤ ∑ k : Fin (N + 1),
      Real.sqrt (recipWeight ω k.val) * ‖p k‖ * (Real.sqrt (recipWeight ω k.val) * ‖a k‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW k), Complex.norm_conj,
      show Real.sqrt (recipWeight ω k.val) * ‖p k‖ * (Real.sqrt (recipWeight ω k.val) * ‖a k‖)
        = (Real.sqrt (recipWeight ω k.val) * Real.sqrt (recipWeight ω k.val)) * ‖p k‖ * ‖a k‖
        by ring, Real.mul_self_sqrt (hW k)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin (N + 1) => Real.sqrt (recipWeight ω k.val) * ‖p k‖)
    (fun k => Real.sqrt (recipWeight ω k.val) * ‖a k‖)
  have e (x : Fin (N + 1)) (v : ℂ) :
      (Real.sqrt (recipWeight ω x.val) * ‖v‖) ^ 2 = recipWeight ω x.val * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hW x)]
  simp only [e] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `p = ω · r_n` (on `{0,…,N}`) is a representer. -/
theorem isRepresenter_residual {ω : Weight} {f : Poly} (hω : NormalizedPositive ω)
    (hf : f ≠ 0) (hi : NoInteriorZero f) {n : ℕ} {q : Poly} (h : IsOptimal ω f n q) :
    IsRepresenter ω f (n + f.natDegree)
      (fun k => (ω k.val : ℂ) * (residual f q).coeff k.val) := by
  have hpos := hω.2
  set wc : ℕ → ℂ := fun k => (ω k : ℂ) * starRingEnd ℂ ((residual f q).coeff k) with hwc
  have hG : ∀ j, j + f.natDegree ≤ n + f.natDegree → rec f wc j = 0 := by
    intro j hj
    have hn := (isOptimal_iff_normal ω (fun k => (hpos k).le) f q n h.1).1 h (X ^ j)
      ((natDegree_X_pow_le j).trans (by omega))
    rw [← sum_coeff_X_pow_mul f wc hj, ← hn]
    exact Finset.sum_congr rfl fun k _ => by simp only [hwc]; ring
  obtain ⟨c, hc⟩ := exists_comb hf hi hG
  constructor
  · have hfun : (fun k : Fin (n + f.natDegree + 1) => (ω k.val : ℂ) * (residual f q).coeff k.val)
        = ∑ x : ↥(idx f), starRingEnd ℂ (c x) • zeroMode (n + f.natDegree) x.1.1 x.1.2 := by
      funext k
      have hk := hc k.val (Nat.lt_succ_iff.1 k.2)
      have e : (ω k.val : ℂ) * (residual f q).coeff k.val = starRingEnd ℂ (wc k.val) := by
        simp only [hwc, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      rw [e, hk, comb, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [pmode, zeroMode, map_mul, map_pow, Complex.conj_natCast, Pi.smul_apply,
        smul_eq_mul]
    rw [hfun]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x.1.1, x.1.2, lt_of_mem_idx x.2, rfl⟩)
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z, hh, hlt, rfl⟩ := ha
      have hterm : ∀ k : Fin (n + f.natDegree + 1),
          ((recipWeight ω k.val : ℝ) : ℂ) * ((ω k.val : ℂ) * (residual f q).coeff k.val) *
            starRingEnd ℂ (zeroMode (n + f.natDegree) z hh k) =
          (residual f q).coeff k.val * pmode z hh k.val := by
        intro k
        have hωk : (ω k.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos _).ne'
        simp only [recipWeight, zeroMode, pmode, Complex.ofReal_inv, map_mul, map_pow,
          Complex.conj_conj, Complex.conj_natCast]
        field_simp
      rw [gramInner, Finset.sum_congr rfl fun k _ => hterm k,
        Fin.sum_univ_eq_sum_range (fun k => (residual f q).coeff k * pmode z hh k)]
      simp only [residual, coeff_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sum_coeff_mul_eq_zero f q (pmode z hh) h.1 (fun j _ => rec_pmode hlt j), sub_zero]
      simp [coeff_one, pmode, zeroMode]
    | zero => simp [gramInner]
    | add a b _ _ iha ihb => rw [gramInner_add_right, iha, ihb, Pi.add_apply, map_add]
    | smul t a _ iha => rw [gramInner_smul_right, iha, Pi.smul_apply, smul_eq_mul, map_mul]

end Lemma7Proof

theorem lemma7_gram_representation (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal ω f fun q => ∀ n : ℕ,
      (∃ p, IsRepresenter ω f (n + f.natDegree) p) ∧
      ∀ p, IsRepresenter ω f (n + f.natDegree) p →
        (∀ k : Fin (n + f.natDegree + 1),
          (residual f (q n)).coeff k.val = ((recipWeight ω k.val : ℝ) : ℂ) * p k) ∧
        ((energy ω (residual f (q n)) : ℝ) : ℂ) = (residual f (q n)).eval 0 ∧
        (residual f (q n)).eval 0 = p 0 ∧
        IsLUB (evalSqSet ω f (n + f.natDegree)) (energy ω (residual f (q n))) := by
  have hpos := hω.2
  refine ⟨exists_optimalSequence ω (fun k => (hpos k).le) f, fun q hq n => ?_⟩
  have hR := Lemma7Proof.isRepresenter_residual hω hf hi (hq n)
  refine ⟨⟨_, hR⟩, fun p hp => ?_⟩
  have hpe := Lemma7Proof.representer_unique hpos hp hR
  subst hpe
  set r := residual f (q n) with hr
  set E := energy ω r with hEdef
  have hE : (E : ℂ) = r.coeff 0 := IsOptimal.energy_eq (fun k => (hpos k).le) hω.1 (hq n)
  have hr0 : r.eval 0 = r.coeff 0 := (coeff_zero_eq_eval_zero r).symm
  have hE0 : 0 ≤ E := Support.energy_nonneg ω (fun k => (hpos k).le) r
  set cv : Fin (n + f.natDegree + 1) → ℂ := fun k => (ω k.val : ℂ) * r.coeff k.val with hcv
  have hc0 : cv 0 = (E : ℂ) := by simp [hcv, hω.1, hE]
  have hPsum : ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val * ‖cv k‖ ^ 2 = E := by
    have h1 := Lemma7Proof.gramInner_self ω _ cv
    rw [hR.2 cv hR.1, hc0, Complex.conj_ofReal] at h1
    exact_mod_cast h1.symm
  refine ⟨fun k => ?_, by rw [hE, hr0], by rw [hr0, hc0, hE], ?_⟩
  · simp only [hcv, recipWeight, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.2 (hpos k.val).ne']
  · refine IsGreatest.isLUB ⟨?_, ?_⟩
    · by_cases hEz : E = 0
      · exact ⟨0, Submodule.zero_mem _, by simp [gramNorm], by simp [hEz]⟩
      · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEz)
        have hs : 0 < Real.sqrt E := Real.sqrt_pos.2 hEpos
        refine ⟨(((Real.sqrt E)⁻¹ : ℝ) : ℂ) • cv, Submodule.smul_mem _ _ hR.1, ?_, ?_⟩
        · have hsum : ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val *
              ‖((((Real.sqrt E)⁻¹ : ℝ) : ℂ) • cv) k‖ ^ 2 = (Real.sqrt E)⁻¹ ^ 2 * E := by
            have h2 : ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val *
                ‖((((Real.sqrt E)⁻¹ : ℝ) : ℂ) • cv) k‖ ^ 2 = (Real.sqrt E)⁻¹ ^ 2 *
                  ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val * ‖cv k‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
              ring
            rw [h2, hPsum]
          rw [gramNorm, hsum, inv_pow, Real.sq_sqrt hE0, inv_mul_cancel₀ hEz, Real.sqrt_one]
        · rw [Pi.smul_apply, smul_eq_mul, hc0, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hs.le), Real.norm_of_nonneg hE0, mul_pow,
            inv_pow, Real.sq_sqrt hE0]
          field_simp
    · rintro x ⟨a, ha, hn, rfl⟩
      have hW (k : Fin (n + f.natDegree + 1)) : 0 ≤ recipWeight ω k.val :=
        (inv_pos.2 (hpos _)).le
      have hA0 : 0 ≤ ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val * ‖a k‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hW k) (sq_nonneg _)
      have hA : ∑ k : Fin (n + f.natDegree + 1), recipWeight ω k.val * ‖a k‖ ^ 2 ≤ 1 := by
        rw [gramNorm] at hn
        rw [← Real.sq_sqrt hA0]
        nlinarith [Real.sqrt_nonneg (∑ k : Fin (n + f.natDegree + 1),
          recipWeight ω k.val * ‖a k‖ ^ 2)]
      have hcs := Lemma7Proof.norm_gramInner_sq_le hpos _ cv a
      rw [hR.2 a ha, Complex.norm_conj, hPsum] at hcs
      calc ‖a 0‖ ^ 2 ≤ E * _ := hcs
        _ ≤ E * 1 := mul_le_mul_of_nonneg_left hA hE0
        _ = E := mul_one E

end OptimalApproximantsOq6MultipleZeros
