/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.SupportingLemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Proof of Lemma 11 (Gram bound on a block), formalized by `lemma11_block_gram_bound`. -/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

namespace Lemma11Proof

/-! ### Elementary sums -/

/-- Abel summation of a monotone real sequence against a unimodular geometric sequence. -/
theorem norm_one_sub_mul_sum_le {w : ℂ} (hw : ‖w‖ = 1) {g : ℕ → ℝ} (h0 : 0 ≤ g 0)
    (hg : Monotone g) (a L : ℕ) :
    ‖(1 - w) * ∑ i ∈ Finset.range L, w ^ (a + i) * (g i : ℂ)‖ ≤ 2 * g L := by
  have hpos : ∀ n, 0 ≤ g n := fun n => h0.trans (hg (Nat.zero_le n))
  have aux : ∀ n : ℕ, ‖(1 - w) * ∑ i ∈ Finset.range (n + 1), w ^ (a + i) * (g i : ℂ) +
      w ^ (a + n + 1) * (g n : ℂ)‖ ≤ g n := by
    intro n
    induction n with
    | zero =>
      have h1 : (1 - w) * ∑ i ∈ Finset.range (0 + 1), w ^ (a + i) * (g i : ℂ) +
          w ^ (a + 0 + 1) * (g 0 : ℂ) = w ^ a * (g 0 : ℂ) := by
        simp only [zero_add, Finset.sum_range_one, add_zero]
        ring
      rw [h1, norm_mul, norm_pow, hw, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg h0]
    | succ n ih =>
      have h1 : (1 - w) * ∑ i ∈ Finset.range (n + 1 + 1), w ^ (a + i) * (g i : ℂ) +
          w ^ (a + (n + 1) + 1) * (g (n + 1) : ℂ) =
          ((1 - w) * ∑ i ∈ Finset.range (n + 1), w ^ (a + i) * (g i : ℂ) +
            w ^ (a + n + 1) * (g n : ℂ)) +
            w ^ (a + n + 1) * ((g (n + 1) - g n : ℝ) : ℂ) := by
        rw [Finset.sum_range_succ _ (n + 1)]
        push_cast
        ring
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hw, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ n)))]
      linarith
  cases L with
  | zero => simpa using hpos 0
  | succ n =>
    have h1 := aux n
    have h2 : ‖w ^ (a + n + 1) * (g n : ℂ)‖ = g n := by
      rw [norm_mul, norm_pow, hw, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hpos n)]
    have h3 := norm_sub_le
      ((1 - w) * ∑ i ∈ Finset.range (n + 1), w ^ (a + i) * (g i : ℂ) +
        w ^ (a + n + 1) * (g n : ℂ)) (w ^ (a + n + 1) * (g n : ℂ))
    rw [add_sub_cancel_right] at h3
    have h4 := hg (Nat.le_succ n)
    linarith

/-- The squared norm of a finite sum: diagonal part plus the real parts of the cross terms. -/
theorem norm_sq_sum (Z : Finset ℂ) (c : ℂ → ℂ) :
    ‖∑ ζ ∈ Z, c ζ‖ ^ 2 = ∑ ζ ∈ Z, ‖c ζ‖ ^ 2 +
      ∑ ζ ∈ Z, ∑ ξ ∈ Z.erase ζ, (c ζ * starRingEnd ℂ (c ξ)).re := by
  have key : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [key, map_sum, Finset.sum_mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  rw [Complex.re_sum, ← Finset.add_sum_erase Z _ hζ, key]

/-- A sum over `range (m * K)` grouped into `m` runs of length `K`. -/
theorem sum_range_mul (F : ℕ → ℝ) (m K : ℕ) :
    ∑ i ∈ Finset.range (m * K), F i =
      ∑ t ∈ Finset.range m, ∑ s ∈ Finset.range K, F (t * K + s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `|y^h - x^h| ≤ h |y - x|` in the closed unit disc. -/
theorem norm_pow_sub_pow_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ℕ) :
    ‖y ^ h - x ^ h‖ ≤ h * ‖y - x‖ := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h0 : y ^ (h + 1) - x ^ (h + 1) = y * (y ^ h - x ^ h) + x ^ h * (y - x) := by ring
    rw [h0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖y‖ * ‖y ^ h - x ^ h‖ ≤ 1 * (h * ‖y - x‖) :=
      mul_le_mul hy ih (norm_nonneg _) zero_le_one
    have h2 : ‖x‖ ^ h * ‖y - x‖ ≤ 1 * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
    push_cast
    linarith

/-- A sum of products with bounded second factors. -/
theorem norm_sum_mul_le (μ : ℕ) (β z : ℕ → ℂ) (T : ℝ) (hz : ∀ h < μ, ‖z h‖ ≤ T) :
    ‖∑ h ∈ Finset.range μ, β h * z h‖ ≤ T * ∑ h ∈ Finset.range μ, ‖β h‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz h (Finset.mem_range.mp hh)) (norm_nonneg _)

/-! ### Sampling a polynomial of degree `< m` at `m` equally spaced nodes -/

/-- The sum of `|q(tκ + δ)|²` over `t < m`, for `q` with coefficient vector `b`. -/
noncomputable def sampleForm (m : ℕ) (p : ℝ × ℝ × (Fin m → ℂ)) : ℝ :=
  ∑ t : Fin m, ‖∑ h : Fin m, p.2.2 h * ((((t : ℕ) : ℝ) * p.1 + p.2.1 : ℝ) : ℂ) ^ (h : ℕ)‖ ^ 2

theorem continuous_sampleForm (m : ℕ) : Continuous (sampleForm m) := by
  unfold sampleForm
  fun_prop

theorem sampleForm_nonneg (m : ℕ) (p : ℝ × ℝ × (Fin m → ℂ)) : 0 ≤ sampleForm m p :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sampleForm_smul (m : ℕ) (κ δ r : ℝ) (b : Fin m → ℂ) :
    sampleForm m (κ, δ, r • b) = r ^ 2 * sampleForm m (κ, δ, b) := by
  simp only [sampleForm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∑ h : Fin m, (r • b) h * ((((t : ℕ) : ℝ) * κ + δ : ℝ) : ℂ) ^ (h : ℕ) =
      (r : ℂ) * ∑ h : Fin m, b h * ((((t : ℕ) : ℝ) * κ + δ : ℝ) : ℂ) ^ (h : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Pi.smul_apply, Complex.real_smul]
    ring
  rw [h1, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

theorem sampleForm_pos {m : ℕ} {κ δ : ℝ} (hκ : 0 < κ) {b : Fin m → ℂ} (hb : b ≠ 0) :
    0 < sampleForm m (κ, δ, b) := by
  by_contra hcon
  have hnn : ∀ t ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ‖∑ h : Fin m, b h * ((((t : ℕ) : ℝ) * κ + δ : ℝ) : ℂ) ^ (h : ℕ)‖ ^ 2 :=
    fun t _ => by positivity
  have hzero : sampleForm m (κ, δ, b) = 0 :=
    le_antisymm (not_lt.mp hcon) (sampleForm_nonneg m _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  let P : Poly := ∑ h : Fin m, C (b h) * X ^ (h : ℕ)
  have hdeg : P.degree < m := Polynomial.degree_sum_fin_lt b
  have heval : ∀ t : Fin m, P.eval ((((t : ℕ) : ℝ) * κ + δ : ℝ) : ℂ) = 0 := by
    intro t
    have h1 := hall t (Finset.mem_univ t)
    rw [sq_eq_zero_iff, norm_eq_zero] at h1
    rw [← h1, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp
  have hinj : Function.Injective fun t : Fin m => ((((t : ℕ) : ℝ) * κ + δ : ℝ) : ℂ) := by
    intro s t hst
    have h1 : ((s : ℕ) : ℝ) * κ + δ = ((t : ℕ) : ℝ) * κ + δ := Complex.ofReal_injective hst
    have h2 : ((s : ℕ) : ℝ) = ((t : ℕ) : ℝ) :=
      mul_right_cancel₀ hκ.ne' (add_right_cancel h1)
    exact Fin.ext (by exact_mod_cast h2)
  have hP0 : P = 0 := by
    by_contra hne
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj heval ?_)
    rw [Fintype.card_fin]
    exact (natDegree_lt_iff_degree_lt hne).mpr hdeg
  apply hb
  funext h
  have hcoef : P.coeff (h : ℕ) = b h := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single h]
    · simp
    · intro t _ hne
      rw [coeff_C_mul_X_pow]
      split_ifs with e
      · exact absurd (Fin.ext e.symm) hne
      · rfl
    · simp
  rw [← hcoef, hP0]
  simp

/-- The sampling form dominates the squared sup norm, uniformly over a compact node range. -/
theorem sampleForm_lower (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ κ δ : ℝ, 1 / (2 * (m : ℝ)) ≤ κ →
    κ ≤ 1 / (m : ℝ) → 0 ≤ δ → δ ≤ 1 → ∀ b : Fin m → ℂ, c * ‖b‖ ^ 2 ≤ sampleForm m (κ, δ, b) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, one_pos, fun κ δ _ _ _ _ b => ?_⟩
    have hb : b = 0 := Subsingleton.elim _ _
    simp [hb, sampleForm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : IsCompact (Set.Icc (1 / (2 * (m : ℝ))) (1 / (m : ℝ)) ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin m → ℂ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  obtain ⟨c, hc, hmin⟩ := hS.exists_forall_le' (continuous_sampleForm m).continuousOn
    (a := 0) (by
      rintro ⟨κ, δ, b⟩ ⟨hκ, _, hb⟩
      refine sampleForm_pos (lt_of_lt_of_le (by positivity) hκ.1) ?_
      rintro rfl
      simp at hb)
  refine ⟨c, hc, fun κ δ hκ1 hκ2 hδ1 hδ2 b => ?_⟩
  by_cases hb : b = 0
  · simpa [hb] using sampleForm_nonneg m (κ, δ, 0)
  have hr : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hmem : (κ, δ, (‖b‖⁻¹ : ℝ) • b) ∈ Set.Icc (1 / (2 * (m : ℝ))) (1 / (m : ℝ)) ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin m → ℂ) 1) := by
    refine ⟨⟨hκ1, hκ2⟩, ⟨hδ1, hδ2⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 := hmin _ hmem
  rw [sampleForm_smul, inv_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖b‖)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hr 2).ne', one_mul] at h2
  linarith

/-- Uniform sampling bound on the grid `i / L`, `i < L`. -/
theorem sample_lower (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 2 * m ≤ L → ∀ b : ℕ → ℂ,
    c * L * ∑ h ∈ Finset.range m, ‖b h‖ ^ 2 ≤ ∑ i ∈ Finset.range L,
      ‖∑ h ∈ Finset.range m, b h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, one_pos, fun L _ b => ?_⟩
    simp
  obtain ⟨c0, hc0, hlow⟩ := sampleForm_lower m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨c0 / (2 * (m : ℝ) ^ 2), by positivity, fun L hL b => ?_⟩
  set K : ℕ := L / m with hK
  have hKm : m * K ≤ L := Nat.mul_div_le L m
  have hLK : L < m * (K + 1) := Nat.lt_mul_div_succ L hm
  have hK1 : 1 ≤ K := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKL : (L : ℝ) ≤ 2 * m * K := by
    have h1 : L ≤ 2 * m * K := by nlinarith
    exact_mod_cast h1
  have hKm' : (m : ℝ) * K ≤ L := by exact_mod_cast hKm
  set F : ℕ → ℝ := fun i =>
    ‖∑ h ∈ Finset.range m, b h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 with hF
  set Sb : ℝ := ∑ h ∈ Finset.range m, ‖b h‖ ^ 2 with hSb
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun _ _ => by positivity
  have hrun : ∀ s ∈ Finset.range K, c0 / m * Sb ≤ ∑ t ∈ Finset.range m, F (t * K + s) := by
    intro s hs
    have hs' : s < K := Finset.mem_range.mp hs
    have hsK : (s : ℝ) ≤ K := by exact_mod_cast hs'.le
    have hκ1 : 1 / (2 * (m : ℝ)) ≤ (K : ℝ) / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      linarith
    have hκ2 : (K : ℝ) / L ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ hL0 hm']
      linarith
    have hδ2 : (s : ℝ) / L ≤ 1 := by
      rw [div_le_one hL0]
      have : (K : ℝ) ≤ m * K := by nlinarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
      linarith
    have h1 := hlow ((K : ℝ) / L) ((s : ℝ) / L) hκ1 hκ2 (by positivity) hδ2 (fun h => b h)
    have h2 : sampleForm m ((K : ℝ) / L, (s : ℝ) / L, fun h : Fin m => b h) =
        ∑ t ∈ Finset.range m, F (t * K + s) := by
      simp only [sampleForm, hF]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_range]
      have h3 : (((t : ℕ) : ℝ) * ((K : ℝ) / L) + (s : ℝ) / L : ℝ) =
          (((t : ℕ) * K + s : ℕ) : ℝ) / L := by
        push_cast
        ring
      rw [h3]
    have h4 : Sb ≤ m * ‖(fun h : Fin m => b h)‖ ^ 2 := by
      rw [hSb, Finset.sum_range]
      calc ∑ h : Fin m, ‖b h‖ ^ 2 ≤ ∑ _h : Fin m, ‖(fun h : Fin m => b h)‖ ^ 2 :=
            Finset.sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_pi_norm (fun h : Fin m => b h) h) 2
        _ = m * ‖(fun h : Fin m => b h)‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h2]
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hm']
    nlinarith
  calc c0 / (2 * (m : ℝ) ^ 2) * L * Sb ≤ K * (c0 / m * Sb) := by
        have h1 : c0 / (2 * (m : ℝ) ^ 2) * L * Sb = c0 / m * Sb * (L / (2 * m)) := by
          field_simp
        have h2 : (L : ℝ) / (2 * m) ≤ K := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        rw [h1, mul_comm (K : ℝ)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∑ _s ∈ Finset.range K, c0 / m * Sb := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range m, F (t * K + s) := Finset.sum_le_sum hrun
    _ = ∑ i ∈ Finset.range (m * K), F i := by rw [sum_range_mul, Finset.sum_comm]
    _ ≤ ∑ i ∈ Finset.range L, F i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKm)
          fun _ _ _ => by positivity

/-! ### The cross terms -/

/-- The oscillating sum for two distinct points of the unit circle. -/
theorem norm_cross_sum_le {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) (hne : ζ ≠ ξ) (a L n : ℕ) :
    ‖∑ i ∈ Finset.range L, (starRingEnd ℂ ζ * ξ) ^ (a + i) *
      (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ n‖ ≤ 2 * ‖ζ - ξ‖⁻¹ := by
  have hw1 : ‖starRingEnd ℂ ζ * ξ‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hζ, hξ, one_mul]
  have hsub : ‖1 - starRingEnd ℂ ζ * ξ‖ = ‖ζ - ξ‖ := by
    have h1 : ζ - ξ = ζ * (1 - starRingEnd ℂ ζ * ξ) := by
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hζ]
      simp
    rw [h1, norm_mul, hζ, one_mul]
  have hpos : 0 < ‖ζ - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmono : Monotone fun i : ℕ => ((i : ℝ) / (L : ℝ)) ^ n := fun i j hij =>
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg L)) n
  have hgL : ((L : ℝ) / (L : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by positivity) (div_self_le_one _)
  have h1 := norm_one_sub_mul_sum_le hw1 (g := fun i : ℕ => ((i : ℝ) / (L : ℝ)) ^ n)
    (by positivity) hmono a L
  simp only [Complex.ofReal_pow] at h1
  rw [norm_mul, hsub] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  linarith

/-- The cross term of two modes on a block, bounded through its monomial expansion. -/
theorem cross_bound {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) (hne : ζ ≠ ξ) (a L m n : ℕ)
    (b b' : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range L,
      (starRingEnd ℂ ζ ^ (a + i) *
        ∑ h ∈ Finset.range m, b h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h) *
      starRingEnd ℂ (starRingEnd ℂ ξ ^ (a + i) *
        ∑ h ∈ Finset.range n, b' h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h)‖ ≤
      2 * ‖ζ - ξ‖⁻¹ * ((∑ h ∈ Finset.range m, ‖b h‖) * ∑ h ∈ Finset.range n, ‖b' h‖) := by
  have h1 : ∀ i : ℕ,
      (starRingEnd ℂ ζ ^ (a + i) *
        ∑ h ∈ Finset.range m, b h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h) *
      starRingEnd ℂ (starRingEnd ℂ ξ ^ (a + i) *
        ∑ h ∈ Finset.range n, b' h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h) =
      ∑ h ∈ Finset.range m, ∑ h' ∈ Finset.range n, (b h * starRingEnd ℂ (b' h')) *
        ((starRingEnd ℂ ζ * ξ) ^ (a + i) * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ (h + h')) := by
    intro i
    simp only [map_mul, map_pow, map_sum, Complex.conj_conj, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← mul_pow, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_comm (s := Finset.range L) (t := Finset.range m)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h' _ => ?_
  rw [← Finset.mul_sum, norm_mul, norm_mul, RCLike.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cross_sum_le hζ hξ hne a L (h + h')) (by positivity)

/-- Cauchy--Schwarz over the pairs `(ζ, h)`. -/
theorem sq_sum_sum_le (Z : Finset ℂ) (μ : ℂ → ℕ) (β : ℂ → ℕ → ℂ) :
    (∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖) ^ 2 ≤
      ((∑ ζ ∈ Z, μ ζ : ℕ) : ℝ) * ∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Z.sigma fun ζ => Finset.range (μ ζ))
    (f := fun x : (_ : ℂ) × ℕ => ‖β x.1 x.2‖)
  rw [Finset.card_sigma, Finset.sum_sigma, Finset.sum_sigma] at h
  simpa using h

/-- Diagonal lower bounds and cross-term upper bounds give a lower bound for the block sum. -/
theorem sum_lower (Z : Finset ℂ) (L : ℕ) (c : ℂ → ℕ → ℂ) (S A : ℂ → ℝ) (c1 Mx : ℝ)
    (hdiag : ∀ ζ ∈ Z, c1 * L * S ζ ≤ ∑ i ∈ Finset.range L, ‖c ζ i‖ ^ 2)
    (hoff : ∀ ζ ∈ Z, ∀ ξ ∈ Z, ζ ≠ ξ →
      ‖∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i)‖ ≤ Mx * (A ζ * A ξ))
    (hA : ∀ ζ ∈ Z, 0 ≤ A ζ) (hMx : 0 ≤ Mx) :
    c1 * L * ∑ ζ ∈ Z, S ζ - Mx * (∑ ζ ∈ Z, A ζ) ^ 2 ≤
      ∑ i ∈ Finset.range L, ‖∑ ζ ∈ Z, c ζ i‖ ^ 2 := by
  have h1 : ∑ i ∈ Finset.range L, ‖∑ ζ ∈ Z, c ζ i‖ ^ 2 =
      ∑ ζ ∈ Z, ∑ i ∈ Finset.range L, ‖c ζ i‖ ^ 2 +
      ∑ ζ ∈ Z, ∑ ξ ∈ Z.erase ζ, (∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i)).re := by
    rw [Finset.sum_congr rfl fun i _ => norm_sq_sum Z fun ζ => c ζ i, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.range L) (t := Z)]
    congr 1
    rw [Finset.sum_comm (s := Finset.range L) (t := Z)]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.re_sum]
  have h2 : ∀ ζ ∈ Z, ∀ ξ ∈ Z.erase ζ, -(Mx * (A ζ * A ξ)) ≤
      (∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i)).re := by
    intro ζ hζ ξ hξ
    have h3 := hoff ζ hζ ξ (Finset.mem_erase.mp hξ).2 (Finset.mem_erase.mp hξ).1.symm
    have h4 := Complex.abs_re_le_norm (∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i))
    have h5 := neg_abs_le (∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i)).re
    linarith
  have h3 : ∑ ζ ∈ Z, ∑ ξ ∈ Z.erase ζ, Mx * (A ζ * A ξ) ≤ Mx * (∑ ζ ∈ Z, A ζ) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ζ hζ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun ξ hξ _ => mul_nonneg hMx (mul_nonneg (hA ζ hζ) (hA ξ hξ))
  have h4 : c1 * L * ∑ ζ ∈ Z, S ζ ≤ ∑ ζ ∈ Z, ∑ i ∈ Finset.range L, ‖c ζ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hdiag
  have h5 : -∑ ζ ∈ Z, ∑ ξ ∈ Z.erase ζ, Mx * (A ζ * A ξ) ≤
      ∑ ζ ∈ Z, ∑ ξ ∈ Z.erase ζ, (∑ i ∈ Finset.range L, c ζ i * starRingEnd ℂ (c ξ i)).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun ζ hζ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun ξ hξ => h2 ζ hζ ξ hξ
  rw [h1]
  linarith

/-! ### The Gram bound for abstract coefficients -/

/-- First claim of Lemma 11 for a finite set `Z` of points of the unit circle, degrees `μ`,
and arbitrary coefficients `β`. -/
theorem gram_lower (Z : Finset ℂ) (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (μ : ℂ → ℕ) :
    ∃ L0 : ℕ, 2 ≤ L0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, L0 ≤ L → ∀ (a : ℕ) (β : ℂ → ℕ → ℂ),
      c * ∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2 ≤
        1 / (L : ℝ) * ∑ i ∈ Finset.range L, ‖∑ ζ ∈ Z, starRingEnd ℂ ζ ^ (a + i) *
          ∑ h ∈ Finset.range (μ ζ), β ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 := by
  choose cs hcs0 hcs using sample_lower
  have hsum0 : 0 ≤ ∑ ζ ∈ Z, (cs (μ ζ))⁻¹ :=
    Finset.sum_nonneg fun ζ _ => (inv_pos.mpr (hcs0 _)).le
  have hc1pos : 0 < (∑ ζ ∈ Z, (cs (μ ζ))⁻¹ + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hc1le : ∀ ζ ∈ Z, (∑ ζ ∈ Z, (cs (μ ζ))⁻¹ + 1)⁻¹ ≤ cs (μ ζ) := by
    intro ζ hζ
    have h1 := Finset.single_le_sum (f := fun ζ => (cs (μ ζ))⁻¹)
      (fun ζ _ => (inv_pos.mpr (hcs0 (μ ζ))).le) hζ
    exact inv_le_of_inv_le₀ (hcs0 _) (by linarith)
  generalize (∑ ζ ∈ Z, (cs (μ ζ))⁻¹ + 1)⁻¹ = c1 at hc1pos hc1le
  have hM0 : 0 ≤ ∑ ζ ∈ Z, ∑ ξ ∈ Z, ‖ζ - ξ‖⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hMle : ∀ ζ ∈ Z, ∀ ξ ∈ Z, ‖ζ - ξ‖⁻¹ ≤ ∑ ζ ∈ Z, ∑ ξ ∈ Z, ‖ζ - ξ‖⁻¹ := by
    intro ζ hζ ξ hξ
    have h1 := Finset.single_le_sum (f := fun ξ => ‖ζ - ξ‖⁻¹) (fun _ _ => by positivity) hξ
    have h2 := Finset.single_le_sum (f := fun ζ => ∑ ξ ∈ Z, ‖ζ - ξ‖⁻¹)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hζ
    exact h1.trans h2
  generalize ∑ ζ ∈ Z, ∑ ξ ∈ Z, ‖ζ - ξ‖⁻¹ = M at hM0 hMle
  have hμD : ∀ ζ ∈ Z, μ ζ ≤ ∑ ζ ∈ Z, μ ζ := fun ζ hζ =>
    Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) hζ
  have hcs2 := sq_sum_sum_le Z μ
  generalize ∑ ζ ∈ Z, μ ζ = D at hμD hcs2
  have hR0 : 0 ≤ 2 * M * D := by positivity
  refine ⟨2 + 2 * D + ⌈2 * (2 * M * D) / c1⌉₊, by omega, c1 / 2, by positivity,
    fun L hL a β => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hLR : 2 * M * D ≤ c1 / 2 * L := by
    have h1 : 2 * (2 * M * D) / c1 ≤ (L : ℝ) := by
      have h2 : (⌈2 * (2 * M * D) / c1⌉₊ : ℝ) ≤ L := by
        exact_mod_cast (by omega : ⌈2 * (2 * M * D) / c1⌉₊ ≤ L)
      exact (Nat.le_ceil _).trans h2
    rw [div_le_iff₀ hc1pos] at h1
    linarith
  have hB0 : 0 ≤ ∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have key : c1 * L * ∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2 -
      2 * M * (∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖) ^ 2 ≤
      ∑ i ∈ Finset.range L, ‖∑ ζ ∈ Z, starRingEnd ℂ ζ ^ (a + i) *
        ∑ h ∈ Finset.range (μ ζ), β ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 := by
    refine sum_lower Z L
      (fun ζ i => starRingEnd ℂ ζ ^ (a + i) *
        ∑ h ∈ Finset.range (μ ζ), β ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h)
      (fun ζ => ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2)
      (fun ζ => ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖) c1 (2 * M)
      (fun ζ hζ => ?_) (fun ζ hζ ξ hξ hne => ?_)
      (fun ζ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    · have h1 := hcs (μ ζ) L (by have := hμD ζ hζ; omega) (β ζ)
      have h0 : ∀ i ∈ Finset.range L, ‖starRingEnd ℂ ζ ^ (a + i) *
          ∑ h ∈ Finset.range (μ ζ), β ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 =
          ‖∑ h ∈ Finset.range (μ ζ), β ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 :=
        fun i _ => by rw [norm_mul, norm_pow, RCLike.norm_conj, hZ ζ hζ, one_pow, one_mul]
      rw [Finset.sum_congr rfl h0]
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hc1le ζ hζ) hL0.le)
        (Finset.sum_nonneg fun _ _ => by positivity)
    · refine (cross_bound (hZ ζ hζ) (hZ ξ hξ) hne a L (μ ζ) (μ ξ) (β ζ) (β ξ)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      have := hMle ζ hζ ξ hξ
      linarith
  have h6 : 2 * M * (∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖) ^ 2 ≤
      2 * M * (D * ∑ ζ ∈ Z, ∑ h ∈ Finset.range (μ ζ), ‖β ζ h‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hcs2 β) (by positivity)
  have h7 := mul_le_mul_of_nonneg_right hLR hB0
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hL0]
  linarith

/-! ### From the polynomials `p_j` to the coefficients `β_{jh}` -/

/-- `p(a + L x) = Σ_h β_h x^h` with `β_h` the coefficients of `p(a + L X)`. -/
theorem eval_block {p : Poly} {μ : ℕ} (hp : p.degree < (μ : WithBot ℕ)) (hμ : 0 < μ)
    (a L : ℕ) (x : ℂ) :
    p.eval ((a : ℂ) + (L : ℂ) * x) = ∑ h ∈ Finset.range μ,
      (p.comp (C (a : ℂ) + C (L : ℂ) * X)).coeff h * x ^ h := by
  have hnat : (p.comp (C (a : ℂ) + C (L : ℂ) * X)).natDegree < μ := by
    by_cases hp0 : p = 0
    · simpa [hp0] using hμ
    · have h1 : p.natDegree < μ := (natDegree_lt_iff_degree_lt hp0).mpr hp
      have h2 : (C (a : ℂ) + C (L : ℂ) * X : Poly).natDegree ≤ 1 := by
        rw [add_comm, natDegree_add_C]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc (p.comp (C (a : ℂ) + C (L : ℂ) * X)).natDegree
          ≤ p.natDegree * (C (a : ℂ) + C (L : ℂ) * X : Poly).natDegree := natDegree_comp_le
        _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ h2
        _ < μ := by rwa [mul_one]
  rw [← eval_eq_sum_range' hnat, eval_comp]
  simp

end Lemma11Proof

/-! ### Lemma 11 -/

theorem lemma11_block_gram_bound (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ∃ L0 : ℕ, 2 ≤ L0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ BlockGramBound f L0 c C := by
  have _ := hω
  have _ := ha
  have _ := hd
  have _ := hi
  have _ := hζ
  have _ := hS
  obtain ⟨L0, hL0, c, hc, hgram⟩ := Lemma11Proof.gram_lower (circleZeros f)
    (fun ζ hζ' => (Finset.mem_filter.mp hζ').2) (fun ζ => f.rootMultiplicity ζ)
  have hμD : ∀ ζ ∈ circleZeros f,
      f.rootMultiplicity ζ ≤ ∑ ζ ∈ circleZeros f, f.rootMultiplicity ζ := fun ζ hζ' =>
    Finset.single_le_sum (f := fun ζ => f.rootMultiplicity ζ) (fun _ _ => Nat.zero_le _) hζ'
  generalize ∑ ζ ∈ circleZeros f, f.rootMultiplicity ζ = D at hμD
  have hs0 : 0 ≤ Real.sqrt ((D : ℝ) / c) := Real.sqrt_nonneg _
  have hT00 : (0 : ℝ) < 2 ^ D + D + 1 := by positivity
  refine ⟨L0, hL0, c, hc, (2 ^ D + D + 1) * (Real.sqrt ((D : ℝ) / c) + 1), by positivity, ?_⟩
  intro L hL a pj hpj
  have hLpos : 0 < L := by omega
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hμ : ∀ ζ ∈ circleZeros f, 0 < f.rootMultiplicity ζ := by
    intro ζ hζ'
    have h1 : ζ ∈ f.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hζ').1
    exact (rootMultiplicity_pos hf).mpr (isRoot_of_mem_roots h1)
  have hev : ∀ ζ ∈ circleZeros f, ∀ x : ℂ, (pj ζ).eval ((a : ℂ) + (L : ℂ) * x) =
      ∑ h ∈ Finset.range (f.rootMultiplicity ζ), blockBeta pj a L ζ h * x ^ h :=
    fun ζ hζ' x => Lemma11Proof.eval_block (hpj ζ hζ') (hμ ζ hζ') a L x
  have hsum : ∑ k ∈ Finset.Ico a (a + L), ‖circlePart f pj k‖ ^ 2 =
      ∑ i ∈ Finset.range L, ‖∑ ζ ∈ circleZeros f, starRingEnd ℂ ζ ^ (a + i) *
        ∑ h ∈ Finset.range (f.rootMultiplicity ζ),
          blockBeta pj a L ζ h * (((i : ℝ) / (L : ℝ) : ℝ) : ℂ) ^ h‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold circlePart
    congr 2
    refine Finset.sum_congr rfl fun ζ hζ' => ?_
    rw [← hev ζ hζ']
    congr 2
    push_cast
    field_simp
  have hfirst : c * blockBetaSq f pj a L ≤
      1 / (L : ℝ) * ∑ k ∈ Finset.Ico a (a + L), ‖circlePart f pj k‖ ^ 2 := by
    rw [hsum]
    exact hgram L hL a (blockBeta pj a L)
  refine ⟨hfirst, fun haL ζ hζ' => ?_⟩
  have hσ0 : 0 ≤ blockRms (circlePart f pj) a L := Real.sqrt_nonneg _
  have hA0 : 0 ≤ ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAσ : ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ≤
      Real.sqrt ((D : ℝ) / c) * blockRms (circlePart f pj) a L := by
    have h1 : (∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖) ^ 2 ≤
        (f.rootMultiplicity ζ : ℝ) *
          ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (f.rootMultiplicity ζ))
        (f := fun h => ‖blockBeta pj a L ζ h‖)
      simpa using h
    have h2 : ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2 ≤
        blockBetaSq f pj a L :=
      Finset.single_le_sum
        (f := fun ζ => ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hζ'
    have h3 : (0 : ℝ) ≤ ∑ h ∈ Finset.range (f.rootMultiplicity ζ),
        ‖blockBeta pj a L ζ h‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have h4 : (f.rootMultiplicity ζ : ℝ) ≤ D := by exact_mod_cast hμD ζ hζ'
    have h5 : (∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖) ^ 2 ≤
        (D : ℝ) / c * ((L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico a (a + L), ‖circlePart f pj k‖ ^ 2) := by
      rw [← one_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      have h6 : (f.rootMultiplicity ζ : ℝ) *
          ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2 ≤
          (D : ℝ) * blockBetaSq f pj a L :=
        mul_le_mul h4 h2 h3 (Nat.cast_nonneg D)
      have h7 := mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg (α := ℝ) D)
      nlinarith
    calc ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖
        = Real.sqrt ((∑ h ∈ Finset.range (f.rootMultiplicity ζ),
            ‖blockBeta pj a L ζ h‖) ^ 2) := (Real.sqrt_sq hA0).symm
      _ ≤ Real.sqrt ((D : ℝ) / c *
            ((L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico a (a + L), ‖circlePart f pj k‖ ^ 2)) :=
          Real.sqrt_le_sqrt h5
      _ = Real.sqrt ((D : ℝ) / c) * blockRms (circlePart f pj) a L := by
          rw [Real.sqrt_mul (by positivity)]
          rfl
  have hT : ∀ T : ℝ, T ≤ 2 ^ D + D + 1 →
      T * ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ≤
      (2 ^ D + D + 1) * (Real.sqrt ((D : ℝ) / c) + 1) * blockRms (circlePart f pj) a L :=
    fun T hT2 =>
      calc T * ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖
          ≤ (2 ^ D + D + 1) *
            (Real.sqrt ((D : ℝ) / c) * blockRms (circlePart f pj) a L) :=
            (mul_le_mul_of_nonneg_right hT2 hA0).trans
              (mul_le_mul_of_nonneg_left hAσ hT00.le)
        _ ≤ (2 ^ D + D + 1) *
            ((Real.sqrt ((D : ℝ) / c) + 1) * blockRms (circlePart f pj) a L) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hσ0) hT00.le
        _ = _ := by ring
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hpow0 : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := hev ζ hζ' (-(a : ℂ) / (L : ℂ))
    have h2 : (a : ℂ) + (L : ℂ) * (-(a : ℂ) / (L : ℂ)) = 0 := by
      field_simp
      ring
    rw [h2] at h1
    rw [h1]
    refine (Lemma11Proof.norm_sum_mul_le _ _ _ (2 ^ D) fun h hh => ?_).trans
      (hT _ (by linarith))
    have hx : ‖-(a : ℂ) / (L : ℂ)‖ ≤ 2 := by
      rw [norm_div, norm_neg, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ hL0']
      exact_mod_cast haL
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx h).trans
      (pow_le_pow_right₀ (by norm_num) (by have := hμD ζ hζ'; omega))
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk1
    have hiL : i < L := by omega
    have h1 := hev ζ hζ' ((i : ℂ) / (L : ℂ))
    have h2 : (a : ℂ) + (L : ℂ) * ((i : ℂ) / (L : ℂ)) = ((a + i : ℕ) : ℂ) := by
      push_cast
      field_simp
    rw [h2] at h1
    rw [h1]
    refine (Lemma11Proof.norm_sum_mul_le _ _ _ 1 fun h _ => ?_).trans (hT _ (by linarith))
    have hx : ‖(i : ℂ) / (L : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hL0']
      exact_mod_cast hiL.le
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk1
    have hiL : i < L := by omega
    have h1 := hev ζ hζ' ((i : ℂ) / (L : ℂ))
    have h2 : (a : ℂ) + (L : ℂ) * ((i : ℂ) / (L : ℂ)) = ((a + i : ℕ) : ℂ) := by
      push_cast
      field_simp
    rw [h2] at h1
    have h3 := hev ζ hζ' (((i : ℂ) + 1) / (L : ℂ))
    have h4 : (a : ℂ) + (L : ℂ) * (((i : ℂ) + 1) / (L : ℂ)) = ((a + i + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [h4] at h3
    have hx : ‖(i : ℂ) / (L : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hL0']
      exact_mod_cast hiL.le
    have hy : ‖((i : ℂ) + 1) / (L : ℂ)‖ ≤ 1 := by
      have h5 : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [h5, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hL0']
      exact_mod_cast hiL
    have hyx : ‖((i : ℂ) + 1) / (L : ℂ) - (i : ℂ) / (L : ℂ)‖ = 1 / (L : ℝ) := by
      rw [← sub_div, add_sub_cancel_left, norm_div, norm_one, Complex.norm_natCast]
    rw [h3, h1, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun h _ => (mul_sub (blockBeta pj a L ζ h) _ _).symm]
    have h6 := Lemma11Proof.norm_sum_mul_le (f.rootMultiplicity ζ) (blockBeta pj a L ζ)
      (fun h => (((i : ℂ) + 1) / (L : ℂ)) ^ h - ((i : ℂ) / (L : ℂ)) ^ h) ((D : ℝ) / L)
      (fun h hh => by
        refine (Lemma11Proof.norm_pow_sub_pow_le hx hy h).trans ?_
        rw [hyx, mul_one_div]
        have h7 : (h : ℝ) ≤ D := by exact_mod_cast (by have := hμD ζ hζ'; omega : h ≤ D)
        exact div_le_div_of_nonneg_right h7 hL0'.le)
    have h8 := mul_le_mul_of_nonneg_left h6 hL0'.le
    rw [← mul_assoc, mul_div_cancel₀ _ hL0'.ne'] at h8
    exact h8.trans (hT _ (by linarith))

end OptimalApproximantsOq6MultipleZeros
