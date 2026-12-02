/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Existence, uniqueness and normal equations for optimal approximants

For a positive weight, the optimal approximant of degree at most `n` is the
orthogonal projection of the constant one onto `{u f : deg u ≤ n}` in a finite
dimensional inner product space. It exists, it is unique when `f` is not zero,
and its residual is orthogonal to every multiple `u f` with `deg u ≤ n`.
-/

public section

open Polynomial
open scoped BigOperators ComplexConjugate

namespace OptimalApproximantsOq6MultipleZeros

/-- The energy as a sum over an initial range that contains the support. -/
theorem energy_eq_range (ω : Weight) (p : Poly) (M : ℕ) (hM : p.natDegree ≤ M) :
    energy ω p = ∑ k ∈ Finset.range (M + 1), ω k * ‖p.coeff k‖ ^ 2 := by
  apply Finset.sum_subset
  · exact (supp_subset_range (Nat.lt_succ_of_le hM))
  · intro k _ hk
    simp [notMem_support_iff.mp hk]

theorem natDegree_residual_le (f q : Poly) (n : ℕ) (hq : q.natDegree ≤ n) :
    (residual f q).natDegree ≤ n + f.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (Nat.add_le_add_right hq _)

/-- Coefficients up to degree `M`, scaled by the square root of the weight. -/
private noncomputable def emb (ω : Weight) (M : ℕ) : Poly →ₗ[ℂ] EuclideanSpace ℂ (Fin (M + 1)) where
  toFun p := WithLp.toLp 2 fun k => ((Real.sqrt (ω k) : ℝ) : ℂ) * p.coeff k
  map_add' p q := by
    ext k
    simp [mul_add]
  map_smul' c p := by
    ext k
    simp
    ring

private theorem emb_apply (ω : Weight) (M : ℕ) (p : Poly) (k : Fin (M + 1)) :
    emb ω M p k = ((Real.sqrt (ω k) : ℝ) : ℂ) * p.coeff k := rfl

private theorem norm_emb_sq (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (M : ℕ) (p : Poly)
    (hp : p.natDegree ≤ M) : ‖emb ω M p‖ ^ 2 = energy ω p := by
  rw [EuclideanSpace.norm_sq_eq, energy_eq_range ω p M hp,
    Finset.sum_range (fun k => ω k * ‖p.coeff k‖ ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [emb_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hω _)]

private theorem inner_emb (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (M : ℕ) (p q : Poly) :
    inner ℂ (emb ω M p) (emb ω M q) =
      ∑ k ∈ Finset.range (M + 1), (ω k : ℂ) * conj (p.coeff k) * q.coeff k := by
  rw [PiLp.inner_apply,
    Finset.sum_range (fun k => (ω k : ℂ) * conj (p.coeff k) * q.coeff k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [emb_apply, emb_apply, RCLike.inner_apply, map_mul]
  have h : ((Real.sqrt (ω k) : ℝ) : ℂ) * ((Real.sqrt (ω k) : ℝ) : ℂ) = (ω k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hω _)]
  have hc : (starRingEnd ℂ) ((Real.sqrt (ω k) : ℝ) : ℂ) = ((Real.sqrt (ω k) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hc, ← h]
  ring

/-- The scaled multiples `u f` with `deg u ≤ n`. -/
private noncomputable def multiples (ω : Weight) (f : Poly) (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (n + f.natDegree + 1))) :=
  (degreeLT ℂ (n + 1)).map ((emb ω (n + f.natDegree)).comp (LinearMap.mulRight ℂ f))

private theorem mem_multiples (ω : Weight) (f : Poly) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin (n + f.natDegree + 1))) :
    x ∈ multiples ω f n ↔ ∃ u : Poly, u.natDegree ≤ n ∧ emb ω (n + f.natDegree) (u * f) = x := by
  have key (u : Poly) : u ∈ degreeLT ℂ (n + 1) ↔ u.natDegree ≤ n := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
    rfl
  simp only [multiples, Submodule.mem_map, key, LinearMap.comp_apply, LinearMap.mulRight_apply]

private theorem emb_residual (ω : Weight) (f q : Poly) (M : ℕ) :
    emb ω M (residual f q) = emb ω M 1 - emb ω M (q * f) := by
  rw [residual, map_sub]

private theorem isOptimal_iff_iInf (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (f q : Poly) (n : ℕ)
    (hq : q.natDegree ≤ n) : IsOptimal ω f n q ↔
      ‖emb ω (n + f.natDegree) 1 - emb ω (n + f.natDegree) (q * f)‖ =
        ⨅ w : multiples ω f n, ‖emb ω (n + f.natDegree) 1 - w‖ := by
  have hbdd : BddBelow (Set.range fun w : multiples ω f n =>
      ‖emb ω (n + f.natDegree) 1 - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have he (p : Poly) (hp : p.natDegree ≤ n) :
      ‖emb ω (n + f.natDegree) 1 - emb ω (n + f.natDegree) (p * f)‖ ^ 2 =
        energy ω (residual f p) := by
    rw [← emb_residual, norm_emb_sq ω hω _ _ (natDegree_residual_le f p n hp)]
  constructor
  · rintro ⟨_, h⟩
    apply le_antisymm
    · apply le_ciInf
      rintro ⟨w, hw⟩
      obtain ⟨p, hp, rfl⟩ := (mem_multiples ω f n w).mp hw
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), he q hq, he p hp]
      exact h p hp
    · exact ciInf_le hbdd ⟨_, (mem_multiples ω f n _).mpr ⟨q, hq, rfl⟩⟩
  · intro h
    refine ⟨hq, fun p hp => ?_⟩
    rw [← he q hq, ← he p hp, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h]
    exact ciInf_le hbdd ⟨_, (mem_multiples ω f n _).mpr ⟨p, hp, rfl⟩⟩

/-- An optimal approximant of each degree exists. -/
theorem exists_isOptimal (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (f : Poly) (n : ℕ) :
    ∃ q, IsOptimal ω f n q := by
  obtain ⟨y, hy, h⟩ := (multiples ω f n).exists_norm_eq_iInf_of_complete_subspace
    (Submodule.complete_of_finiteDimensional _) (emb ω (n + f.natDegree) 1)
  obtain ⟨q, hq, rfl⟩ := (mem_multiples ω f n y).mp hy
  exact ⟨q, (isOptimal_iff_iInf ω hω f q n hq).mpr h⟩

theorem exists_optimalSequence (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (f : Poly) :
    ∃ q, OptimalSequence ω f q := by
  choose q hq using exists_isOptimal ω hω f
  exact ⟨q, hq⟩

/-- Normal equations: a polynomial `q` of degree at most `n` is optimal exactly when
its residual is orthogonal to all `u f` with `deg u ≤ n`. -/
theorem isOptimal_iff_normal (ω : Weight) (hω : ∀ k, 0 ≤ ω k) (f q : Poly) (n : ℕ)
    (hq : q.natDegree ≤ n) : IsOptimal ω f n q ↔ ∀ u : Poly, u.natDegree ≤ n →
      ∑ k ∈ Finset.range (n + f.natDegree + 1),
        (ω k : ℂ) * conj ((residual f q).coeff k) * (u * f).coeff k = 0 := by
  rw [isOptimal_iff_iInf ω hω f q n hq,
    (multiples ω f n).norm_eq_iInf_iff_inner_eq_zero
      ((mem_multiples ω f n _).mpr ⟨q, hq, rfl⟩)]
  simp only [← emb_residual]
  constructor
  · intro h u hu
    rw [← inner_emb ω hω]
    exact h _ ((mem_multiples ω f n _).mpr ⟨u, hu, rfl⟩)
  · intro h w hw
    obtain ⟨u, hu, rfl⟩ := (mem_multiples ω f n w).mp hw
    rw [inner_emb ω hω]
    exact h u hu

/-- The normal equations tested against `X ^ j f`: the weighted residual coefficients
satisfy the linear recurrence of `f` as long as the indices stay in range. -/
theorem IsOptimal.recurrence {ω : Weight} (hω : ∀ k, 0 ≤ ω k) {f q : Poly} {n : ℕ}
    (h : IsOptimal ω f n q) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range (f.natDegree + 1),
      conj (f.coeff i) * ((ω (j + i) : ℂ) * (residual f q).coeff (j + i)) = 0 := by
  have h0 := (isOptimal_iff_normal ω hω f q n h.1).mp h (X ^ j) (by simpa using hj)
  have hsub : (Finset.range (f.natDegree + 1)).image (j + ·) ⊆
      Finset.range (n + f.natDegree + 1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)] at h0
  · have h1 := congrArg conj h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm j i, coeff_X_pow_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  · intro k _ hk
    have hc : (X ^ j * f).coeff k = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with hjk
      · apply coeff_eq_zero_of_natDegree_lt
        by_contra! hlt
        exact hk (Finset.mem_image.mpr ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩)
      · rfl
    rw [hc, mul_zero]

/-- The minimal energy equals the constant coefficient of the residual. -/
theorem IsOptimal.energy_eq {ω : Weight} (hω : ∀ k, 0 ≤ ω k) (h0 : ω 0 = 1) {f q : Poly}
    {n : ℕ} (h : IsOptimal ω f n q) :
    (energy ω (residual f q) : ℂ) = (residual f q).coeff 0 := by
  have hn := (isOptimal_iff_normal ω hω f q n h.1).mp h q h.1
  have hqf (k : ℕ) : (q * f).coeff k = (1 : Poly).coeff k - (residual f q).coeff k := by
    rw [residual, coeff_sub, sub_sub_cancel]
  simp only [hqf, mul_sub, Finset.sum_sub_distrib] at hn
  rw [Finset.sum_range_succ'] at hn
  simp only [coeff_one_zero, h0] at hn
  have hz : ∑ k ∈ Finset.range (n + f.natDegree), (ω (k + 1) : ℂ) *
      conj ((residual f q).coeff (k + 1)) * (1 : Poly).coeff (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [coeff_one, ite_eq_right (by omega), mul_zero]
  rw [hz, sub_eq_zero] at hn
  have he : (energy ω (residual f q) : ℂ) = ∑ k ∈ Finset.range (n + f.natDegree + 1),
      (ω k : ℂ) * conj ((residual f q).coeff k) * (residual f q).coeff k := by
    rw [energy_eq_range ω _ _ (natDegree_residual_le f q n h.1), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← he] at hn
  have hc := congrArg conj hn
  simpa using hc.symm

/-- For a positive weight and a nonzero polynomial the optimal approximant is unique. -/
theorem IsOptimal.unique {ω : Weight} (hω : ∀ k, 0 < ω k) {f q q' : Poly} (hf : f ≠ 0)
    {n : ℕ} (h : IsOptimal ω f n q) (h' : IsOptimal ω f n q') : q = q' := by
  have hω' := fun k => (hω k).le
  have hd : (q' - q).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le h'.1 h.1)
  have h1 := (isOptimal_iff_normal ω hω' f q n h.1).mp h _ hd
  have h2 := (isOptimal_iff_normal ω hω' f q' n h'.1).mp h' _ hd
  have hu (k : ℕ) : ((q' - q) * f).coeff k =
      (residual f q).coeff k - (residual f q').coeff k := by
    simp only [residual, sub_mul, coeff_sub]
    ring
  have hs : ∑ k ∈ Finset.range (n + f.natDegree + 1),
      ω k * ‖((q' - q) * f).coeff k‖ ^ 2 = 0 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_zero]
    rw [← sub_zero (0 : ℂ)]
    nth_rw 1 [← h1]
    rw [← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul, ← mul_sub, ← map_sub, ← hu, mul_assoc, Complex.conj_mul',
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (hω' k) (sq_nonneg _))] at hs
  have hz : (q' - q) * f = 0 := by
    ext k
    by_cases hk : k < n + f.natDegree + 1
    · have := hs k (Finset.mem_range.mpr hk)
      simpa [(hω k).ne'] using this
    · rw [coeff_zero]
      apply coeff_eq_zero_of_natDegree_lt
      have := natDegree_mul_le (p := q' - q) (q := f)
      omega
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hf)).symm

end OptimalApproximantsOq6MultipleZeros
