/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
public import Mathlib.Algebra.Polynomial.Roots
import OptimalApproximantsOq6MultipleZeros.Projection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Product trial polynomials and the energy bound

If `A` takes the value one at each root of `f` in turn, the product of the factors
`1 - A` over the roots is one minus an admissible residual. Under the doubling condition
coefficient bounds proportional to the reciprocal weight survive products, so the product
trial has energy of the order of the inverse of the reciprocal weight sum.
-/

@[expose] public section

open Polynomial Filter
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros.CA01Proof

/-- The partial sums of the reciprocal weight. -/
noncomputable def recip (ω : Weight) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), (ω k)⁻¹

theorem recip_mono {ω : Weight} (hω : ∀ k, 0 < ω k) : Monotone (recip ω) := by
  intro a b hab
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (by omega)) fun k _ _ => (inv_pos.mpr (hω k)).le

theorem recip_pos {ω : Weight} (hω : ∀ k, 0 < ω k) (N : ℕ) : 0 < recip ω N :=
  Finset.sum_pos (fun k _ => inv_pos.mpr (hω k)) ⟨0, by simp⟩

theorem wienerNorm_eq_range (p : Poly) (M : ℕ) (hM : p.natDegree ≤ M) :
    wienerNorm p = ∑ k ∈ Finset.range (M + 1), ‖p.coeff k‖ := by
  apply Finset.sum_subset
  · exact supp_subset_range (Nat.lt_succ_of_le hM)
  · intro k _ hk
    simp [notMem_support_iff.mp hk]

theorem wienerNorm_nonneg (p : Poly) : 0 ≤ wienerNorm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem sum_norm_coeff_le (p : Poly) (s : Finset ℕ) :
    ∑ k ∈ s, ‖p.coeff k‖ ≤ wienerNorm p := by
  classical
  have h : ∑ k ∈ s, ‖p.coeff k‖ = ∑ k ∈ s ∩ p.support, ‖p.coeff k‖ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro k hk hk'
    have : k ∉ p.support := fun h => hk' (Finset.mem_inter.mpr ⟨hk, h⟩)
    simp [notMem_support_iff.mp this]
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun _ _ _ => norm_nonneg _

theorem wienerNorm_add_le (p q : Poly) : wienerNorm (p + q) ≤ wienerNorm p + wienerNorm q := by
  calc
    _ ≤ ∑ k ∈ (p + q).support, (‖p.coeff k‖ + ‖q.coeff k‖) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [coeff_add]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_norm_coeff_le p _) (sum_norm_coeff_le q _)

theorem wienerNorm_neg (p : Poly) : wienerNorm (-p) = wienerNorm p := by
  simp [wienerNorm]

theorem wienerNorm_mul_le (p q : Poly) : wienerNorm (p * q) ≤ wienerNorm p * wienerNorm q := by
  classical
  set M := p.natDegree + q.natDegree with hM
  rw [wienerNorm_eq_range (p * q) M natDegree_mul_le, wienerNorm_eq_range p M (by omega),
    wienerNorm_eq_range q M (by omega), Finset.sum_mul_sum, ← Finset.sum_product']
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ)
      (fun k => Finset.antidiagonal k) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x hx hy => hab ?_
    rw [Finset.mem_antidiagonal] at hx hy
    omega
  calc
    _ ≤ ∑ k ∈ Finset.range (M + 1), ∑ x ∈ Finset.antidiagonal k,
        ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [coeff_mul]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun x _ => norm_mul _ _
    _ = ∑ x ∈ (Finset.range (M + 1)).biUnion (fun k => Finset.antidiagonal k),
        ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      intro x hx
      obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_antidiagonal] at hx
      rw [Finset.mem_range] at hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

/-- The two sided doubling inequalities for the reciprocal weight. -/
theorem inv_le_of_doubling {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ}
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    {j k : ℕ} (h1 : j ≤ k) (h2 : k ≤ 2 * j + 1) :
    (ω j)⁻¹ ≤ D * (ω k)⁻¹ ∧ (ω k)⁻¹ ≤ D * (ω j)⁻¹ := by
  obtain ⟨ha, hb⟩ := hD j k h1 h2
  have hj := hω j
  have hk := hω k
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hk, inv_mul_le_iff₀ hj, mul_comm]
    exact hb
  · rw [← div_eq_mul_inv, le_div_iff₀ hj, inv_mul_le_iff₀ hk, mul_comm]
    exact ha

/-- Products keep coefficient bounds proportional to the reciprocal weight. -/
theorem norm_coeff_mul_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    {p q : Poly} {P Q a b : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hP : ∀ k, ‖p.coeff k‖ ≤ P * (ω k)⁻¹) (hQ : ∀ k, ‖q.coeff k‖ ≤ Q * (ω k)⁻¹)
    (ha : wienerNorm p ≤ a) (hb : wienerNorm q ≤ b) (k : ℕ) :
    ‖(p * q).coeff k‖ ≤ D * (P * b + a * Q) * (ω k)⁻¹ := by
  have hW : 0 < (ω k)⁻¹ := inv_pos.mpr (hω k)
  have hterm (x : ℕ × ℕ) (hx : x ∈ Finset.antidiagonal k) :
      ‖p.coeff x.1 * q.coeff x.2‖ ≤
        P * D * (ω k)⁻¹ * ‖q.coeff x.2‖ + Q * D * (ω k)⁻¹ * ‖p.coeff x.1‖ := by
    rw [Finset.mem_antidiagonal] at hx
    rw [norm_mul]
    have hp := norm_nonneg (p.coeff x.1)
    have hq := norm_nonneg (q.coeff x.2)
    have h1 : 0 ≤ P * D * (ω k)⁻¹ * ‖q.coeff x.2‖ := by positivity
    have h2 : 0 ≤ Q * D * (ω k)⁻¹ * ‖p.coeff x.1‖ := by positivity
    rcases le_total x.2 x.1 with hle | hle
    · have hw := (inv_le_of_doubling hω hD (show x.1 ≤ k by omega) (by omega)).1
      have : ‖p.coeff x.1‖ ≤ P * D * (ω k)⁻¹ :=
        (hP _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hP0)
      nlinarith [mul_le_mul_of_nonneg_right this hq]
    · have hw := (inv_le_of_doubling hω hD (show x.2 ≤ k by omega) (by omega)).1
      have : ‖q.coeff x.2‖ ≤ Q * D * (ω k)⁻¹ :=
        (hQ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hQ0)
      nlinarith [mul_le_mul_of_nonneg_right this hp]
  have h1 : ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ ≤ a := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact (sum_norm_coeff_le p _).trans ha
  have h2 : ∑ x ∈ Finset.antidiagonal k, ‖q.coeff x.2‖ ≤ b := by
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact (sum_norm_coeff_le q _).trans hb
  rw [coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.antidiagonal k, (P * D * (ω k)⁻¹ * ‖q.coeff x.2‖ +
        Q * D * (ω k)⁻¹ * ‖p.coeff x.1‖) := norm_sum_le_of_le _ hterm
    _ = P * D * (ω k)⁻¹ * ∑ x ∈ Finset.antidiagonal k, ‖q.coeff x.2‖ +
        Q * D * (ω k)⁻¹ * ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ P * D * (ω k)⁻¹ * b + Q * D * (ω k)⁻¹ * a := by gcongr
    _ = _ := by ring

/-- The product trial over a multiset of roots, with a constant that depends only on the
number of roots and the doubling constant. -/
theorem exists_trial {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Multiset ℂ) (A : ℂ → Poly) (M : ℕ) (η : ℝ), s.card = m → 0 ≤ η →
      (∀ z ∈ s, (A z).eval z = 1 ∧ (A z).natDegree ≤ M ∧ wienerNorm (A z) ≤ 1 ∧
        ∀ k, ‖(A z).coeff k‖ ≤ η * (ω k)⁻¹) →
      ∃ P : Poly, (s.map fun z => X - Polynomial.C z).prod ∣ 1 - P ∧ P.natDegree ≤ m * M ∧
        wienerNorm P ≤ 3 ^ m ∧ ∀ k, ‖P.coeff k‖ ≤ C * η * (ω k)⁻¹ := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun s A M η hs _ _ => ⟨0, ?_, by simp, by simp [wienerNorm], by simp⟩⟩
    rw [Multiset.card_eq_zero.mp hs]
    simp
  | succ m ih =>
    obtain ⟨C, hC0, ih⟩ := ih
    refine ⟨C + 1 + D * (C + 3 ^ m), by positivity, fun s A M η hs hη hA => ?_⟩
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.card_cons, Nat.succ_inj] at hs
    obtain ⟨P, hdvd, hdeg, hwP, hcP⟩ := ih t A M η hs hη
      fun y hy => hA y (Multiset.mem_cons_of_mem hy)
    obtain ⟨h1, hdegA, hwA, hcA⟩ := hA z (Multiset.mem_cons_self z t)
    have hpw : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    refine ⟨P + A z - P * A z, ?_, ?_, ?_, fun k => ?_⟩
    · have he : 1 - (P + A z - P * A z) = (1 - A z) * (1 - P) := by ring
      rw [he, Multiset.map_cons, Multiset.prod_cons]
      refine mul_dvd_mul ?_ hdvd
      rw [dvd_iff_isRoot, IsRoot, eval_sub, h1]
      simp
    · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
      · exact max_le (hdeg.trans (Nat.mul_le_mul_right M (Nat.le_succ m)))
          (hdegA.trans (Nat.le_mul_of_pos_left M (Nat.succ_pos m)))
      · refine natDegree_mul_le.trans ?_
        rw [Nat.succ_mul]
        exact add_le_add hdeg hdegA
    · rw [sub_eq_add_neg]
      refine (wienerNorm_add_le _ _).trans ?_
      rw [wienerNorm_neg]
      have h2 := wienerNorm_add_le P (A z)
      have h3 := wienerNorm_mul_le P (A z)
      have h4 : wienerNorm P * wienerNorm (A z) ≤ 3 ^ m * 1 :=
        mul_le_mul hwP hwA (wienerNorm_nonneg _) (by positivity)
      rw [pow_succ]
      linarith
    · have hmul := norm_coeff_mul_le hω hD1 hD (by positivity : 0 ≤ C * η) hη hcP hcA hwP hwA k
      rw [coeff_sub, coeff_add]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      calc
        _ ≤ C * η * (ω k)⁻¹ + η * (ω k)⁻¹ + D * (C * η * 1 + 3 ^ m * η) * (ω k)⁻¹ :=
          add_le_add (add_le_add (hcP k) (hcA k)) hmul
        _ = _ := by ring

/-- The optimal energy is bounded by the trial energy. -/
theorem exists_energy_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    {f : Poly} (hf : f ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℂ → Poly) (M n : ℕ) (η : ℝ) (q : Poly), 0 ≤ η →
      f.natDegree * M ≤ n + f.natDegree → IsOptimal ω f n q →
      (∀ z ∈ f.roots, (A z).eval z = 1 ∧ (A z).natDegree ≤ M ∧ wienerNorm (A z) ≤ 1 ∧
        ∀ k, ‖(A z).coeff k‖ ≤ η * (ω k)⁻¹) →
      energy ω (residual f q) ≤ C * η ^ 2 * recip ω (n + f.natDegree) := by
  have hcard : f.roots.card = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  obtain ⟨C, hC0, hC⟩ := exists_trial hω hD1 hD f.natDegree
  refine ⟨C ^ 2, sq_nonneg C, fun A M n η q hη hM hq hA => ?_⟩
  obtain ⟨P, hdvd, hdeg, _, hcoeff⟩ := hC f.roots A M η hcard hη hA
  have hfdvd : f ∣ 1 - P := by
    have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← hprod]
    have hunit : IsUnit (Polynomial.C f.leadingCoeff) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
    exact (hunit.mul_left_dvd).mpr hdvd
  obtain ⟨u, hu⟩ := hfdvd
  have hres : residual f u = P := by
    rw [residual, mul_comm, ← hu, sub_sub_cancel]
  have hPdeg : P.natDegree ≤ n + f.natDegree := hdeg.trans hM
  have hudeg : u.natDegree ≤ n := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have h1 : (f * u).natDegree = f.natDegree + u.natDegree := natDegree_mul hf hu0
      have h2 : (1 - P).natDegree ≤ n + f.natDegree :=
        (natDegree_sub_le _ _).trans (max_le (by simp) hPdeg)
      rw [hu, h1] at h2
      omega
  refine (hq.2 u hudeg).trans ?_
  rw [hres, energy_eq_range ω P _ hPdeg, recip, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hω k
  calc
    ω k * ‖P.coeff k‖ ^ 2 ≤ ω k * (C * η * (ω k)⁻¹) ^ 2 := by
      gcongr
      exact hcoeff k
    _ = _ := by field_simp

/-- Doubling of the reciprocal weight sums. -/
theorem recip_double_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ}
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j) (j : ℕ) :
    recip ω (2 * j + 1) ≤ 2 * D * recip ω j := by
  have hpair (g : ℕ → ℝ) (m : ℕ) : ∑ i ∈ Finset.range (2 * m), g i =
      ∑ i ∈ Finset.range m, (g (2 * i) + g (2 * i + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  unfold recip
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, hpair, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (inv_le_of_doubling hω hD (show i ≤ 2 * i by omega) (by omega)).2
  have h2 := (inv_le_of_doubling hω hD (show i ≤ 2 * i + 1 by omega) le_rfl).2
  linarith

theorem recip_pow_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j) (m j : ℕ) :
    recip ω (2 ^ m * (j + 1) - 1) ≤ (2 * D) ^ m * recip ω j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < 2 ^ m * (j + 1) := by positivity
    have he : 2 ^ (m + 1) * (j + 1) - 1 = 2 * (2 ^ m * (j + 1) - 1) + 1 := by
      rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]
      omega
    rw [he]
    refine (recip_double_le hω hD _).trans ?_
    rw [pow_succ, mul_comm ((2 * D) ^ m) (2 * D), mul_assoc (2 * D)]
    exact mul_le_mul_of_nonneg_left ih (by linarith)

/-- A single reciprocal weight is a small part of the partial sum. -/
theorem index_mul_inv_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j) (j : ℕ) :
    (j : ℝ) * (ω j)⁻¹ ≤ 2 * D * recip ω j := by
  have hW : 0 < (ω j)⁻¹ := inv_pos.mpr (hω j)
  have hsub : Finset.Ico (j / 2) (j + 1) ⊆ Finset.range (j + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have h1 : ∑ k ∈ Finset.Ico (j / 2) (j + 1), (ω j)⁻¹ ≤
      ∑ k ∈ Finset.Ico (j / 2) (j + 1), D * (ω k)⁻¹ := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    exact (inv_le_of_doubling hω hD (show k ≤ j by omega) (by omega)).2
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum] at h1
  have h2 : ∑ k ∈ Finset.Ico (j / 2) (j + 1), (ω k)⁻¹ ≤ recip ω j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (inv_pos.mpr (hω k)).le
  have h3 : (j : ℝ) ≤ 2 * ((j + 1 - j / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j ≤ 2 * (j + 1 - j / 2))
  nlinarith

/-- The optimal energy is at most a constant over the reciprocal weight sum, whenever no
root lies in the open disk. -/
theorem exists_energy_mul_recip_le {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (q : Poly), IsOptimal ω f n q →
      energy ω (residual f q) * recip ω (n + f.natDegree) ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_energy_le hω hD1 hD hf
  set d := f.natDegree with hd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (d + 1) ≤ 2 ^ m := ⟨2 * (d + 1), Nat.lt_two_pow_self.le⟩
  refine ⟨C * ((2 * D) ^ m) ^ 2, by positivity, fun n q hq => ?_⟩
  set M := n / (d + 1) with hM
  have hn : n < (d + 1) * (M + 1) := by
    have := Nat.lt_mul_div_succ n (Nat.succ_pos d)
    exact this
  have hMn : (d + 1) * M ≤ n := Nat.mul_div_le n (d + 1)
  set S := recip ω M with hS
  have hS0 : 0 < S := recip_pos hω M
  let A (z : ℂ) : Poly := ∑ k ∈ Finset.range (M + 1),
    monomial k ((((ω k)⁻¹ * S⁻¹ : ℝ) : ℂ) * (z⁻¹) ^ k)
  have hcoeff (z : ℂ) (k : ℕ) : (A z).coeff k =
      if k ∈ Finset.range (M + 1) then (((ω k)⁻¹ * S⁻¹ : ℝ) : ℂ) * (z⁻¹) ^ k else 0 := by
    simp only [A, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hdegA (z : ℂ) : (A z).natDegree ≤ M := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, ite_eq_right]
    rw [Finset.mem_range]
    omega
  have hnorm (z : ℂ) (hz : 1 ≤ ‖z‖) (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      ‖(A z).coeff k‖ ≤ (ω k)⁻¹ * S⁻¹ := by
    have hW := hω k
    rw [hcoeff, ite_eq_left hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (ω k)⁻¹ * S⁻¹), norm_pow, norm_inv]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz))
  have hA (z : ℂ) (hz : z ∈ f.roots) : (A z).eval z = 1 ∧ (A z).natDegree ≤ M ∧
      wienerNorm (A z) ≤ 1 ∧ ∀ k, ‖(A z).coeff k‖ ≤ S⁻¹ * (ω k)⁻¹ := by
    have hroot : f.eval z = 0 := (mem_roots'.mp hz).2
    have hz1 : 1 ≤ ‖z‖ := by
      by_contra! hlt
      exact hi z hlt hroot
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz1
      linarith
    refine ⟨?_, hdegA z, ?_, fun k => ?_⟩
    · simp only [A, eval_finsetSum, eval_monomial]
      have he (k : ℕ) (_ : k ∈ Finset.range (M + 1)) :
          (((ω k)⁻¹ * S⁻¹ : ℝ) : ℂ) * (z⁻¹) ^ k * z ^ k = (((ω k)⁻¹ * S⁻¹ : ℝ) : ℂ) := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
      rw [Finset.sum_congr rfl he, ← Complex.ofReal_sum, ← Finset.sum_mul]
      change ((S * S⁻¹ : ℝ) : ℂ) = 1
      rw [mul_inv_cancel₀ hS0.ne', Complex.ofReal_one]
    · rw [wienerNorm_eq_range _ M (hdegA z)]
      refine (Finset.sum_le_sum (hnorm z hz1)).trans (le_of_eq ?_)
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ hS0.ne'
    · by_cases hk : k ∈ Finset.range (M + 1)
      · rw [mul_comm]
        exact hnorm z hz1 k hk
      · have hW := hω k
        rw [hcoeff, ite_eq_right hk, norm_zero]
        positivity
  have hMd : d * M ≤ n + d := by nlinarith
  have hE := hC A M n S⁻¹ q (inv_pos.mpr hS0).le hMd hq hA
  have hSN : recip ω (n + d) ≤ (2 * D) ^ m * S := by
    refine (recip_mono hω ?_).trans (recip_pow_le hω hD1 hD m M)
    have : 2 * (d + 1) * (M + 1) ≤ 2 ^ m * (M + 1) := Nat.mul_le_mul_right _ hm
    have h2 : n + d + 1 ≤ 2 * (d + 1) * (M + 1) := by nlinarith
    omega
  have hSN0 := recip_pos hω (n + d)
  calc
    _ ≤ C * S⁻¹ ^ 2 * recip ω (n + d) * recip ω (n + d) :=
      mul_le_mul_of_nonneg_right hE hSN0.le
    _ = C * S⁻¹ ^ 2 * recip ω (n + d) ^ 2 := by ring
    _ ≤ C * S⁻¹ ^ 2 * ((2 * D) ^ m * S) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- Without roots in the closed disk and with bounded reciprocal sums the optimal energies
tend to zero. -/
theorem tendsto_energy_of_exterior {ω : Weight} (hω : ∀ k, 0 < ω k) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ D * ω k ∧ ω k ≤ D * ω j)
    (hr : AdjacentRatio ω) {f : Poly} (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hb : NoBoundaryZero f) {B : ℝ} (hB : ∀ N, recip ω N ≤ B) {q : ℕ → Poly}
    (hq : OptimalSequence ω f q) :
    Tendsto (fun n => energy ω (residual f (q n))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_energy_le hω hD1 hD hf
  have hroots : ∀ z ∈ f.roots, 1 < ‖z‖ := by
    intro z hz
    have hroot : f.eval z = 0 := (mem_roots'.mp hz).2
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exact absurd hroot (hi z h)
    · exact absurd hroot (hb z h)
    · exact h
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ f.roots, ‖z‖⁻¹ ≤ ρ := by
    have key (s : Multiset ℂ) (hs : ∀ z ∈ s, 1 < ‖z‖) :
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ s, ‖z‖⁻¹ ≤ ρ := by
      induction s using Multiset.induction with
      | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
      | cons y t ih =>
        obtain ⟨ρ, h0, h1, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
        refine ⟨max ρ ‖y‖⁻¹, lt_max_of_lt_left h0,
          max_lt h1 (inv_lt_one_of_one_lt₀ (hs y (Multiset.mem_cons_self y t))), ?_⟩
        intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact le_max_right _ _
        · exact (h z hz).trans (le_max_left _ _)
    exact key _ hroots
  -- the geometric weight
  have hgeom : Tendsto (fun k => ρ ^ k * ω k) atTop (𝓝 0) := by
    have hsum : Summable fun k => ρ ^ k * ω k := by
      refine summable_of_ratio_test_tendsto_lt_one hρ1
        (Eventually.of_forall fun k => (mul_pos (pow_pos hρ0 k) (hω k)).ne') ?_
      have h1 := (hr.inv₀ one_ne_zero).const_mul ρ
      rw [inv_one, mul_one] at h1
      refine h1.congr fun k => ?_
      have hk := hω k
      have hk1 := hω (k + 1)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
      field_simp
    exact hsum.tendsto_atTop_zero
  let M (n : ℕ) : ℕ := n / (f.natDegree + 1)
  have hMtop : Tendsto M atTop atTop := Nat.tendsto_div_const_atTop (Nat.succ_ne_zero _)
  have hη := hgeom.comp hMtop
  have hbound : Tendsto (fun n => C * (ρ ^ M n * ω (M n)) ^ 2 * B) atTop (𝓝 0) := by
    have := ((hη.pow 2).const_mul C).mul_const B
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun n => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hω k).le (sq_nonneg _)) (fun n => ?_) hbound
  have hη0 : 0 ≤ ρ ^ M n * ω (M n) := (mul_pos (pow_pos hρ0 _) (hω _)).le
  let A (z : ℂ) : Poly := monomial (M n) ((z⁻¹) ^ M n)
  have hA (z : ℂ) (hz : z ∈ f.roots) : (A z).eval z = 1 ∧ (A z).natDegree ≤ M n ∧
      wienerNorm (A z) ≤ 1 ∧ ∀ k, ‖(A z).coeff k‖ ≤ ρ ^ M n * ω (M n) * (ω k)⁻¹ := by
    have hz1 := hroots z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz1
      linarith
    have hpow : ‖(z⁻¹) ^ M n‖ ≤ ρ ^ M n := by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) (hρ z hz) _
    refine ⟨?_, natDegree_monomial_le _, ?_, fun k => ?_⟩
    · simp only [A, eval_monomial]
      rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
    · rw [wienerNorm_eq_range _ (M n) (natDegree_monomial_le _)]
      simp only [coeff_monomial]
      rw [Finset.sum_eq_single (M n)]
      · rw [ite_eq_left rfl]
        exact hpow.trans (pow_le_one₀ hρ0.le hρ1.le)
      · intro k _ hk
        rw [ite_eq_right (Ne.symm hk), norm_zero]
      · simp
    · rw [coeff_monomial]
      split_ifs with hk
      · subst hk
        have := hω (M n)
        rw [mul_assoc, mul_inv_cancel₀ this.ne', mul_one]
        exact hpow
      · rw [norm_zero]
        exact mul_nonneg hη0 (inv_pos.mpr (hω k)).le
  have hMd : f.natDegree * M n ≤ n + f.natDegree := by
    have : (f.natDegree + 1) * M n ≤ n := Nat.mul_div_le n _
    nlinarith
  refine (hC A (M n) n _ (q n) hη0 hMd (hq n) hA).trans ?_
  exact mul_le_mul_of_nonneg_left (hB _) (mul_nonneg hC0 (sq_nonneg _))

end OptimalApproximantsOq6MultipleZeros.CA01Proof
