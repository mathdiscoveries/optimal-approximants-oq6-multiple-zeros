/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Scale
import OptimalApproximantsOq6MultipleZeros.Projection
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The residual of `(1 − z)^m` as a weighted polynomial kernel

For `f = (1 − z)^(s+1)`, any positive weight and `N = n + s + 1`, the normal equations say that
the weighted residual coefficients `ω_k r_k` have vanishing `(s+1)`-st forward differences, so
by the Gregory–Newton formula they are a polynomial of degree at most `s` in `k`. Divisibility by
`(1 − z)^(s+1)` says `Σ_k r_k Q(k) = Q(0)` for every polynomial `Q` of degree at most `s`. In the
reversed, scaled coordinate `x_j = j/L` this is the moment system `A κ = v(U)`, and the signed
endpoint value is `L⁻¹ Σ_l κ_l T_l`.
-/

public section

open Polynomial
open scoped BigOperators ComplexConjugate

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-! ## The polynomial `(1 − X)^m` -/

theorem onePow_eq (m : ℕ) : onePow m = (-1) ^ m * (X + C (-1)) ^ m := by
  rw [onePow, ← mul_pow]
  congr 1
  simp only [C_neg, C_1]
  ring

theorem onePow_coeff (m i : ℕ) : (onePow m).coeff i = (-1) ^ i * (m.choose i : ℂ) := by
  rw [onePow_eq, ← C_1, ← C_neg, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt i m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    have hk : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add]
    linear_combination ((-1 : ℂ) ^ i * ((i + k).choose i : ℂ)) * hk
  · simp [Nat.choose_eq_zero_of_lt h]

theorem natDegree_onePow (m : ℕ) : (onePow m).natDegree = m := by
  rw [onePow_eq, ← C_1, ← C_neg, ← C_pow, natDegree_C_mul (by simp), natDegree_pow,
    natDegree_X_add_C, mul_one]

theorem onePow_ne_zero (m : ℕ) : onePow m ≠ 0 := by
  intro h
  have := onePow_coeff m 0
  simp [h] at this

/-! ## Divisibility as moments -/

/-- The Euler operator `θ p = X p'`, which multiplies the `k`-th coefficient by `k`. -/
noncomputable def euler (p : Poly) : Poly := X * derivative p

private theorem euler_coeff (p : Poly) (k : ℕ) : (euler p).coeff k = p.coeff k * k := by
  cases k with
  | zero => simp [euler]
  | succ k => rw [euler, coeff_X_mul, coeff_derivative]; push_cast; rfl

private theorem euler_iter_coeff (t : ℕ) (p : Poly) (k : ℕ) :
    (euler^[t] p).coeff k = p.coeff k * (k : ℂ) ^ t := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', euler_coeff, ih, pow_succ, mul_assoc]

private theorem euler_dvd {a : ℕ} {p : Poly} (h : (1 - X) ^ (a + 1) ∣ p) :
    (1 - X) ^ a ∣ euler p := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨X * (-((a : Poly) + 1) * g + (1 - X) * derivative g), ?_⟩
  simp only [euler, derivative_mul, derivative_pow, derivative_sub, derivative_one,
    derivative_X, Nat.cast_add, Nat.cast_one, C_add, C_1, map_natCast, Nat.add_sub_cancel]
  ring

private theorem euler_iter_dvd {m t : ℕ} (ht : t ≤ m) {p : Poly} (h : (1 - X) ^ m ∣ p) :
    (1 - X) ^ (m - t) ∣ euler^[t] p := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact euler_dvd (by rw [show m - t = m - (t + 1) + 1 by omega] at ih; exact ih (by omega))

private theorem euler_iter_one (t : ℕ) : euler^[t + 1] (1 : Poly) = 0 := by
  induction t with
  | zero => simp [euler]
  | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [euler]

private theorem sum_coeff_eq_eval_one (p : Poly) {N : ℕ} (hp : p.natDegree ≤ N) :
    ∑ k ∈ Finset.range (N + 1), p.coeff k = p.eval 1 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp

private theorem natDegree_euler_iter_le (t : ℕ) {p : Poly} {N : ℕ} (hp : p.natDegree ≤ N) :
    (euler^[t] p).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [euler_iter_coeff, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk), zero_mul]

/-- Power moments of a residual: `Σ_k r_k k^t = δ_(t0)` for `t < m`. -/
theorem power_moment {m : ℕ} {r : Poly} (hr : (1 - X) ^ m ∣ 1 - r) {N : ℕ}
    (hN : r.natDegree ≤ N) {t : ℕ} (ht : t < m) :
    ∑ k ∈ Finset.range (N + 1), r.coeff k * (k : ℂ) ^ t = if t = 0 then 1 else 0 := by
  have h1 : euler^[t] (1 - r) = euler^[t] 1 - euler^[t] r := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih (by omega)]
      simp [euler, mul_sub]
  have hz : (euler^[t] (1 - r)).eval 1 = 0 := by
    obtain ⟨g, hg⟩ := euler_iter_dvd ht.le hr
    rw [hg, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      zero_pow (by omega), zero_mul]
  have hs := sum_coeff_eq_eval_one _ (natDegree_euler_iter_le t hN)
  simp only [euler_iter_coeff] at hs
  rw [hs]
  rw [h1, eval_sub, sub_eq_zero] at hz
  rw [← hz]
  rcases t with _ | t
  · simp
  · rw [euler_iter_one]; simp

/-- Divisibility by `(1 − X)^m` gives `Σ_k r_k Q(k) = Q(0)` for `deg Q < m`. -/
theorem sum_coeff_mul_eval {m : ℕ} {r : Poly} (hr : (1 - X) ^ m ∣ 1 - r) {N : ℕ}
    (hN : r.natDegree ≤ N) {Q : Poly} (hQ : Q.natDegree < m) :
    ∑ k ∈ Finset.range (N + 1), r.coeff k * Q.eval (k : ℂ) = Q.eval 0 := by
  have hev (k : ℕ) : Q.eval (k : ℂ) = ∑ t ∈ Finset.range m, Q.coeff t * (k : ℂ) ^ t :=
    eval_eq_sum_range' hQ _
  simp_rw [hev, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (t : ℕ) (ht : t ∈ Finset.range m) :
      ∑ k ∈ Finset.range (N + 1), r.coeff k * (Q.coeff t * (k : ℂ) ^ t) =
        Q.coeff t * if t = 0 then 1 else 0 := by
    rw [← power_moment hr hN (Finset.mem_range.mp ht), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hterm]
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hQ
  rw [Finset.sum_eq_single 0 (fun t _ ht => by simp [ht]) (fun h => absurd
    (Finset.mem_range.mpr hm) h)]
  simp [coeff_zero_eq_eval_zero]

/-! ## Vanishing forward differences -/

private theorem fwdDiff_iter_zero_of {g : ℕ → ℂ} {n : ℕ} (hg : ∀ j ≤ n, g j = 0) {t : ℕ}
    (ht : t ≤ n) : (fwdDiff 1)^[t] g 0 = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [smul_eq_mul, mul_one, zero_add, hg i (hi'.trans ht), smul_zero]

/-- If the `m`-th forward differences of `d` vanish at `0, …, n`, then on `0, …, n + m` the
sequence `d` is `Σ_(t<m) C(k,t) Δ^t d(0)` (Gregory–Newton). -/
theorem eq_sum_choose_of_fwdDiff {d : ℕ → ℂ} {m n : ℕ}
    (hd : ∀ j ≤ n, (fwdDiff 1)^[m] d j = 0) {k : ℕ} (hk : k ≤ n + m) :
    d k = ∑ t ∈ Finset.range m, (k.choose t : ℂ) * (fwdDiff 1)^[t] d 0 := by
  have h := shift_eq_sum_fwdDiff_iter 1 d k 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  rw [h]
  have hz (t : ℕ) (ht : m ≤ t) (htk : t ≤ k) : (fwdDiff 1)^[t] d 0 = 0 := by
    rw [show t = (t - m) + m by omega, Function.iterate_add_apply]
    exact fwdDiff_iter_zero_of (n := n) (fun j hj => hd j hj) (by omega)
  have hsub1 : Finset.range (k + 1) ⊆ Finset.range (k + 1 + m) :=
    Finset.range_subset_range.mpr (by omega)
  have hsub2 : Finset.range m ⊆ Finset.range (k + 1 + m) :=
    Finset.range_subset_range.mpr (by omega)
  rw [Finset.sum_subset hsub1 (fun t ht ht' => by
      rw [Finset.mem_range, not_lt] at ht'
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]),
    ← Finset.sum_subset hsub2 (fun t ht ht' => by
      rw [Finset.mem_range, not_lt] at ht'
      rcases le_or_gt t k with htk | htk
      · rw [hz t ht' htk, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt htk, Nat.cast_zero, zero_mul])]

/-- The normal equations for `(1 − X)^m` say that `ω_k r_k` has vanishing `m`-th forward
differences at `0, …, n`. -/
theorem fwdDiff_iter_eq_zero {ω : Weight} (hω : ∀ k, 0 ≤ ω k) {m n : ℕ} {q : Poly}
    (h : IsOptimal ω (onePow m) n q) {j : ℕ} (hj : j ≤ n) :
    (fwdDiff 1)^[m] (fun k => (ω k : ℂ) * (residual (onePow m) q).coeff k) j = 0 := by
  have hrec := h.recurrence hω hj
  rw [natDegree_onePow] at hrec
  rw [fwdDiff_iter_eq_sum_shift]
  have e : ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) •
        ((ω (j + k • 1) : ℂ) * (residual (onePow m) q).coeff (j + k • 1)) =
      (-1) ^ m * ∑ i ∈ Finset.range (m + 1),
        conj ((onePow m).coeff i) * ((ω (j + i) : ℂ) * (residual (onePow m) q).coeff (j + i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [onePow_coeff, smul_eq_mul, mul_one, zsmul_eq_mul]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hk2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    simp only [Nat.add_sub_cancel_left, map_mul, map_pow, map_neg, map_one, Complex.conj_natCast,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_add]
    linear_combination (-(-1 : ℂ) ^ i * ((k + i).choose k : ℂ) * ((ω (j + k) : ℂ) *
      (residual (onePow (k + i)) q).coeff (j + k))) * hk2
  simp only [smul_eq_mul, mul_one] at e ⊢
  rw [e, hrec, mul_zero]

/-- The weighted residual coefficients of `(1 − X)^(s+1)` are a polynomial of degree at most `s`
in the index, on `0, …, n + s + 1`. -/
theorem exists_poly_kernel {ω : Weight} (hω : ∀ k, 0 ≤ ω k) {s n : ℕ} {q : Poly}
    (h : IsOptimal ω (onePow (s + 1)) n q) :
    ∃ P : Poly, P.natDegree ≤ s ∧ ∀ k ≤ n + (s + 1),
      (ω k : ℂ) * (residual (onePow (s + 1)) q).coeff k = P.eval (k : ℂ) := by
  set d : ℕ → ℂ := fun k => (ω k : ℂ) * (residual (onePow (s + 1)) q).coeff k with hd
  refine ⟨∑ t ∈ Finset.range (s + 1),
    C ((fwdDiff 1)^[t] d 0 / (t.factorial : ℂ)) * descPochhammer ℂ t, ?_, fun k hk => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  · have e := eq_sum_choose_of_fwdDiff (d := d) (m := s + 1) (n := n)
      (fun j hj => fwdDiff_iter_eq_zero hω h hj) hk
    change d k = _
    rw [e, eval_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
    push_cast
    field_simp

/-! ## The reversed, scaled kernel -/

theorem stretchedWeight_pos (α : ℝ) (k : ℕ) : 0 < stretchedWeight α k := Real.exp_pos _

theorem topRatio_mul_stretchedWeight {α : ℝ} {N j : ℕ} (hj : j ≤ N) :
    topRatio α N j * stretchedWeight α (N - j) = stretchedWeight α N := by
  rw [topRatio, stretchedWeight, stretchedWeight, ← Real.exp_add, topExponent,
    Nat.cast_sub hj]
  congr 1
  ring

/-- The kernel representation `r_(N−j) = (b_j/L) Σ_l κ_l x_j^l` with its moment system
`Σ_l M_(i+l) κ_l = U^i`, where `N = n + s + 1`. -/
theorem exists_kernel {α : ℝ} (hα : 0 < α) {s n : ℕ} {q : Poly}
    (h : IsOptimal (stretchedWeight α) (onePow (s + 1)) n q) :
    ∃ κ : Fin (s + 1) → ℂ,
      (∀ j ≤ n + (s + 1), (residual (onePow (s + 1)) q).coeff (n + (s + 1) - j) =
        ((topRatio α (n + (s + 1)) j / scaleL α (n + (s + 1)) : ℝ) : ℂ) *
          ∑ l : Fin (s + 1), κ l * ((topNode α (n + (s + 1)) j : ℝ) : ℂ) ^ (l : ℕ)) ∧
      ∀ i : Fin (s + 1), ∑ l : Fin (s + 1),
        ((topMoment α (n + (s + 1)) (i + l) : ℝ) : ℂ) * κ l =
          ((scaleU α (n + (s + 1)) : ℝ) : ℂ) ^ (i : ℕ) := by
  set N := n + (s + 1) with hN
  set r := residual (onePow (s + 1)) q with hr
  have hN1 : 1 ≤ N := by omega
  set Lr := scaleL α N with hLr
  have hLpos : 0 < Lr := scaleL_pos hα hN1
  have hLc : (Lr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hWc : ((stretchedWeight α N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (stretchedWeight_pos α N).ne'
  obtain ⟨P, hPdeg, hP⟩ := exists_poly_kernel (fun k => (stretchedWeight_pos α k).le) h
  set R : Poly := P.comp (C (N : ℂ) - C (Lr : ℂ) * X) with hR
  have hRdeg : R.natDegree < s + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_comp_le).trans ?_)
    have : (C (N : ℂ) - C (Lr : ℂ) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    calc P.natDegree * (C (N : ℂ) - C (Lr : ℂ) * X).natDegree ≤ s * 1 :=
          Nat.mul_le_mul hPdeg this
      _ = s := mul_one s
  let κ : Fin (s + 1) → ℂ := fun l => (Lr : ℂ) * ((stretchedWeight α N : ℝ) : ℂ)⁻¹ * R.coeff l
  have hnode (j : ℕ) : (Lr : ℂ) * ((topNode α N j : ℝ) : ℂ) = j := by
    rw [topNode, ← hLr]
    push_cast
    field_simp
  have hsum (x : ℂ) : ∑ l : Fin (s + 1), κ l * x ^ (l : ℕ) =
      (Lr : ℂ) * ((stretchedWeight α N : ℝ) : ℂ)⁻¹ * R.eval x := by
    let g : ℕ → ℂ := fun l => (Lr : ℂ) * ((stretchedWeight α N : ℝ) : ℂ)⁻¹ * R.coeff l * x ^ l
    have hg : ∀ l : Fin (s + 1), κ l * x ^ (l : ℕ) = g l := fun l => by simp only [κ, g]
    rw [Finset.sum_congr rfl (fun l _ => hg l), Fin.sum_univ_eq_sum_range g,
      eval_eq_sum_range' hRdeg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [g]; ring
  have hκ (j : ℕ) (hj : j ≤ N) : r.coeff (N - j) =
      ((topRatio α N j / Lr : ℝ) : ℂ) *
        ∑ l : Fin (s + 1), κ l * ((topNode α N j : ℝ) : ℂ) ^ (l : ℕ) := by
    rw [hsum, hR, eval_comp, eval_sub, eval_C, eval_mul, eval_C, eval_X, hnode,
      ← Nat.cast_sub hj, ← hP (N - j) (by omega)]
    have ht := congrArg (fun x : ℝ => (x : ℂ)) (topRatio_mul_stretchedWeight (α := α) hj)
    simp only [Complex.ofReal_mul] at ht
    have hWj : ((stretchedWeight α (N - j) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (stretchedWeight_pos α _).ne'
    push_cast
    field_simp
    linear_combination (-r.coeff (N - j)) * ht
  refine ⟨κ, hκ, fun i => ?_⟩
  have hdeg : r.natDegree ≤ N := by
    have := natDegree_residual_le (onePow (s + 1)) q n h.1
    rwa [natDegree_onePow] at this
  have hdvd : (1 - X) ^ (s + 1) ∣ 1 - r := ⟨q, by rw [hr, residual, onePow]; ring⟩
  have hlhs : ∑ l : Fin (s + 1), ((topMoment α N (i + l) : ℝ) : ℂ) * κ l =
      ∑ j ∈ Finset.range (N + 1), r.coeff (N - j) * ((topNode α N j : ℝ) : ℂ) ^ (i : ℕ) := by
    simp only [topMoment, ← hLr, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hκ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [hlhs, ← Finset.sum_range_reflect]
  have hQ : ((C ((Lr : ℂ)⁻¹) * (C (N : ℂ) - X)) ^ (i : ℕ)).natDegree < s + 1 := by
    refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) (Nat.lt_succ_of_le
      (Nat.lt_succ_iff.mp i.isLt))
    have : (C ((Lr : ℂ)⁻¹) * (C (N : ℂ) - X)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    calc (i : ℕ) * (C ((Lr : ℂ)⁻¹) * (C (N : ℂ) - X)).natDegree ≤ (i : ℕ) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = i := mul_one _
  have hm := sum_coeff_mul_eval hdvd hdeg hQ
  rw [eval_pow, eval_mul, eval_C, eval_sub, eval_C, eval_X, sub_zero] at hm
  have hU : ((scaleU α N : ℝ) : ℂ) = (Lr : ℂ)⁻¹ * N := by
    rw [scaleU_eq_div hα hN1, ← hLr]
    push_cast
    ring
  rw [hU, ← hm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show N + 1 - 1 - k = N - k by omega, show N - (N - k) = k by omega, eval_pow, eval_mul,
    eval_C, eval_sub, eval_C, eval_X, topNode, ← hLr, Nat.cast_sub hk']
  push_cast
  ring

/-- The signed endpoint value is the alternating sum of the kernel representation:
`(−1)^N r(−1) = L⁻¹ Σ_l κ_l T_l`. -/
theorem endpoint_eq {α : ℝ} {N s : ℕ} {r : Poly} (hr : r.natDegree ≤ N)
    (κ : Fin (s + 1) → ℂ)
    (h : ∀ j ≤ N, r.coeff (N - j) = ((topRatio α N j / scaleL α N : ℝ) : ℂ) *
      ∑ l : Fin (s + 1), κ l * ((topNode α N j : ℝ) : ℂ) ^ (l : ℕ)) :
    (-1 : ℂ) ^ N * r.eval (-1) =
      ((scaleL α N : ℝ) : ℂ)⁻¹ * ∑ l : Fin (s + 1), κ l * ((topAlternating α N l : ℝ) : ℂ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), ← Finset.sum_range_reflect, Finset.mul_sum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      (-1 : ℂ) ^ N * (r.coeff (N + 1 - 1 - j) * (-1) ^ (N + 1 - 1 - j)) =
        ∑ l : Fin (s + 1), ((scaleL α N : ℝ) : ℂ)⁻¹ * (κ l *
          ((-1) ^ j * ((topRatio α N j : ℂ) * (topNode α N j : ℂ) ^ (l : ℕ)))) := by
    have hj' : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hs : (-1 : ℂ) ^ N * (-1) ^ (N - j) = (-1) ^ j := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [show N + 1 - 1 - j = N - j by omega, mul_left_comm, hs, h j hj', Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [topAlternating]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end OptimalApproximantsOq6MultipleZeros.ThmBProof
