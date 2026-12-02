/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Scale
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The alternating sum `T_l = Σ_(j=0)^N (−1)^j b_j x_j^l`

With `U = α N^α`, `L = N^(1−α)/α`, `x_j = j/L`, `ψ(t) = N^α − (N − t)^α`, `b_j = e^(−ψ(j))` and
`g_j = b_j x_j^l = G(j)` for `G(t) = e^(−ψ(t)) (t/L)^l`, summing by parts twice gives
`4T = 2g₀ + 2(−1)^N g_N + Δ₀ + (−1)^(N−1) Δ_(N−1) + Σ_(j ≤ N−2) (−1)^j Δ²g_j`.

* `|Δ₀| ≤ 2/L` (concavity of `t ↦ t^α` for `l = 0`, `L ≥ 1` otherwise).
* For `j ≤ ⌊N/2⌋` (so `j + 2 ≤ 3N/5` when `N ≥ 20`), `|Δ²g_j| ≤ m(j+2) − m(j)`, where
  `m(t) = a(t/L)/L` and `a` is the explicit antiderivative of
  `(l(l−1)u^(l−2) + 5l u^(l−1) + 12.5 u^l) e^(−u)` with `0 ≤ a ≤ 18.5 l!`. This follows from
  `|G''(t)| ≤ m'(t)` on `[0, 3N/5]`: `m ± G'` are monotone there, and the mean value theorem
  applied to `s ↦ G(s+1) − G(s)`. The increments telescope to at most `37 l!/L`.
* Every other term involves only indices `j ≥ N/2`, where `x_j ≥ U/2` and `0 ≤ g_j ≤ B`.

The second clause bounds `(N + 2) x^l e^(−x) ≤ C e^(−U/3)` eventually, since
`N = (U/α)^(1/α)` and `x^l e^(−x) ≤ 6^l l! e^(−5x/6)`.
-/

public section

open Filter Asymptotics Set
open scoped Topology

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-- `A_k(u) = ∫_0^u v^k e^(−v) dv`, written in closed form by recursion. -/
private noncomputable def expAnti : ℕ → ℝ → ℝ
  | 0, u => 1 - Real.exp (-u)
  | k + 1, u => (k + 1) * expAnti k u - u ^ (k + 1) * Real.exp (-u)

private theorem hasDerivAt_expAnti (k : ℕ) (u : ℝ) :
    HasDerivAt (expAnti k) (u ^ k * Real.exp (-u)) u := by
  induction k with
  | zero =>
    have h := ((hasDerivAt_neg' u).exp).const_sub 1
    have hf : expAnti 0 = fun x => 1 - Real.exp (-x) := by funext x; rfl
    rw [hf]
    exact h.congr_deriv (by ring)
  | succ k ih =>
    have h := (ih.const_mul ((k : ℝ) + 1)).fun_sub
      ((hasDerivAt_pow (k + 1) u).fun_mul ((hasDerivAt_neg' u).exp))
    have hf : expAnti (k + 1) =
        fun x => ((k : ℝ) + 1) * expAnti k x - x ^ (k + 1) * Real.exp (-x) := by funext x; rfl
    rw [hf]
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

private theorem expAnti_zero (k : ℕ) : expAnti k 0 = 0 := by
  induction k with
  | zero => simp [expAnti]
  | succ k ih => simp [expAnti, ih]

private theorem expAnti_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : expAnti k u ≤ k.factorial := by
  induction k with
  | zero =>
    simp only [expAnti, Nat.factorial_zero, Nat.cast_one]
    linarith [Real.exp_pos (-u)]
  | succ k ih =>
    simp only [expAnti, Nat.factorial_succ, Nat.cast_mul]
    have h1 : 0 ≤ u ^ (k + 1) * Real.exp (-u) := by positivity
    push_cast
    nlinarith

/-- The comparison antiderivative `a(u)`, with
`a' = (l(l−1)u^(l−2) + 5l u^(l−1) + 12.5u^l) e^(−u)`. -/
private noncomputable def cmpAnti (l : ℕ) (u : ℝ) : ℝ :=
  (l : ℝ) * ((l - 1 : ℕ) : ℝ) * expAnti (l - 2) u + 5 * (l : ℝ) * expAnti (l - 1) u +
    25 / 2 * expAnti l u

/-- The comparison density `P(u) e^(−u)`. -/
private noncomputable def cmpDens (l : ℕ) (u : ℝ) : ℝ :=
  ((l : ℝ) * ((l - 1 : ℕ) : ℝ) * u ^ (l - 2) + 5 * (l : ℝ) * u ^ (l - 1) + 25 / 2 * u ^ l) *
    Real.exp (-u)

private theorem hasDerivAt_cmpAnti (l : ℕ) (u : ℝ) :
    HasDerivAt (cmpAnti l) (cmpDens l u) u := by
  have h := (((hasDerivAt_expAnti (l - 2) u).const_mul ((l : ℝ) * ((l - 1 : ℕ) : ℝ))).fun_add
    ((hasDerivAt_expAnti (l - 1) u).const_mul (5 * (l : ℝ)))).fun_add
    ((hasDerivAt_expAnti l u).const_mul (25 / 2 : ℝ))
  refine h.congr_deriv ?_
  simp only [cmpDens]
  ring

private theorem cmpDens_nonneg (l : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cmpDens l u := by
  unfold cmpDens
  positivity

private theorem cmpAnti_zero (l : ℕ) : cmpAnti l 0 = 0 := by
  simp [cmpAnti, expAnti_zero]

private theorem monotoneOn_cmpAnti (l : ℕ) : MonotoneOn (cmpAnti l) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u _ => (hasDerivAt_cmpAnti l u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_cmpAnti l u).hasDerivWithinAt) (fun u hu => ?_)
  rw [interior_Ici] at hu
  exact cmpDens_nonneg l (le_of_lt hu)

private theorem factorial_bounds (l : ℕ) :
    (l : ℝ) * ((l - 1 : ℕ) : ℝ) * ((l - 2).factorial : ℝ) ≤ l.factorial ∧
      (l : ℝ) * ((l - 1).factorial : ℝ) ≤ l.factorial := by
  rcases l with _ | _ | l
  · simp
  · simp
  · simp only [show l + 1 + 1 - 1 = l + 1 by omega, Nat.factorial_succ]
    push_cast
    constructor <;> nlinarith [(Nat.cast_nonneg (l.factorial) : (0 : ℝ) ≤ _)]

private theorem cmpAnti_le (l : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    cmpAnti l u ≤ 37 / 2 * (l.factorial : ℝ) := by
  obtain ⟨h1, h2⟩ := factorial_bounds l
  have e2 := expAnti_le (l - 2) hu
  have e1 := expAnti_le (l - 1) hu
  have e0 := expAnti_le l hu
  have c1 : (0 : ℝ) ≤ (l : ℝ) * ((l - 1 : ℕ) : ℝ) := by positivity
  have c2 : (0 : ℝ) ≤ 5 * (l : ℝ) := by positivity
  unfold cmpAnti
  nlinarith [mul_le_mul_of_nonneg_left e2 c1, mul_le_mul_of_nonneg_left e1 c2]

/-! ## The interpolating function and its first two derivatives -/

/-- `G(t) = e^(−ψ(t)) (t/L)^l` with `ψ(t) = c^α − (c − t)^α`. -/
private noncomputable def gFun (α c L : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(c ^ α - (c - t) ^ α)) * (t / L) ^ l

private noncomputable def gD1 (α c L : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(c ^ α - (c - t) ^ α)) *
    ((l : ℝ) * (t / L) ^ (l - 1) / L - α * (c - t) ^ (α - 1) * (t / L) ^ l)

private noncomputable def gD2 (α c L : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(c ^ α - (c - t) ^ α)) *
    ((l : ℝ) * ((l - 1 : ℕ) : ℝ) * (t / L) ^ (l - 2) / L ^ 2 -
      2 * (α * (c - t) ^ (α - 1)) * ((l : ℝ) * (t / L) ^ (l - 1) / L) +
      ((α * (c - t) ^ (α - 1)) ^ 2 - α * (1 - α) * (c - t) ^ (α - 1 - 1)) * (t / L) ^ l)

private theorem hasDerivAt_expPsi (α c : ℝ) {t : ℝ} (ht : t < c) :
    HasDerivAt (fun x => Real.exp (-(c ^ α - (c - x) ^ α)))
      (Real.exp (-(c ^ α - (c - t) ^ α)) * -(α * (c - t) ^ (α - 1))) t := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have h := (((hid.const_sub c).rpow_const (p := α) (Or.inl (by linarith))).const_sub
    (c ^ α)).fun_neg.exp
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_gFun (α c L : ℝ) (l : ℕ) {t : ℝ} (ht : t < c) :
    HasDerivAt (gFun α c L l) (gD1 α c L l t) t := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have h := (hasDerivAt_expPsi α c ht).fun_mul ((hid.div_const L).fun_pow l)
  refine h.congr_deriv ?_
  simp only [gD1]
  ring

private theorem hasDerivAt_gD1 (α c L : ℝ) (l : ℕ) {t : ℝ} (ht : t < c) :
    HasDerivAt (gD1 α c L l) (gD2 α c L l t) t := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hq := hid.div_const L
  have hr := ((hid.const_sub c).rpow_const (p := α - 1) (Or.inl (by linarith))).const_mul α
  have h1 := ((hq.fun_pow (l - 1)).const_mul (l : ℝ)).div_const L
  have h2 := hr.fun_mul (hq.fun_pow l)
  have h := (hasDerivAt_expPsi α c ht).fun_mul (h1.fun_sub h2)
  refine h.congr_deriv ?_
  simp only [gD2, show l - 1 - 1 = l - 2 by omega]
  ring

/-! ## Bounds on `[0, 3c/5]` -/

section Bounds

variable {α : ℝ}

/-- Concavity (Bernoulli): `α c^(α−1) t ≤ c^α − (c − t)^α` for `t ≤ c`. -/
private theorem psi_ge (hα : 0 < α) (hα' : α < 1) {c t : ℝ} (hc : 0 < c) (htc : t ≤ c) :
    α * c ^ (α - 1) * t ≤ c ^ α - (c - t) ^ α := by
  have hs : -1 ≤ -(t / c) := by
    rw [neg_le_neg_iff, div_le_one hc]
    exact htc
  have hb := rpow_one_add_le_one_add_mul_self hs hα.le hα'.le
  have he : c - t = c * (1 + -(t / c)) := by field_simp; ring
  have h1 : 0 ≤ 1 + -(t / c) := by linarith
  rw [he, Real.mul_rpow hc.le h1, Real.rpow_sub_one hc.ne']
  have hP : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  have h2 := mul_le_mul_of_nonneg_left hb hP.le
  have h3 : c ^ α * (1 + α * -(t / c)) = c ^ α - α * (c ^ α / c) * t := by ring
  linarith

/-- `α (c − t)^(α−1) ≤ (5/2) α c^(α−1)` for `0 ≤ t ≤ 3c/5`. -/
private theorem rpow_sub_one_le (hα : 0 < α) {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (ht : 5 * t ≤ 3 * c) : (c - t) ^ (α - 1) ≤ 5 / 2 * c ^ (α - 1) := by
  have hct : 0 < c - t := by linarith
  have h1 : (c - t) ^ α ≤ c ^ α := Real.rpow_le_rpow hct.le (by linarith) hα.le
  have hP : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  rw [Real.rpow_sub_one hct.ne', Real.rpow_sub_one hc.ne', div_le_iff₀ hct]
  calc (c - t) ^ α ≤ c ^ α := h1
    _ = 5 / 2 * (c ^ α / c) * (2 / 5 * c) := by field_simp
    _ ≤ 5 / 2 * (c ^ α / c) * (c - t) := by gcongr; linarith

private theorem rpow_sub_two_le (hα : 0 < α) {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (ht : 5 * t ≤ 3 * c) : (c - t) ^ (α - 1 - 1) ≤ 25 / 4 * c ^ (α - 1) / c := by
  have hct : 0 < c - t := by linarith
  have h1 := rpow_sub_one_le hα hc ht0 ht
  have hP : 0 < c ^ (α - 1) := Real.rpow_pos_of_pos hc _
  rw [Real.rpow_sub_one hct.ne', div_le_iff₀ hct]
  calc (c - t) ^ (α - 1) ≤ 5 / 2 * c ^ (α - 1) := h1
    _ = 25 / 4 * c ^ (α - 1) / c * (2 / 5 * c) := by field_simp; ring
    _ ≤ 25 / 4 * c ^ (α - 1) / c * (c - t) := by gcongr; linarith

/-- The pointwise bound `|G''(t)| ≤ L⁻² P(t/L) e^(−t/L)` on `[0, 3c/5]`. -/
private theorem abs_gD2_le (hα : 0 < α) (hα' : α < 1) {c L : ℝ} (l : ℕ) (hc : 0 < c)
    (hL : 0 < L) (hLc : L ≤ c) (hK : α * c ^ (α - 1) = L⁻¹) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 5 * t ≤ 3 * c) : |gD2 α c L l t| ≤ cmpDens l (t / L) / L ^ 2 := by
  have hct : 0 < c - t := by linarith
  set u := t / L with hu
  have hu0 : 0 ≤ u := div_nonneg ht0 hL.le
  set p := α * (c - t) ^ (α - 1) with hp_def
  set q := α * (1 - α) * (c - t) ^ (α - 1 - 1) with hq_def
  have hp0 : 0 ≤ p := mul_nonneg hα.le (Real.rpow_nonneg hct.le _)
  have hp : p ≤ 5 / 2 * L⁻¹ := by
    rw [← hK, hp_def]
    have := mul_le_mul_of_nonneg_left (rpow_sub_one_le hα hc ht0 ht) hα.le
    linarith
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hα.le (by linarith)) (Real.rpow_nonneg hct.le _)
  have hq : q ≤ 25 / 4 * L⁻¹ ^ 2 := by
    have h1 := rpow_sub_two_le hα hc ht0 ht
    have h2 : q ≤ α * (c - t) ^ (α - 1 - 1) := by
      rw [hq_def]
      have := Real.rpow_nonneg hct.le (α - 1 - 1)
      nlinarith
    have h3 : α * (c - t) ^ (α - 1 - 1) ≤ 25 / 4 * L⁻¹ / c := by
      rw [← hK]
      have := mul_le_mul_of_nonneg_left h1 hα.le
      calc α * (c - t) ^ (α - 1 - 1) ≤ α * (25 / 4 * c ^ (α - 1) / c) := this
        _ = 25 / 4 * (α * c ^ (α - 1)) / c := by ring
    have h4 : 25 / 4 * L⁻¹ / c ≤ 25 / 4 * L⁻¹ ^ 2 := by
      rw [sq, div_eq_mul_inv, mul_assoc]
      gcongr
    linarith
  have hE : Real.exp (-(c ^ α - (c - t) ^ α)) ≤ Real.exp (-u) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, hu, div_eq_mul_inv, mul_comm, ← hK]
    exact psi_ge hα hα' hc (by linarith)
  set A := (l : ℝ) * ((l - 1 : ℕ) : ℝ) * u ^ (l - 2) / L ^ 2 with hA
  set B := (l : ℝ) * u ^ (l - 1) / L with hB
  set C := u ^ l with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hX : |A - 2 * p * B + (p ^ 2 - q) * C| ≤ A + 5 * L⁻¹ * B + 25 / 2 * L⁻¹ ^ 2 * C := by
    have hpB := mul_le_mul_of_nonneg_right hp hB0
    have hp2 : p ^ 2 ≤ (5 / 2 * L⁻¹) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    have hp2C := mul_le_mul_of_nonneg_right hp2 hC0
    have hqC := mul_le_mul_of_nonneg_right hq hC0
    have n1 : 0 ≤ p * B := mul_nonneg hp0 hB0
    have n2 : 0 ≤ q * C := mul_nonneg hq0 hC0
    have n3 : 0 ≤ p ^ 2 * C := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hY0 : 0 ≤ A + 5 * L⁻¹ * B + 25 / 2 * L⁻¹ ^ 2 * C := by positivity
  have hD2 : gD2 α c L l t =
      Real.exp (-(c ^ α - (c - t) ^ α)) * (A - 2 * p * B + (p ^ 2 - q) * C) := by
    simp only [gD2, hA, hB, hC, hu, hp_def, hq_def]
  rw [hD2, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(c ^ α - (c - t) ^ α)) * |A - 2 * p * B + (p ^ 2 - q) * C|
      ≤ Real.exp (-(c ^ α - (c - t) ^ α)) * (A + 5 * L⁻¹ * B + 25 / 2 * L⁻¹ ^ 2 * C) :=
        mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
    _ ≤ Real.exp (-u) * (A + 5 * L⁻¹ * B + 25 / 2 * L⁻¹ ^ 2 * C) :=
        mul_le_mul_of_nonneg_right hE hY0
    _ = cmpDens l u / L ^ 2 := by
        simp only [cmpDens, hA, hB, hC]
        field_simp

/-! ## Comparison: second differences are bounded by increments of `m(t) = a(t/L)/L` -/

/-- The comparison function `m(t) = a(t/L)/L`, with `m' = L⁻² P(t/L) e^(−t/L)`. -/
private noncomputable def cmpFun (L : ℝ) (l : ℕ) (t : ℝ) : ℝ := cmpAnti l (t / L) / L

private theorem hasDerivAt_cmpFun (L : ℝ) (l : ℕ) (t : ℝ) :
    HasDerivAt (cmpFun L l) (cmpDens l (t / L) / L ^ 2) t := by
  have h := ((hasDerivAt_cmpAnti l (t / L)).comp t ((hasDerivAt_id' t).div_const L)).div_const L
  exact h.congr_deriv (by ring)

private theorem cmpFun_mono {L : ℝ} (hL : 0 < L) (l : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cmpFun L l x ≤ cmpFun L l y := by
  unfold cmpFun
  have := monotoneOn_cmpAnti l (mem_Ici.mpr (div_nonneg hx hL.le))
    (mem_Ici.mpr (div_nonneg (hx.trans hxy) hL.le)) (div_le_div_of_nonneg_right hxy hL.le)
  exact div_le_div_of_nonneg_right this hL.le

private theorem cmpFun_zero (L : ℝ) (l : ℕ) : cmpFun L l 0 = 0 := by
  simp [cmpFun, cmpAnti_zero]

private theorem cmpFun_le {L : ℝ} (hL : 0 < L) (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cmpFun L l t ≤ 37 / 2 * (l.factorial : ℝ) / L := by
  unfold cmpFun
  exact div_le_div_of_nonneg_right (cmpAnti_le l (div_nonneg ht hL.le)) hL.le

private theorem gD1_sub_le (hα : 0 < α) (hα' : α < 1) {c L : ℝ} (l : ℕ) (hc : 0 < c)
    (hL : 0 < L) (hLc : L ≤ c) (hK : α * c ^ (α - 1) = L⁻¹) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 5 * y ≤ 3 * c) :
    |gD1 α c L l y - gD1 α c L l x| ≤ cmpFun L l y - cmpFun L l x := by
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      MonotoneOn (fun t => cmpFun L l t + σ * gD1 α c L l t) (Icc 0 (3 * c / 5)) := by
    intro σ hσ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => cmpDens l (t / L) / L ^ 2 + σ * gD2 α c L l t)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · exact ((hasDerivAt_cmpFun L l t).fun_add ((hasDerivAt_gD1 α c L l
        (by linarith [ht.2] : t < c)).const_mul σ)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      exact ((hasDerivAt_cmpFun L l t).fun_add ((hasDerivAt_gD1 α c L l
        (by linarith [ht.2] : t < c)).const_mul σ)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h := abs_gD2_le hα hα' l hc hL hLc hK ht.1.le (by linarith [ht.2])
      rw [abs_le] at h
      rcases hσ with rfl | rfl <;> linarith
  have hxD : x ∈ Icc 0 (3 * c / 5) := ⟨hx, by linarith⟩
  have hyD : y ∈ Icc 0 (3 * c / 5) := ⟨hx.trans hxy, by linarith⟩
  have h1 := key 1 (Or.inl rfl) hxD hyD hxy
  have h2 := key (-1) (Or.inr rfl) hxD hyD hxy
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- `|G(s) − 2G(s+1) + G(s+2)| ≤ m(s+2) − m(s)` for `0 ≤ s`, `s + 2 ≤ 3c/5`. -/
private theorem second_diff_le (hα : 0 < α) (hα' : α < 1) {c L : ℝ} (l : ℕ) (hc : 0 < c)
    (hL : 0 < L) (hLc : L ≤ c) (hK : α * c ^ (α - 1) = L⁻¹) {s : ℝ} (hs : 0 ≤ s)
    (hs2 : 5 * (s + 2) ≤ 3 * c) :
    |gFun α c L l s - 2 * gFun α c L l (s + 1) + gFun α c L l (s + 2)| ≤
      cmpFun L l (s + 2) - cmpFun L l s := by
  have hderiv : ∀ r ∈ Icc s (s + 1),
      HasDerivWithinAt (fun r => gFun α c L l (r + 1) - gFun α c L l r)
        (gD1 α c L l (r + 1) - gD1 α c L l r) (Icc s (s + 1)) r := by
    intro r hr
    have h1 : HasDerivAt (fun r => gFun α c L l (r + 1)) (gD1 α c L l (r + 1)) r := by
      have := (hasDerivAt_gFun α c L l (t := r + 1) (by linarith [hr.2])).comp r
        ((hasDerivAt_id' r).add_const 1)
      rw [mul_one] at this
      exact this
    exact (h1.fun_sub (hasDerivAt_gFun α c L l (by linarith [hr.2]))).hasDerivWithinAt
  have hbound : ∀ r ∈ Ico s (s + 1),
      ‖gD1 α c L l (r + 1) - gD1 α c L l r‖ ≤ cmpFun L l (s + 2) - cmpFun L l s := by
    intro r hr
    rw [Real.norm_eq_abs]
    have h1 := gD1_sub_le hα hα' l hc hL hLc hK (x := r) (y := r + 1) (by linarith [hr.1])
      (by linarith) (by linarith [hr.2])
    have h2 := cmpFun_mono hL l (x := r + 1) (y := s + 2) (by linarith [hr.1])
      (by linarith [hr.2])
    have h3 := cmpFun_mono hL l (x := s) (y := r) hs hr.1
    linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (s + 1)
    ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, show s + 1 + 1 = s + 2 by ring, show s + 1 - s = 1 by ring,
    mul_one] at h
  calc |gFun α c L l s - 2 * gFun α c L l (s + 1) + gFun α c L l (s + 2)|
      = |gFun α c L l (s + 2) - gFun α c L l (s + 1) -
          (gFun α c L l (s + 1) - gFun α c L l s)| := by ring_nf
    _ ≤ _ := h

/-! ## Discrete identities -/

/-- Twice-summed-by-parts alternating sum: `4T = 2g₀ + 2(−1)^N g_N + Δ₀ + (−1)^(N−1) Δ_(N−1) +
Σ_(j ≤ N−2) (−1)^j Δ²g_j` with `N = m + 2`. -/
private theorem four_mul_alt (g : ℕ → ℝ) (m : ℕ) :
    4 * ∑ j ∈ Finset.range (m + 3), (-1) ^ j * g j =
      2 * g 0 + 2 * (-1) ^ m * g (m + 2) + (g 0 - g 1) +
        (-1) ^ (m + 1) * (g (m + 1) - g (m + 2)) +
        ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (g j - 2 * g (j + 1) + g (j + 2)) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  | succ m ih =>
    rw [show m + 1 + 3 = m + 3 + 1 by ring, Finset.sum_range_succ, mul_add, ih,
      show m + 1 + 1 = m + 2 by ring, Finset.sum_range_succ _ (m + 1),
      show m + 1 + 2 = m + 3 by ring, show m + 2 + 1 = m + 3 by ring]
    ring

private theorem sum_range_sub_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (j + 2) - f j) = f (n + 1) + f n - f 1 - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `ψ(1) ≤ 2 α c^(α−1)` for `c ≥ 2`. -/
private theorem psi_one_le (hα : 0 < α) (hα' : α < 1) {c : ℝ} (hc : 2 ≤ c) :
    c ^ α - (c - 1) ^ α ≤ 2 * (α * c ^ (α - 1)) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hs : -1 ≤ 1 / (c - 1) := by
    have : 0 ≤ 1 / (c - 1) := by positivity
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα.le hα'.le
  have he : c = (c - 1) * (1 + 1 / (c - 1)) := by field_simp; ring
  have h1 : c ^ α = (c - 1) ^ α * (1 + 1 / (c - 1)) ^ α := by
    conv_lhs => rw [he]
    exact Real.mul_rpow hc1.le (by positivity)
  have hP1 : 0 ≤ (c - 1) ^ α := Real.rpow_nonneg hc1.le α
  have hP : 0 < c ^ α := Real.rpow_pos_of_pos hc0 α
  have h2 := mul_le_mul_of_nonneg_left hb hP1
  have h3 : (c - 1) ^ α ≤ c ^ α := Real.rpow_le_rpow hc1.le (by linarith) hα.le
  have h4 : (c - 1) ^ α / (c - 1) ≤ 2 * (c ^ α / c) := by
    rw [div_le_iff₀ hc1]
    have : 2 * (c ^ α / c) * (c - 1) = c ^ α + c ^ α * ((c - 2) / c) := by field_simp; ring
    have : 0 ≤ c ^ α * ((c - 2) / c) := mul_nonneg hP.le (div_nonneg (by linarith) hc0.le)
    linarith
  calc c ^ α - (c - 1) ^ α ≤ α * ((c - 1) ^ α / (c - 1)) := by
        rw [h1]
        have : (c - 1) ^ α * (1 + α * (1 / (c - 1))) =
            (c - 1) ^ α + α * ((c - 1) ^ α / (c - 1)) := by ring
        linarith
    _ ≤ α * (2 * (c ^ α / c)) := mul_le_mul_of_nonneg_left h4 hα.le
    _ = 2 * (α * c ^ (α - 1)) := by rw [Real.rpow_sub_one hc0.ne']; ring

/-! ## The explicit bound -/

private theorem alternating_bound (hα : 0 < α) (hα' : α < 1) (l : ℕ) {N : ℕ} (hN : 20 ≤ N)
    (hU : 1 ≤ scaleU α N) {B : ℝ}
    (hB : ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B) :
    |topAlternating α N l - (if l = 0 then 1 / 2 else 0)| ≤
      (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) + ((N : ℝ) + 2) * B := by
  have hN1 : 1 ≤ N := by omega
  set L := scaleL α N with hLdef
  set c : ℝ := (N : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact_mod_cast hN1
  have hc20 : (20 : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast hN
  have hL : 0 < L := scaleL_pos hα hN1
  have hL1 : 1 ≤ L := one_le_scaleL hα hα' hN1
  have hLU : L * scaleU α N = c := scaleL_mul_scaleU hα hN1
  have hLc : L ≤ c := by nlinarith
  have hK : α * c ^ (α - 1) = L⁻¹ := (scaleL_inv hN1).symm
  set g : ℕ → ℝ := fun j => gFun α c L l (j : ℝ) with hg
  -- the alternating sum in terms of `g`
  have hT : topAlternating α N l = ∑ j ∈ Finset.range (N + 1), (-1) ^ j * g j := by
    simp only [topAlternating, topRatio, topExponent, topNode, hg, gFun, mul_assoc]
    rfl
  -- `g 0 = δ_(l0)`
  have hg0 : g 0 = if l = 0 then 1 else 0 := by
    simp only [hg, gFun, Nat.cast_zero, sub_zero, sub_self, neg_zero, Real.exp_zero, zero_div,
      one_mul]
    rcases Nat.eq_zero_or_pos l with h | h
    · simp [h]
    · simp [h.ne', zero_pow h.ne']
  -- nonnegativity and the tail bound
  have hgnn : ∀ j : ℕ, 0 ≤ g j := fun j => by
    simp only [hg, gFun]
    have : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL.le
    positivity
  have htail : ∀ j : ℕ, j ≤ N → (N : ℝ) ≤ 2 * j → g j ≤ B := by
    intro j hj h2j
    have hjc : (j : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast hj
    have hx0 : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL.le
    have hpsi := psi_ge hα hα' hc hjc
    rw [hK, ← div_eq_inv_mul] at hpsi
    have hxU : scaleU α N / 2 - 1 ≤ (j : ℝ) / L := by
      rw [scaleU_eq_div hα hN1, ← hLdef, ← hcdef]
      rw [div_div, le_div_iff₀ hL] at *
      have : c / (L * 2) * L = c / 2 := by field_simp
      nlinarith
    calc g j = Real.exp (-(c ^ α - (c - j) ^ α)) * ((j : ℝ) / L) ^ l := rfl
      _ ≤ Real.exp (-((j : ℝ) / L)) * ((j : ℝ) / L) ^ l := by
          gcongr
      _ = ((j : ℝ) / L) ^ l * Real.exp (-((j : ℝ) / L)) := mul_comm _ _
      _ ≤ B := hB _ hxU
  have hB0 : 0 ≤ B := (hgnn N).trans (htail N le_rfl (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith))
  -- the boundary difference `Δ₀`
  have hpsi1 : 0 ≤ c ^ α - (c - 1) ^ α := by
    have := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ c - 1) (by linarith : c - 1 ≤ c) hα.le
    linarith
  have hD0 : |g 0 - g 1| ≤ 2 / L := by
    have hE1 : Real.exp (-(c ^ α - (c - 1) ^ α)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hg1 : g 1 = Real.exp (-(c ^ α - (c - 1) ^ α)) * (1 / L) ^ l := by
      simp only [hg, gFun, Nat.cast_one]
    rw [hg0, hg1]
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      simp only [ite_true, pow_zero, mul_one]
      have h1 := Real.add_one_le_exp (-(c ^ α - (c - 1) ^ α))
      have h2 := psi_one_le hα hα' (by linarith : (2 : ℝ) ≤ c)
      rw [hK, ← div_eq_mul_inv] at h2
      have h3 : 0 < Real.exp (-(c ^ α - (c - 1) ^ α)) := Real.exp_pos _
      rw [abs_le]
      constructor <;> linarith
    · simp only [h.ne', ite_false, zero_sub, abs_neg]
      have hl1 : (1 / L) ^ l ≤ 1 / L :=
        pow_le_of_le_one (by positivity) ((div_le_one hL).mpr hL1) h.ne'
      have hl0 : 0 ≤ (1 / L) ^ l := by positivity
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hl0)]
      have : 0 ≤ 1 / L := by positivity
      calc Real.exp (-(c ^ α - (c - 1) ^ α)) * (1 / L) ^ l ≤ 1 * (1 / L) :=
            mul_le_mul hE1 hl1 hl0 zero_le_one
        _ ≤ 2 / L := by rw [one_mul]; gcongr; norm_num
  -- the second differences: a main part and a tail part
  obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set J := N / 2 with hJ
  obtain ⟨r, hr⟩ : ∃ r, m + 1 = (J + 1) + r := ⟨m - J, by omega⟩
  have hsq : ∀ j : ℕ, |(-1 : ℝ) ^ j * (g j - 2 * g (j + 1) + g (j + 2))| =
      |g j - 2 * g (j + 1) + g (j + 2)| := fun j => by
    rw [abs_mul, abs_neg_one_pow, one_mul]
  have hmain :
      |∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * (g j - 2 * g (j + 1) + g (j + 2))| ≤
        37 * (l.factorial : ℝ) / L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [hsq]
    have hstep : ∀ j ∈ Finset.range (J + 1), |g j - 2 * g (j + 1) + g (j + 2)| ≤
        cmpFun L l ((j + 2 : ℕ) : ℝ) - cmpFun L l (j : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h5 : 5 * ((j : ℝ) + 2) ≤ 3 * c := by
        rw [hcdef]
        have : 5 * (j + 2) ≤ 3 * N := by omega
        exact_mod_cast this
      have := second_diff_le hα hα' l hc hL hLc hK (Nat.cast_nonneg j) h5
      simp only [hg]
      push_cast
      exact this
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [sum_range_sub_two (fun j => cmpFun L l (j : ℝ)) (J + 1)]
    have h1 : cmpFun L l ((J + 1 + 1 : ℕ) : ℝ) ≤ 37 / 2 * (l.factorial : ℝ) / L :=
      cmpFun_le hL l (Nat.cast_nonneg _)
    have h2 : cmpFun L l ((J + 1 : ℕ) : ℝ) ≤ 37 / 2 * (l.factorial : ℝ) / L :=
      cmpFun_le hL l (Nat.cast_nonneg _)
    have h3 : cmpFun L l ((0 : ℕ) : ℝ) ≤ cmpFun L l ((1 : ℕ) : ℝ) :=
      cmpFun_mono hL l (Nat.cast_nonneg _) (Nat.cast_le.mpr zero_le_one)
    have h4 : cmpFun L l ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, cmpFun_zero]
    have : 37 * (l.factorial : ℝ) / L = 2 * (37 / 2 * (l.factorial : ℝ) / L) := by ring
    show cmpFun L l ((J + 1 + 1 : ℕ) : ℝ) + cmpFun L l ((J + 1 : ℕ) : ℝ) -
      cmpFun L l ((1 : ℕ) : ℝ) - cmpFun L l ((0 : ℕ) : ℝ) ≤ 37 * (l.factorial : ℝ) / L
    set X := 37 / 2 * (l.factorial : ℝ) / L
    rw [this]
    linarith
  have htail' : |∑ i ∈ Finset.range r, (-1 : ℝ) ^ (J + 1 + i) *
      (g (J + 1 + i) - 2 * g (J + 1 + i + 1) + g (J + 1 + i + 2))| ≤ 4 * B * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [hsq]
    have hstep : ∀ i ∈ Finset.range r,
        |g (J + 1 + i) - 2 * g (J + 1 + i + 1) + g (J + 1 + i + 2)| ≤ 4 * B := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hT1 : ∀ k : ℕ, J + 1 ≤ k → k ≤ N → 0 ≤ g k ∧ g k ≤ B := fun k hk1 hk2 =>
        ⟨hgnn k, htail k hk2 (by
          have : N ≤ 2 * k := by omega
          exact_mod_cast this)⟩
      obtain ⟨a0, a1⟩ := hT1 (J + 1 + i) (by omega) (by omega)
      obtain ⟨b0, b1⟩ := hT1 (J + 1 + i + 1) (by omega) (by omega)
      obtain ⟨c0, c1⟩ := hT1 (J + 1 + i + 2) (by omega) (by omega)
      rw [abs_le]
      constructor <;> linarith
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (r : ℝ) ≤ N := by
      have : r ≤ N := by omega
      exact_mod_cast this
    nlinarith
  -- assemble
  have hS : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (g j - 2 * g (j + 1) + g (j + 2)) =
      ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * (g j - 2 * g (j + 1) + g (j + 2)) +
      ∑ i ∈ Finset.range r, (-1 : ℝ) ^ (J + 1 + i) *
        (g (J + 1 + i) - 2 * g (J + 1 + i + 1) + g (J + 1 + i + 2)) := by
    rw [hr, Finset.sum_range_add]
  have hid := four_mul_alt g m
  rw [show m + 3 = N + 1 by omega, ← hT, hS] at hid
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hNm : (N : ℝ) = m + 2 := by rw [hm]; push_cast; ring
  have hgN : g (m + 2) ≤ B := htail (m + 2) (by omega) (by push_cast; linarith)
  have hgm : g (m + 1) ≤ B := htail (m + 1) (by omega) (by push_cast; linarith)
  have e1 : |2 * (-1 : ℝ) ^ m * g (m + 2)| ≤ 2 * B := by
    rw [abs_mul, abs_mul, abs_neg_one_pow, abs_of_nonneg (hgnn _)]
    norm_num
    exact hgN
  have e3 : |(-1 : ℝ) ^ (m + 1) * (g (m + 1) - g (m + 2))| ≤ B := by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_le]
    have := hgnn (m + 1)
    have := hgnn (m + 2)
    constructor <;> linarith
  have hδ : (if l = 0 then (1 : ℝ) / 2 else 0) = g 0 / 2 := by
    rw [hg0]
    split_ifs <;> norm_num
  set T := topAlternating α N l
  set S1 := ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * (g j - 2 * g (j + 1) + g (j + 2))
  set S2 := ∑ i ∈ Finset.range r, (-1 : ℝ) ^ (J + 1 + i) *
    (g (J + 1 + i) - 2 * g (J + 1 + i + 1) + g (J + 1 + i + 2))
  have h4 : 4 * (T - g 0 / 2) = 2 * (-1 : ℝ) ^ m * g (m + 2) + (g 0 - g 1) +
      (-1 : ℝ) ^ (m + 1) * (g (m + 1) - g (m + 2)) + S1 + S2 := by
    linarith
  have hfin : |4 * (T - g 0 / 2)| ≤
      2 * B + 2 / L + B + 37 * (l.factorial : ℝ) / L + 4 * B * N := by
    rw [h4]
    have a1 := abs_add_le (2 * (-1 : ℝ) ^ m * g (m + 2) + (g 0 - g 1) +
      (-1 : ℝ) ^ (m + 1) * (g (m + 1) - g (m + 2)) + S1) S2
    have a2 := abs_add_le (2 * (-1 : ℝ) ^ m * g (m + 2) + (g 0 - g 1) +
      (-1 : ℝ) ^ (m + 1) * (g (m + 1) - g (m + 2))) S1
    have a3 := abs_add_le (2 * (-1 : ℝ) ^ m * g (m + 2) + (g 0 - g 1))
      ((-1 : ℝ) ^ (m + 1) * (g (m + 1) - g (m + 2)))
    have a4 := abs_add_le (2 * (-1 : ℝ) ^ m * g (m + 2)) (g 0 - g 1)
    linarith
  rw [hδ]
  have h5 : |T - g 0 / 2| = |4 * (T - g 0 / 2)| / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have h6 : ((2 + 37 * (l.factorial : ℝ)) / (4 * L) + ((N : ℝ) + 2) * B) * 4 =
      2 / L + 37 * (l.factorial : ℝ) / L + 4 * B * N + 8 * B := by
    field_simp
    ring
  rw [h5, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), h6]
  linarith

/-! ## The exponentially small tail -/

/-- `x^l e^(−x) ≤ 6^l l! e^(5/6) e^(−5U/12)` for `0 ≤ x` and `U/2 − 1 ≤ x`. -/
private theorem pow_mul_exp_le (l : ℕ) {x U : ℝ} (hx0 : 0 ≤ x) (hx : U / 2 - 1 ≤ x) :
    x ^ l * Real.exp (-x) ≤
      6 ^ l * (l.factorial : ℝ) * Real.exp (5 / 6) * Real.exp (-(5 / 12 * U)) := by
  have h1 :=
    Real.pow_div_factorial_le_exp (x / 6) (div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 6)) l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have h6 : (0 : ℝ) < 6 ^ l := by positivity
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ h6] at h1
  have hxl : x ^ l ≤ 6 ^ l * (l.factorial : ℝ) * Real.exp (x / 6) := by
    calc x ^ l ≤ Real.exp (x / 6) * l.factorial * 6 ^ l := h1
      _ = 6 ^ l * (l.factorial : ℝ) * Real.exp (x / 6) := by ring
  calc x ^ l * Real.exp (-x) ≤ 6 ^ l * (l.factorial : ℝ) * Real.exp (x / 6) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hxl (Real.exp_pos _).le
    _ = 6 ^ l * (l.factorial : ℝ) * Real.exp (-(5 / 6 * x)) := by
        rw [mul_assoc, ← Real.exp_add, show x / 6 + -x = -(5 / 6 * x) by ring]
    _ ≤ 6 ^ l * (l.factorial : ℝ) * Real.exp (5 / 6 - 5 / 12 * U) := by
        gcongr
        linarith
    _ = 6 ^ l * (l.factorial : ℝ) * Real.exp (5 / 6) * Real.exp (-(5 / 12 * U)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

private theorem alternating_tail (hα : 0 < α) (l : ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x →
      ((N : ℝ) + 2) * (x ^ l * Real.exp (-x)) ≤ C * Real.exp (-(scaleU α N / 3)) := by
  set K := 6 ^ l * (l.factorial : ℝ) * Real.exp (5 / 6) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hapos : 0 < α ^ α⁻¹ := Real.rpow_pos_of_pos hα _
  refine ⟨3 * K / α ^ α⁻¹, ?_⟩
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α⁻¹ (1 / 12) (by norm_num)).comp
    (tendsto_scaleU hα)
  filter_upwards [eventually_ge_atTop 1, (tendsto_scaleU hα).eventually_ge_atTop 2,
    hlim.eventually (eventually_le_nhds zero_lt_one)] with N hN1 hU2 hsmall x hx
  simp only [Function.comp_apply] at hsmall
  have hx0 : 0 ≤ x := by linarith
  have hN : (N : ℝ) = scaleU α N ^ α⁻¹ / α ^ α⁻¹ := by
    rw [scaleU, Real.mul_rpow hα.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_rpow_inv (Nat.cast_nonneg _) hα.ne']
    field_simp
  have hNe : (N : ℝ) * Real.exp (-(1 / 12) * scaleU α N) ≤ 1 / α ^ α⁻¹ := by
    rw [hN, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsmall hapos.le
  have hpe := pow_mul_exp_le l hx0 hx
  have hsplit : Real.exp (-(5 / 12 * scaleU α N)) =
      Real.exp (-(1 / 12) * scaleU α N) * Real.exp (-(scaleU α N / 3)) := by
    rw [← Real.exp_add]
    ring_nf
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpe0 : 0 ≤ x ^ l * Real.exp (-x) := by positivity
  have hE0 : 0 ≤ Real.exp (-(scaleU α N / 3)) := (Real.exp_pos _).le
  calc ((N : ℝ) + 2) * (x ^ l * Real.exp (-x))
      ≤ (3 * N) * (K * Real.exp (-(5 / 12 * scaleU α N))) :=
        mul_le_mul (by linarith) hpe hpe0 (by positivity)
    _ = 3 * K * ((N : ℝ) * Real.exp (-(1 / 12) * scaleU α N)) *
          Real.exp (-(scaleU α N / 3)) := by
        rw [hsplit]
        ring
    _ ≤ 3 * K * (1 / α ^ α⁻¹) * Real.exp (-(scaleU α N / 3)) := by gcongr
    _ = 3 * K / α ^ α⁻¹ * Real.exp (-(scaleU α N / 3)) := by ring

end Bounds

/-- **The alternating sum `T_l = Σ_(j=0)^N (−1)^j b_j x_j^l`.** For `20 ≤ N` with `U ≥ 1` and
any bound `B` for `x^l e^(−x)` on `x ≥ U/2 − 1`, `T_l` is within `(2 + 37 l!)/(4L) + (N + 2) B`
of `δ_(l0)/2`; and `(N + 2) x^l e^(−x)` on that range is eventually `O(e^(−U/3))`. -/
theorem alternating' (α : ℝ) (hα : 0 < α) (hα' : α < 1) (l : ℕ) :
    (∀ N : ℕ, 20 ≤ N → 1 ≤ scaleU α N → ∀ B : ℝ,
      (∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B) →
      |topAlternating α N l - (if l = 0 then 1 / 2 else 0)| ≤
        (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) + ((N : ℝ) + 2) * B) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x →
      ((N : ℝ) + 2) * (x ^ l * Real.exp (-x)) ≤ C * Real.exp (-(scaleU α N / 3)) :=
  ⟨fun _ hN hU _ hB => alternating_bound hα hα' l hN hU hB, alternating_tail hα l⟩

end OptimalApproximantsOq6MultipleZeros.ThmBProof
