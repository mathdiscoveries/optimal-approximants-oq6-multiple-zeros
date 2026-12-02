/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.ThmB.Assembly
import OptimalApproximantsOq6MultipleZeros.ThmB.Top
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The threshold corollary of Theorem B

For `ω_k = e^(−k^α)` with `0 < α < 1` and `f = (1 − z)^m`, every optimal sequence converges to
zero compactly on the closed disc away from `z = 1` exactly when `m α < 1`; for `m α > 1` the
endpoint value `|r_n(−1)|` tends to infinity, and at `m α = 1` it tends to `α^m / (2 (m−1)!)`.

Necessity and the two endpoint statements follow from Theorem B (`endpoint_two_term_of`), which
gives `(−1)^N r_n(−1) = lead_N (1 + o(1))` with `|lead_N| = α^m N^(mα−1) / (2 (m−1)!)`.

For sufficiency, once the moment matrix is invertible the residual coefficients are real,
`r_(N−j) = Σ_l (w_l / L) b_j x_j^l` with `w = A⁻¹ v` and `|w_l| = U^s |κ̃_l| = O(U^s)`. Abel
summation bounds `‖(1 − z) r_n(z)‖` on the closed disc by the total variation of `j ↦ r_(N−j)`,
and the total variation of `j ↦ b_j x_j^l` is at most `6 · 2^l l!` uniformly in `N`, by
telescoping `e^(−ψ_j/2)`. Hence `‖(1 − z) r_n(z)‖ = O(U^s / L) = O(N^(mα−1)) → 0`, and dividing by
`‖1 − z‖ ≥ δ > 0` on a compact set avoiding `1` gives uniform convergence.
-/

public section

open Filter Asymptotics Polynomial
open scoped Topology Matrix

namespace OptimalApproximantsOq6MultipleZeros.ThmBProof

/-! ## Abel summation -/

private theorem abel_identity (c : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (N + 1), c k * z ^ k =
      c 0 + ∑ k ∈ Finset.range N, (c (k + 1) - c k) * z ^ (k + 1) - c N * z ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

/-- Abel summation on the closed unit disc. -/
private theorem abel_bound {r : Poly} {N : ℕ} (hr : r.natDegree ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * r.eval z‖ ≤
      ‖r.coeff 0‖ + ∑ k ∈ Finset.range N, ‖r.coeff (k + 1) - r.coeff k‖ + ‖r.coeff N‖ := by
  have hp : ∀ k : ℕ, ‖z ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hr), abel_identity]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp _)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp _)

/-- The total variation `|g 0| + Σ_(j<N) |g j − g (j+1)| + |g N|`. -/
private noncomputable def totVar (g : ℕ → ℝ) (N : ℕ) : ℝ :=
  |g 0| + ∑ j ∈ Finset.range N, |g j - g (j + 1)| + |g N|

/-- Abel summation in reversed coordinates: if `r_(N−j) = G j` for `j ≤ N`, then on the closed
disc `‖(1 − z) r(z)‖` is at most the total variation of `G`. -/
private theorem abel_bound_rev {r : Poly} {N : ℕ} (hr : r.natDegree ≤ N) {G : ℕ → ℝ}
    (hG : ∀ j ≤ N, r.coeff (N - j) = (G j : ℂ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * r.eval z‖ ≤ totVar G N := by
  have hc : ∀ k ≤ N, r.coeff k = (G (N - k) : ℂ) := fun k hk => by
    rw [← hG (N - k) (Nat.sub_le _ _), Nat.sub_sub_self hk]
  refine (abel_bound hr hz).trans (le_of_eq ?_)
  have hsum : ∑ k ∈ Finset.range N, ‖r.coeff (k + 1) - r.coeff k‖ =
      ∑ k ∈ Finset.range N, |G (N - 1 - k) - G (N - 1 - k + 1)| := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hc (k + 1) (by omega), hc k (by omega), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show N - (k + 1) = N - 1 - k by omega,
      show N - k = N - 1 - k + 1 by omega]
  have hrefl := Finset.sum_range_reflect (fun j => |G j - G (j + 1)|) N
  beta_reduce at hrefl
  rw [hsum, hrefl, hc 0 (Nat.zero_le _), hc N le_rfl, Nat.sub_zero, Nat.sub_self,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, totVar]
  ring

/-- The total variation of a linear combination. -/
private theorem totVar_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (g : ι → ℕ → ℝ) (N : ℕ) :
    totVar (fun j => ∑ i ∈ s, a i * g i j) N ≤ ∑ i ∈ s, |a i| * totVar (g i) N := by
  have h1 : ∀ j, |∑ i ∈ s, a i * g i j| ≤ ∑ i ∈ s, |a i| * |g i j| := fun j =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))
  have h2 : ∀ j, |∑ i ∈ s, a i * g i j - ∑ i ∈ s, a i * g i (j + 1)| ≤
      ∑ i ∈ s, |a i| * |g i j - g i (j + 1)| := fun j => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [← mul_sub, abs_mul]
  have e : ∑ i ∈ s, |a i| * totVar (g i) N = ∑ i ∈ s, |a i| * |g i 0| +
      ∑ j ∈ Finset.range N, ∑ i ∈ s, |a i| * |g i j - g i (j + 1)| +
        ∑ i ∈ s, |a i| * |g i N| := by
    rw [Finset.sum_comm (s := Finset.range N)]
    simp only [totVar, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  exact add_le_add (add_le_add (h1 0) (Finset.sum_le_sum fun j _ => h2 j)) (h1 N)

/-! ## The total variation of `j ↦ b_j x_j^l` -/

/-- `t^l e^(−t/2) ≤ 2^l l!` for `t ≥ 0`. -/
private theorem pow_mul_exp_neg_half_le {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    t ^ l * Real.exp (-(t / 2)) ≤ 2 ^ l * l.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := t / 2) (by positivity) l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  rw [div_pow, div_div, div_le_iff₀ (mul_pos h2 hf)] at h
  have he : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc t ^ l * Real.exp (-(t / 2))
      ≤ Real.exp (t / 2) * (2 ^ l * l.factorial) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 2 ^ l * l.factorial * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by ring
    _ = 2 ^ l * l.factorial := by rw [he, mul_one]

/-- Let `0 ≤ x_j ≤ ψ_j` with `x` and `ψ` nondecreasing on `0, …, N`. Then the total variation
of `g_j = e^(−ψ_j) x_j^l` on `0, …, N` is at most `6 · 2^l l!`. With `β_j = e^(−ψ_j/2)` and
`A_j = (e^(−ψ_j) − e^(−ψ_(j+1))) x_j^l`: `|g_j − g_(j+1)| ≤ 2 A_j − (g_j − g_(j+1))` and
`A_j ≤ 2 · 2^l l! (β_j − β_(j+1))`, and both telescope. -/
private theorem totVar_exp_le {x ψ : ℕ → ℝ} {N : ℕ} (l : ℕ)
    (hx0 : ∀ j ≤ N, 0 ≤ x j) (hxψ : ∀ j ≤ N, x j ≤ ψ j)
    (hx : ∀ j < N, x j ≤ x (j + 1)) (hψ : ∀ j < N, ψ j ≤ ψ (j + 1)) :
    totVar (fun j => Real.exp (-ψ j) * x j ^ l) N ≤ 6 * (2 ^ l * l.factorial) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ l * l.factorial := ⟨_, rfl⟩
  rw [← hK]
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, ∀ j, β j = Real.exp (-(ψ j / 2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = Real.exp (-ψ j) * x j ^ l := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ,
      ∀ j, A j = (Real.exp (-ψ j) - Real.exp (-ψ (j + 1))) * x j ^ l := ⟨_, fun _ => rfl⟩
  have hgf : (fun j => Real.exp (-ψ j) * x j ^ l) = g := funext fun j => (hg j).symm
  rw [hgf]
  have hsq : ∀ j, Real.exp (-ψ j) = β j ^ 2 := fun j => by
    rw [hβ, sq, ← Real.exp_add]
    congr 1
    ring
  have hβpos : ∀ j, 0 < β j := fun j => by rw [hβ]; exact Real.exp_pos _
  have hβmono : ∀ j < N, β (j + 1) ≤ β j := fun j hj => by
    rw [hβ, hβ]
    exact Real.exp_le_exp.mpr (by linarith [hψ j hj])
  have hpow0 : ∀ j ≤ N, 0 ≤ x j ^ l := fun j hj => pow_nonneg (hx0 j hj) l
  have hβK : ∀ j ≤ N, β j * x j ^ l ≤ K := fun j hj => by
    have hh : Real.exp (-(ψ j / 2)) ≤ Real.exp (-(x j / 2)) :=
      Real.exp_le_exp.mpr (by linarith [hxψ j hj])
    rw [hβ, hK, mul_comm]
    exact (mul_le_mul_of_nonneg_left hh (hpow0 j hj)).trans
      (pow_mul_exp_neg_half_le (hx0 j hj) l)
  have hβ1 : ∀ j ≤ N, β j ≤ 1 := fun j hj => by
    rw [hβ]
    exact Real.exp_le_one_iff.mpr (by linarith [hx0 j hj, hxψ j hj])
  have hg0 : ∀ j ≤ N, 0 ≤ g j := fun j hj => by
    rw [hg]
    exact mul_nonneg (Real.exp_pos _).le (hpow0 j hj)
  have hgK : ∀ j ≤ N, g j ≤ K := fun j hj => by
    rw [hg, hsq, sq, mul_assoc]
    calc β j * (β j * x j ^ l) ≤ 1 * (β j * x j ^ l) :=
          mul_le_mul_of_nonneg_right (hβ1 j hj) (mul_nonneg (hβpos j).le (hpow0 j hj))
      _ ≤ K := by rw [one_mul]; exact hβK j hj
  have hd : ∀ j < N, |g j - g (j + 1)| ≤ 2 * A j - (g j - g (j + 1)) := fun j hj => by
    have he : Real.exp (-ψ (j + 1)) ≤ Real.exp (-ψ j) :=
      Real.exp_le_exp.mpr (by linarith [hψ j hj])
    have hA0 : 0 ≤ A j := by
      rw [hA]
      exact mul_nonneg (sub_nonneg.mpr he) (hpow0 j hj.le)
    have hB : 0 ≤ Real.exp (-ψ (j + 1)) * (x (j + 1) ^ l - x j ^ l) :=
      mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (pow_le_pow_left₀ (hx0 j hj.le) (hx j hj) l))
    have hdA : g j - g (j + 1) = A j - Real.exp (-ψ (j + 1)) * (x (j + 1) ^ l - x j ^ l) := by
      rw [hg, hg, hA]
      ring
    rw [abs_le]
    constructor <;> linarith
  have hAβ : ∀ j < N, A j ≤ 2 * K * (β j - β (j + 1)) := fun j hj => by
    have hm := hβmono j hj
    have hb := hβK j hj.le
    have hp := hpow0 j hj.le
    have e : A j = (β j - β (j + 1)) * ((β j + β (j + 1)) * x j ^ l) := by
      rw [hA, hsq, hsq]
      ring
    rw [e, mul_comm (2 * K)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hm)
    nlinarith [mul_le_mul_of_nonneg_right hm hp]
  have hsumA : ∑ j ∈ Finset.range N, A j ≤ 2 * K := by
    calc ∑ j ∈ Finset.range N, A j
        ≤ ∑ j ∈ Finset.range N, 2 * K * (β j - β (j + 1)) :=
          Finset.sum_le_sum fun j hj => hAβ j (Finset.mem_range.mp hj)
      _ = 2 * K * (β 0 - β N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ 2 * K := by nlinarith [hβpos N, hβ1 0 (Nat.zero_le _)]
  have h1 : ∑ j ∈ Finset.range N, |g j - g (j + 1)| ≤ 2 * (2 * K) - (g 0 - g N) := by
    calc ∑ j ∈ Finset.range N, |g j - g (j + 1)|
        ≤ ∑ j ∈ Finset.range N, (2 * A j - (g j - g (j + 1))) :=
          Finset.sum_le_sum fun j hj => hd j (Finset.mem_range.mp hj)
      _ = 2 * ∑ j ∈ Finset.range N, A j - (g 0 - g N) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ 2 * (2 * K) - (g 0 - g N) := by linarith
  rw [totVar, abs_of_nonneg (hg0 0 (Nat.zero_le _)), abs_of_nonneg (hg0 N le_rfl)]
  linarith [hgK N le_rfl]

variable {α : ℝ}

/-- The total variation of `j ↦ b_j x_j^l` on `0, …, N` is at most `6 · 2^l l!`. -/
private theorem totVar_top_le (hα : 0 < α) (hα' : α < 1) {N : ℕ} (hN : 1 ≤ N) (l : ℕ) :
    totVar (fun j => topRatio α N j * topNode α N j ^ l) N ≤ 6 * (2 ^ l * l.factorial) := by
  refine totVar_exp_le (x := topNode α N) (ψ := topExponent α N) l
    (fun j _ => topNode_nonneg hα N j) (fun j hj => topNode_le_topExponent hα hα' hN hj)
    (fun j _ => ?_) (fun j hj => ?_)
  · unfold topNode
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (scaleL_pos hα hN).le
  · unfold topExponent
    have h1 : (0 : ℝ) ≤ (N : ℝ) - ((j + 1 : ℕ) : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
      linarith
    have h2 : (N : ℝ) - ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) - (j : ℝ) := by push_cast; linarith
    linarith [Real.rpow_le_rpow h1 h2 hα.le]

/-! ## The residual bound -/

/-- Once the moment matrix is invertible, the residual coefficients are real:
`r_(N−j) = Σ_l (w_l / L) b_j x_j^l` with `w = A⁻¹ v`. -/
private theorem coeff_residual_eq (hα : 0 < α) {s n : ℕ} {q : Poly}
    (h : IsOptimal (stretchedWeight α) (onePow (s + 1)) n q)
    (hdet : IsUnit (momMat α s (n + (s + 1))).det) {j : ℕ} (hj : j ≤ n + (s + 1)) :
    (residual (onePow (s + 1)) q).coeff (n + (s + 1) - j) =
      ((∑ l : Fin (s + 1), ((momMat α s (n + (s + 1)))⁻¹ *ᵥ momRhs α s (n + (s + 1))) l /
          scaleL α (n + (s + 1)) *
        (topRatio α (n + (s + 1)) j * topNode α (n + (s + 1)) j ^ (l : ℕ)) : ℝ) : ℂ) := by
  obtain ⟨κ, hc, hsys⟩ := exists_kernel hα h
  set N := n + (s + 1)
  set A := momMat α s N
  set w := A⁻¹ *ᵥ momRhs α s N
  set A' := Complex.ofRealHom.mapMatrix A
  have h1 : A' *ᵥ κ = fun i => ((momRhs α s N i : ℝ) : ℂ) := by
    funext i
    simp only [momRhs, Complex.ofReal_pow]
    rw [← hsys i]
    simp [A', A, Matrix.mulVec, dotProduct, momMat]
  have hw : A *ᵥ w = momRhs α s N := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 : A' *ᵥ (fun l => ((w l : ℝ) : ℂ)) = fun i => ((momRhs α s N i : ℝ) : ℂ) := by
    funext i
    rw [← hw]
    simp [A', Matrix.mulVec, dotProduct]
  have hdet' : A'.det ≠ 0 := by
    rw [show A'.det = Complex.ofRealHom A.det from (RingHom.map_det _ _).symm]
    exact Complex.ofReal_ne_zero.mpr hdet.ne_zero
  have hκ : κ = fun l => ((w l : ℝ) : ℂ) := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet'
      (v := κ - fun l => ((w l : ℝ) : ℂ)) (by rw [Matrix.mulVec_sub, h1, h2, sub_self])
    exact sub_eq_zero.mp this
  rw [hc j hj, hκ]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Abel's bound for the optimal residual: on the closed disc,
`‖(1 − z) r_n(z)‖ ≤ L⁻¹ U^s Σ_l 6 · 2^l l! |κ̃_l|` once the moment matrix is invertible. -/
private theorem residual_mul_bound (hα : 0 < α) (hα' : α < 1) {s n : ℕ} {q : Poly}
    (h : IsOptimal (stretchedWeight α) (onePow (s + 1)) n q)
    (hdet : IsUnit (momMat α s (n + (s + 1))).det) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * (residual (onePow (s + 1)) q).eval z‖ ≤
      (scaleL α (n + (s + 1)))⁻¹ * scaleU α (n + (s + 1)) ^ s *
        ∑ l : Fin (s + 1), 6 * (2 ^ (l : ℕ) * (l : ℕ).factorial) *
          |kernelCoeff α s l (n + (s + 1))| := by
  have hN1 : 1 ≤ n + (s + 1) := by omega
  have hL := scaleL_pos hα hN1
  have hU := scaleU_pos hα hN1
  have hdeg : (residual (onePow (s + 1)) q).natDegree ≤ n + (s + 1) := by
    have := natDegree_residual_le (onePow (s + 1)) q n h.1
    rwa [natDegree_onePow] at this
  refine (abel_bound_rev hdeg (G := fun j => ∑ l : Fin (s + 1),
      ((momMat α s (n + (s + 1)))⁻¹ *ᵥ momRhs α s (n + (s + 1))) l / scaleL α (n + (s + 1)) *
        (topRatio α (n + (s + 1)) j * topNode α (n + (s + 1)) j ^ (l : ℕ)))
      (fun j hj => coeff_residual_eq hα h hdet hj) hz).trans ?_
  refine (totVar_sum_le Finset.univ
    (fun l => ((momMat α s (n + (s + 1)))⁻¹ *ᵥ momRhs α s (n + (s + 1))) l /
      scaleL α (n + (s + 1)))
    (fun l j => topRatio α (n + (s + 1)) j * topNode α (n + (s + 1)) j ^ (l : ℕ))
    (n + (s + 1))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hwl : |((momMat α s (n + (s + 1)))⁻¹ *ᵥ momRhs α s (n + (s + 1))) l /
      scaleL α (n + (s + 1))| = (scaleL α (n + (s + 1)))⁻¹ * scaleU α (n + (s + 1)) ^ s *
        |kernelCoeff α s l (n + (s + 1))| := by
    rw [mulVec_momRhs hU.ne' l, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (pow_pos hU s)]
    ring
  have hc : 0 ≤ (scaleL α (n + (s + 1)))⁻¹ * scaleU α (n + (s + 1)) ^ s *
      |kernelCoeff α s l (n + (s + 1))| :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hL.le) (pow_nonneg hU.le s)) (abs_nonneg _)
  rw [hwl]
  calc _ ≤ (scaleL α (n + (s + 1)))⁻¹ * scaleU α (n + (s + 1)) ^ s *
        |kernelCoeff α s l (n + (s + 1))| * (6 * (2 ^ (l : ℕ) * (l : ℕ).factorial)) :=
        mul_le_mul_of_nonneg_left (totVar_top_le hα hα' hN1 l) hc
    _ = _ := by ring

/-- `L⁻¹ U^s = α^(s+1) N^((s+1)α − 1)`. -/
private theorem inv_scaleL_mul_pow_eq {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    (scaleL α N)⁻¹ * scaleU α N ^ s = α ^ (s + 1) * (N : ℝ) ^ (((s + 1 : ℕ) : ℝ) * α - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have he : ((s + 1 : ℕ) : ℝ) * α - 1 = (α - 1) + α * (s : ℝ) := by push_cast; ring
  rw [he, Real.rpow_add hN0, Real.rpow_mul_natCast hN0.le, scaleL_inv hN, scaleU]
  ring

/-- For `(s+1) α < 1` the bound `L⁻¹ U^s Σ_l 6 · 2^l l! |κ̃_l|` tends to zero. -/
private theorem tendsto_bound (hα : 0 < α) (hα' : α < 1) (hM : MomentHyp α) {s : ℕ}
    (hs : ((s + 1 : ℕ) : ℝ) * α < 1) :
    Tendsto (fun N => (scaleL α N)⁻¹ * scaleU α N ^ s *
      ∑ l : Fin (s + 1), 6 * (2 ^ (l : ℕ) * (l : ℕ).factorial) * |kernelCoeff α s l N|)
      atTop (𝓝 0) := by
  obtain ⟨hk, -⟩ := kernelCoeff_expansion hα hα' hM s
  have hS : (fun N => ∑ l : Fin (s + 1), 6 * (2 ^ (l : ℕ) * (l : ℕ).factorial) *
      |kernelCoeff α s l N|) =O[atTop] (fun _ => (1 : ℝ)) :=
    IsBigO.fun_sum fun l _ => ((hk l).abs_left).const_mul_left _
  have hp : Tendsto (fun N : ℕ => (scaleL α N)⁻¹ * scaleU α N ^ s * 1) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (y := 1 - ((s + 1 : ℕ) : ℝ) * α) (by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul (α ^ (s + 1))
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [mul_one, inv_scaleL_mul_pow_eq hN s, Function.comp_apply, neg_sub]
  exact ((isBigO_refl (fun N : ℕ => (scaleL α N)⁻¹ * scaleU α N ^ s) atTop).mul hS).trans_tendsto
    hp

/-- Sufficiency: for `m α < 1` every optimal sequence converges compactly. -/
private theorem compact_of_lt (hα : 0 < α) (hα' : α < 1) (hM : MomentHyp α) {s : ℕ}
    (hs : ((s + 1 : ℕ) : ℝ) * α < 1) {q : ℕ → Poly}
    (hq : OptimalSequence (stretchedWeight α) (onePow (s + 1)) q) :
    CompactConvergence (onePow (s + 1)) q := by
  intro K hK hKz
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (f := fun z : ℂ => ‖1 - z‖)
    (continuous_const.sub continuous_id).norm.continuousOn (a := 0) fun z hz => by
      have h1 := (hKz z hz).2
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => h1 ?_)
      rw [← h, onePow, eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega)]
  obtain ⟨hunit, -, -⟩ := inv_momMat_expansion hα hα' hM s
  have ht := tendsto_add_atTop_nat (s + 1)
  have hB := (tendsto_bound hα hα' hM hs).comp ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually hunit, hB.eventually (gt_mem_nhds (mul_pos hε hδ))] with n hn hb
  intro z hz
  rw [dist_zero_left]
  have h1 := residual_mul_bound hα hα' (hq n) hn (hKz z hz).1
  have h2 : δ ≤ ‖1 - z‖ := hδK z hz
  have hb' : (scaleL α (n + (s + 1)))⁻¹ * scaleU α (n + (s + 1)) ^ s *
      ∑ l : Fin (s + 1), 6 * (2 ^ (l : ℕ) * (l : ℕ).factorial) *
        |kernelCoeff α s l (n + (s + 1))| < ε * δ := hb
  rw [norm_mul] at h1
  have h3 : δ * ‖(residual (onePow (s + 1)) (q n)).eval z‖ < ε * δ :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1) hb'
  rw [mul_comm ε] at h3
  exact lt_of_mul_lt_mul_left h3 hδ.le

/-! ## The endpoint value -/

/-- `(−1)^N r_n(−1) − lead_N = o(lead_N)`, from Theorem B. -/
private theorem endpoint_isLittleO (hα : 0 < α) (hα' : α < 1) (hM : MomentHyp α)
    (hT : AlternatingHyp α) {s : ℕ} {q : ℕ → Poly}
    (hq : OptimalSequence (stretchedWeight α) (onePow (s + 1)) q) :
    (fun n : ℕ => (-1 : ℂ) ^ (n + (s + 1)) * (residual (onePow (s + 1)) (q n)).eval (-1) -
        ((endpointLead (s + 1) α (n + (s + 1)) : ℝ) : ℂ)) =o[atTop]
      fun n => endpointLead (s + 1) α (n + (s + 1)) := by
  have h := (endpoint_two_term_of hα hα' hM hT (s + 1) (by omega)).2 q hq
  have ht := tendsto_add_atTop_nat (s + 1)
  have hε : (fun n => (scaleU α (n + (s + 1)) ^ 2)⁻¹ + (scaleL α (n + (s + 1)))⁻¹) =o[atTop]
      (fun _ => (1 : ℝ)) := (isLittleO_one_iff ℝ).mpr ((tendsto_errEps hα hα').comp ht)
  have hu : (fun n => endpointSecond (s + 1) α / scaleU α (n + (s + 1))) =o[atTop]
      (fun _ => (1 : ℝ)) := by
    refine (isLittleO_one_iff ℝ).mpr ?_
    have := ((tendsto_inv_scaleU hα).comp ht).const_mul (endpointSecond (s + 1) α)
    rw [mul_zero] at this
    exact this.congr fun n => by rw [Function.comp_apply, div_eq_mul_inv]
  have hl := isBigO_refl (fun n => endpointLead (s + 1) α (n + (s + 1))) atTop
  have h1 := h.trans_isLittleO ((hl.mul_isLittleO hε).congr_right fun n => mul_one _)
  have h2r := (hl.mul_isLittleO hu).congr_right fun n => mul_one _
  have h2 : (fun n => ((endpointLead (s + 1) α (n + (s + 1)) *
      (1 + endpointSecond (s + 1) α / scaleU α (n + (s + 1))) : ℝ) : ℂ) -
        ((endpointLead (s + 1) α (n + (s + 1)) : ℝ) : ℂ)) =o[atTop]
      fun n => endpointLead (s + 1) α (n + (s + 1)) := by
    rw [← isLittleO_norm_left]
    refine h2r.norm_left.congr_left fun n => ?_
    rw [← Complex.ofReal_sub, Complex.norm_real]
    congr 1
    ring
  exact (h1.add h2).congr_left fun n => by ring

/-- **Threshold corollary of Theorem B.** For `0 < α < 1`, `m ≥ 1` and `f = (1 − z)^m`, every
optimal sequence converges to zero compactly on the closed disc away from the zero of `f`
exactly when `m α < 1`; for `m α > 1` the endpoint value `|r_n(−1)|` tends to infinity, and for
`m α = 1` it tends to `α^m / (2 (m−1)!)`. The moment and alternating-sum inputs enter as
hypotheses, as in `endpoint_two_term_of`. -/
theorem threshold_of {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hM : MomentHyp α) (hT : AlternatingHyp α)
    (m : ℕ) (hm : 1 ≤ m) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (CompactConvergence (onePow m) q ↔ (m : ℝ) * α < 1) ∧
      (1 < (m : ℝ) * α →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop atTop) ∧
      ((m : ℝ) * α = 1 →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop
          (𝓝 (α ^ m / (2 * ((m - 1).factorial : ℝ))))) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  refine ⟨exists_optimalSequence _ (fun k => (stretchedWeight_pos α k).le) _, fun q hq => ?_⟩
  have hD := endpoint_isLittleO hα hα' hM hT hq
  have ht := tendsto_add_atTop_nat (s + 1)
  have hnorm : ∀ n, ‖(residual (onePow (s + 1)) (q n)).eval (-1)‖ =
      ‖(-1 : ℂ) ^ (n + (s + 1)) * (residual (onePow (s + 1)) (q n)).eval (-1)‖ := fun n => by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((s + 1 : ℕ) : ℝ) * α - 1 := ⟨_, rfl⟩
  have hF : (0 : ℝ) < 2 * (s.factorial : ℝ) := by positivity
  have hlead : ∀ N : ℕ, |endpointLead (s + 1) α N| =
      α ^ (s + 1) * (N : ℝ) ^ p / (2 * (s.factorial : ℝ)) := by
    intro N
    have e : endpointLead (s + 1) α N =
        (-1) ^ s * (α ^ (s + 1) * (N : ℝ) ^ p / (2 * (s.factorial : ℝ))) := by
      rw [endpointLead, Nat.add_sub_cancel, ← hp]
      ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  have hlow : ∀ᶠ n in atTop, |endpointLead (s + 1) α (n + (s + 1))| / 2 ≤
      ‖(residual (onePow (s + 1)) (q n)).eval (-1)‖ := by
    filter_upwards [hD.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    have h1 := norm_sub_norm_le ((endpointLead (s + 1) α (n + (s + 1)) : ℝ) : ℂ)
      ((-1 : ℂ) ^ (n + (s + 1)) * (residual (onePow (s + 1)) (q n)).eval (-1))
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs] at hn
    rw [hnorm n]
    linarith
  refine ⟨⟨fun hcc => ?_, fun hlt => compact_of_lt hα hα' hM hlt hq⟩, fun hgt => ?_,
    fun heq => ?_⟩
  · -- compact convergence forces `m α < 1`: otherwise `|r_n(−1)|` stays away from zero
    by_contra hge
    rw [not_lt] at hge
    have hp0 : 0 ≤ p := by rw [hp]; linarith
    have hpos : (0 : ℝ) < α ^ (s + 1) / (2 * s.factorial) := by positivity
    have hlow2 : ∀ᶠ n in atTop, α ^ (s + 1) / (2 * s.factorial) / 2 ≤
        ‖(residual (onePow (s + 1)) (q n)).eval (-1)‖ := by
      filter_upwards [hlow] with n hn
      refine le_trans ?_ hn
      rw [hlead]
      have h1 : (1 : ℝ) ≤ ((n + (s + 1) : ℕ) : ℝ) ^ p :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n + (s + 1))) hp0
      calc α ^ (s + 1) / (2 * s.factorial) / 2
          = α ^ (s + 1) * 1 / (2 * s.factorial) / 2 := by ring
        _ ≤ α ^ (s + 1) * ((n + (s + 1) : ℕ) : ℝ) ^ p / (2 * s.factorial) / 2 := by gcongr
    have hmem : ∀ z ∈ ({-1} : Set ℂ), ‖z‖ ≤ 1 ∧ (onePow (s + 1)).eval z ≠ 0 := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨by simp, ?_⟩
      rw [onePow, eval_pow, eval_sub, eval_one, eval_X]
      exact pow_ne_zero _ (by norm_num)
    have h0 := (hcc {-1} isCompact_singleton hmem).tendsto_at (Set.mem_singleton (-1))
    have h0n : Tendsto (fun n => ‖(residual (onePow (s + 1)) (q n)).eval (-1)‖) atTop (𝓝 0) := by
      simpa using h0.norm
    obtain ⟨n, h1, h2⟩ := (hlow2.and (h0n.eventually (gt_mem_nhds (half_pos hpos)))).exists
    linarith
  · -- `m α > 1`: `|r_n(−1)| ≥ |lead_N| / 2 → ∞`
    have hp0 : 0 < p := by rw [hp]; linarith
    have hinf : Tendsto (fun n : ℕ => |endpointLead (s + 1) α (n + (s + 1))| / 2) atTop atTop := by
      simp only [hlead]
      have := ((tendsto_natCast_rpow hp0).comp ht).const_mul_atTop
        (show 0 < α ^ (s + 1) / (2 * s.factorial) / 2 by positivity)
      refine this.congr fun n => ?_
      rw [Function.comp_apply]
      ring
    exact tendsto_atTop_mono' atTop hlow hinf
  · -- `m α = 1`: `lead_N` is the constant `(−1)^s α^m / (2 s!)`
    have hp0 : p = 0 := by rw [hp]; linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (-1) ^ s * α ^ (s + 1) / (2 * (s.factorial : ℝ)) := ⟨_, rfl⟩
    have hlc : ∀ N : ℕ, endpointLead (s + 1) α N = c := fun N => by
      rw [endpointLead, Nat.add_sub_cancel, ← hp, hp0, Real.rpow_zero, mul_one, hc]
    simp only [hlc] at hD
    have h0 : Tendsto (fun n => (-1 : ℂ) ^ (n + (s + 1)) *
        (residual (onePow (s + 1)) (q n)).eval (-1) - (c : ℂ)) atTop (𝓝 0) :=
      (isLittleO_one_iff ℝ).mp (hD.trans_isBigO (isBigO_const_one ℝ c atTop))
    have h1 := (tendsto_sub_nhds_zero_iff.mp h0).norm
    have hcn : ‖(c : ℂ)‖ = α ^ (s + 1) / (2 * ((s + 1 - 1).factorial : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, hc, Nat.add_sub_cancel, mul_div_assoc, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    rw [hcn] at h1
    exact h1.congr fun n => (hnorm n).symm

end OptimalApproximantsOq6MultipleZeros.ThmBProof
