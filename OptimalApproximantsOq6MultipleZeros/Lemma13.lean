/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OptimalApproximantsOq6MultipleZeros.Defs
import OptimalApproximantsOq6MultipleZeros.SupportingLemmas
import OptimalApproximantsOq6MultipleZeros.Lemma11
import OptimalApproximantsOq6MultipleZeros.Lemma12
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! Lemma 13 (exterior zeros) of Draft 3: the clause `ρ < 1`, part (1), the decomposition of
the Gram space into a circle part and an exterior part, and the full lemma from the
conclusions of Lemmas 11 and 12 (`lemma13_of_blocks`). -/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

namespace Lemma13Proof

/-! ### The clause `ρ < 1` -/

theorem exteriorRho_lt_one (f : Poly) (h : (exteriorZeros f).Nonempty) : exteriorRho f < 1 := by
  obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup (exteriorZeros f) h fun z => ‖z‖₊⁻¹
  have h1 : 1 < ‖z‖ := (Finset.mem_filter.1 hz).2
  rw [exteriorRho, hsup, NNReal.coe_inv, coe_nnnorm]
  exact inv_lt_one_of_one_lt₀ h1

/-! ### Real-number helpers -/

private theorem le_sqrt_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt h

private theorem sqrt_mul_le {S K v y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) (hv : 0 ≤ v) (hS : 0 ≤ S)
    (h : S * v ^ 2 ≤ K * y ^ 2) : Real.sqrt S * v ≤ Real.sqrt K * y := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hK]
  exact h

private theorem le_sqrt_mul {y K W g : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K) (hW : 0 ≤ W) (hg : 0 ≤ g)
    (h : y ^ 2 ≤ K * (W * g ^ 2)) : y ≤ Real.sqrt K * Real.sqrt W * g := by
  refine (pow_le_pow_iff_left₀ hy (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hW, mul_assoc]
  exact h

private theorem norm_le_two {x y z R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsq : z ^ 2 = x ^ 2 + y ^ 2 + 2 * R) (hR : |R| ≤ 1 / 2 * (x * y)) :
    x ≤ 2 * z ∧ y ≤ 2 * z := by
  have h1 : -(1 / 2 * (x * y)) ≤ R := (abs_le.1 hR).1
  constructor
  · refine (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (x - 2 * y), sq_nonneg x]
  · refine (pow_le_pow_iff_left₀ hy (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]

private theorem alg_inner {W L σ g x y A D Pn C₁ kkm kk0 kkm1 T n p p1 p2 : ℝ}
    (hW : 0 ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hk0 : 0 ≤ kk0) (hk1 : 0 ≤ kkm1)
    (hn : 0 ≤ n) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (ha : W * g ^ 2 ≤ A * y ^ 2) (hb : W * L * σ ^ 2 ≤ D ^ 2 * x ^ 2)
    (h1 : p1 ≤ (Pn * C₁ * σ) * (W * (D ^ 2 * g) * kkm)) (h2 : p2 ^ 2 ≤ x ^ 2 * T)
    (hT : (n + 1) * T ≤ W * (D ^ 2 * g ^ 2 * kk0) * kkm1) (hp : p ≤ p1 + p2)
    (hnL : n ≤ 2 * L) :
    Real.sqrt n * p ≤ (Real.sqrt (2 * (Pn * C₁ * (D ^ 2 * kkm)) ^ 2 * D ^ 2 * A) +
      Real.sqrt (D ^ 2 * kk0 * kkm1 * A)) * (x * y) := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hWg : 0 ≤ W * g ^ 2 := mul_nonneg hW (sq_nonneg _)
  have s1 : n * p1 ^ 2 ≤ (2 * (Pn * C₁ * (D ^ 2 * kkm)) ^ 2 * D ^ 2 * A) * (x * y) ^ 2 := by
    have h1' : p1 ^ 2 ≤ ((Pn * C₁ * σ) * (W * (D ^ 2 * g) * kkm)) ^ 2 :=
      pow_le_pow_left₀ hp1 h1 2
    have h3 : (W * L * σ ^ 2) * (W * g ^ 2) ≤ (D ^ 2 * x ^ 2) * (A * y ^ 2) :=
      mul_le_mul hb ha hWg (by positivity)
    calc n * p1 ^ 2 ≤ (2 * L) * ((Pn * C₁ * σ) * (W * (D ^ 2 * g) * kkm)) ^ 2 :=
          mul_le_mul hnL h1' (sq_nonneg _) (hn.trans hnL)
      _ = 2 * (Pn * C₁ * (D ^ 2 * kkm)) ^ 2 * ((W * L * σ ^ 2) * (W * g ^ 2)) := by ring
      _ ≤ 2 * (Pn * C₁ * (D ^ 2 * kkm)) ^ 2 * ((D ^ 2 * x ^ 2) * (A * y ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have s2 : n * p2 ^ 2 ≤ (D ^ 2 * kk0 * kkm1 * A) * (x * y) ^ 2 := by
    calc n * p2 ^ 2 ≤ (n + 1) * (x ^ 2 * T) :=
          mul_le_mul (by linarith) h2 (sq_nonneg _) (by linarith)
      _ = x ^ 2 * ((n + 1) * T) := by ring
      _ ≤ x ^ 2 * (W * (D ^ 2 * g ^ 2 * kk0) * kkm1) :=
          mul_le_mul_of_nonneg_left hT (sq_nonneg _)
      _ = (x ^ 2 * (D ^ 2 * kk0 * kkm1)) * (W * g ^ 2) := by ring
      _ ≤ (x ^ 2 * (D ^ 2 * kk0 * kkm1)) * (A * y ^ 2) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  have t1 := sqrt_mul_le (by positivity) hxy hp1 hn s1
  have t2 := sqrt_mul_le (by positivity) hxy hp2 hn s2
  calc Real.sqrt n * p ≤ Real.sqrt n * (p1 + p2) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ = Real.sqrt n * p1 + Real.sqrt n * p2 := by ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add t1 t2

/-! ### The exterior part in the variable `t = N - k` and its envelope -/

/-- `e(N - t) = Σ_{λ,h} γ_{λh} t^h conj(λ)^{-t}`, which does not depend on `N`. -/
private noncomputable def ext (f : Poly) (γ : ℂ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z),
    γ z h * (t : ℂ) ^ h * (starRingEnd ℂ z)⁻¹ ^ t

private theorem exteriorPart_apply (f : Poly) (N : ℕ) (γ : ℂ → ℕ → ℂ) (k : Fin (N + 1)) :
    exteriorPart f N γ k = ext f γ (N - k.val) := rfl

private theorem ext_add (f : Poly) (γ₁ γ₂ : ℂ → ℕ → ℂ) (t : ℕ) :
    ext f (fun z h => γ₁ z h + γ₂ z h) t = ext f γ₁ t + ext f γ₂ t := by
  simp only [ext, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => by ring

private theorem ext_smul (f : Poly) (c : ℂ) (γ : ℂ → ℕ → ℂ) (t : ℕ) :
    ext f (fun z h => c * γ z h) t = c * ext f γ t := by
  simp only [ext, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => by ring

/-- The envelope `Σ_{λ,h} t^h |λ|^{-t}` of the exterior part. -/
private noncomputable def env (f : Poly) (t : ℕ) : ℝ :=
  ∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z), (t : ℝ) ^ h * ‖z‖⁻¹ ^ t

private theorem env_nonneg (f : Poly) (t : ℕ) : 0 ≤ env f t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem gammaNorm_nonneg (f : Poly) (γ : ℂ → ℕ → ℂ) : 0 ≤ gammaNorm f γ :=
  Real.sqrt_nonneg _

private theorem gammaNorm_sq (f : Poly) (γ : ℂ → ℕ → ℂ) :
    gammaNorm f γ ^ 2 = ∑ z ∈ exteriorZeros f,
      ∑ h ∈ Finset.range (f.rootMultiplicity z), ‖γ z h‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm_coord_le (f : Poly) (γ : ℂ → ℕ → ℂ) {z : ℂ} (hz : z ∈ exteriorZeros f)
    {h : ℕ} (hh : h ∈ Finset.range (f.rootMultiplicity z)) : ‖γ z h‖ ≤ gammaNorm f γ := by
  refine le_sqrt_of_sq_le (norm_nonneg _) ?_
  calc ‖γ z h‖ ^ 2 ≤ ∑ h' ∈ Finset.range (f.rootMultiplicity z), ‖γ z h'‖ ^ 2 :=
        Finset.single_le_sum (f := fun h' => ‖γ z h'‖ ^ 2) (fun _ _ => sq_nonneg _) hh
    _ ≤ _ := Finset.single_le_sum
        (f := fun z' => ∑ h' ∈ Finset.range (f.rootMultiplicity z'), ‖γ z' h'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hz

private theorem norm_ext_le (f : Poly) (γ : ℂ → ℕ → ℂ) (t : ℕ) :
    ‖ext f γ t‖ ≤ gammaNorm f γ * env f t := by
  unfold ext env
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_conj,
    Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_coord_le f γ hz hh) (by positivity)

private theorem summable_shift_pow (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun t : ℕ => ((t : ℝ) + 1) ^ k * r ^ t) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
  have h1 := ((summable_nat_add_iff 1).2 h).mul_left r⁻¹
  refine h1.congr fun t => ?_
  rw [pow_succ]
  push_cast
  field_simp

private theorem summable_env (f : Poly) (j : ℕ) :
    Summable (fun t : ℕ => (2 * (t : ℝ) + 2) ^ j * env f t) := by
  simp only [env, Finset.mul_sum]
  refine summable_sum fun z hz => summable_sum fun h _ => ?_
  have h1 : 1 < ‖z‖ := (Finset.mem_filter.1 hz).2
  have hr0 : 0 < ‖z‖⁻¹ := by positivity
  have hr1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_)
    ((summable_shift_pow (j + h) hr0 hr1).mul_left (2 ^ j))
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc (2 * (t : ℝ) + 2) ^ j * ((t : ℝ) ^ h * ‖z‖⁻¹ ^ t)
      = 2 ^ j * (((t : ℝ) + 1) ^ j * (t : ℝ) ^ h * ‖z‖⁻¹ ^ t) := by
        rw [show 2 * (t : ℝ) + 2 = 2 * ((t : ℝ) + 1) by ring, mul_pow]; ring
    _ ≤ 2 ^ j * (((t : ℝ) + 1) ^ (j + h) * ‖z‖⁻¹ ^ t) := by
        rw [pow_add]
        gcongr
        linarith

/-- `Σ_t (2t + 2)^j env(t)`. -/
private noncomputable def kk (f : Poly) (j : ℕ) : ℝ :=
  ∑' t : ℕ, (2 * (t : ℝ) + 2) ^ j * env f t

private theorem kk_nonneg (f : Poly) (j : ℕ) : 0 ≤ kk f j :=
  tsum_nonneg fun t => mul_nonneg (by positivity) (env_nonneg f t)

private theorem sum_le_kk (f : Poly) (j : ℕ) (s : Finset ℕ) :
    ∑ t ∈ s, (2 * (t : ℝ) + 2) ^ j * env f t ≤ kk f j :=
  (summable_env f j).sum_le_tsum s fun t _ => mul_nonneg (by positivity) (env_nonneg f t)

private theorem term_le_kk (f : Poly) (j : ℕ) (t : ℕ) :
    (2 * (t : ℝ) + 2) ^ j * env f t ≤ kk f j := by
  simpa using sum_le_kk f j {t}

private theorem env_le_kk (f : Poly) (t : ℕ) : env f t ≤ kk f 0 := by
  simpa using term_le_kk f 0 t

private theorem norm_ext_sq_le (f : Poly) (γ : ℂ → ℕ → ℂ) (t : ℕ) :
    ‖ext f γ t‖ ^ 2 ≤ gammaNorm f γ ^ 2 * (kk f 0 * env f t) := by
  have hen := env_nonneg f t
  have hek := env_le_kk f t
  calc ‖ext f γ t‖ ^ 2 ≤ (gammaNorm f γ * env f t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_ext_le f γ t) 2
    _ = gammaNorm f γ ^ 2 * (env f t * env f t) := by ring
    _ ≤ gammaNorm f γ ^ 2 * (kk f 0 * env f t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hek hen) (sq_nonneg _)

/-! ### The weights -/

private theorem recip_pos {ω : Weight} (hω : NormalizedPositive ω) (k : ℕ) :
    0 < recipWeight ω k := inv_pos.2 (hω.2 k)

/-- `W_{N-t} ≤ W_N C² (2t + 2)^m` for every `t ≤ N`. -/
private theorem weight_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {m : ℕ} (hm : 2 * Real.logb 2 C ≤ m) {N t : ℕ} (ht : t ≤ N) :
    recipWeight ω (N - t) ≤ recipWeight ω N * (C ^ 2 * (2 * (t : ℝ) + 2) ^ m) := by
  obtain ⟨-, h2, h3⟩ := lemma9_polynomial_growth ω hω C hC
  have hWN := recip_pos hω N
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hone : (1 : ℝ) ≤ (2 * (t : ℝ) + 2) ^ m := one_le_pow₀ (by linarith)
  suffices h : recipWeight ω (N - t) / recipWeight ω N ≤ C ^ 2 * (2 * (t : ℝ) + 2) ^ m by
    rw [div_le_iff₀ hWN] at h
    exact h.trans_eq (mul_comm _ _)
  by_cases hk : N / 2 < N - t
  · refine (h3 N (N - t) hk (Nat.sub_le N t)).2.trans ?_
    exact le_mul_of_one_le_right (sq_nonneg C) hone
  · refine (h2 N (N - t) (Nat.sub_le N t)).1.trans ?_
    have hNt : (N : ℝ) + 1 ≤ 2 * (t : ℝ) + 2 := by
      have : N + 1 ≤ 2 * t + 2 := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h4 : ((N : ℝ) + 1) ^ (2 * Real.logb 2 C) ≤ ((N : ℝ) + 1) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hm
    have h5 : ((N : ℝ) + 1) ^ m ≤ (2 * (t : ℝ) + 2) ^ m :=
      pow_le_pow_left₀ (by linarith) hNt m
    exact mul_le_mul_of_nonneg_left (h4.trans h5) (sq_nonneg C)

/-- `W_N ≤ C² W_k` on the terminal block. -/
private theorem weight_ge {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {N k : ℕ} (hk : N / 2 < k) (hkN : k ≤ N) :
    recipWeight ω N ≤ C ^ 2 * recipWeight ω k := by
  obtain ⟨-, -, h3⟩ := lemma9_polynomial_growth ω hω C hC
  have hWN := recip_pos hω N
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC.1
  have h := (h3 N k hk hkN).1
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hWN] at h
  linarith

private theorem sum_fin_reflect (N : ℕ) (A : ℕ → ℕ → ℝ) :
    ∑ k : Fin (N + 1), A k.val (N - k.val) = ∑ t ∈ Finset.range (N + 1), A (N - t) t := by
  have h1 : ∑ k : Fin (N + 1), A k.val (N - k.val) =
      ∑ k ∈ Finset.range (N + 1), A k (N - k) :=
    Fin.sum_univ_eq_sum_range (fun k => A k (N - k)) (N + 1)
  have h2 : ∑ t ∈ Finset.range (N + 1), A (N + 1 - 1 - t) (N - (N + 1 - 1 - t)) =
      ∑ k ∈ Finset.range (N + 1), A k (N - k) :=
    Finset.sum_range_reflect (fun k => A k (N - k)) (N + 1)
  rw [h1, ← h2]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ht']

private theorem gramNorm_nonneg (ω : Weight) (N : ℕ) (a : Fin (N + 1) → ℂ) :
    0 ≤ gramNorm ω N a := Real.sqrt_nonneg _

private theorem gramNorm_sq {ω : Weight} (hω : NormalizedPositive ω) (N : ℕ)
    (a : Fin (N + 1) → ℂ) :
    gramNorm ω N a ^ 2 = ∑ k : Fin (N + 1), recipWeight ω k.val * ‖a k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (recip_pos hω _).le (sq_nonneg _))

/-! ### Upper bounds of part (1) -/

private theorem term_sq_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {m : ℕ} (hm : 2 * Real.logb 2 C ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) {N t : ℕ} (ht : t ≤ N) :
    recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2 ≤
      recipWeight ω N * (C ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
        ((2 * (t : ℝ) + 2) ^ m * env f t) := by
  have hWN := (recip_pos hω N).le
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2
      ≤ (recipWeight ω N * (C ^ 2 * (2 * (t : ℝ) + 2) ^ m)) *
          (gammaNorm f γ ^ 2 * (kk f 0 * env f t)) :=
        mul_le_mul (weight_le hω hC hm ht) (norm_ext_sq_le f γ t) (sq_nonneg _)
          (mul_nonneg hWN (by positivity))
    _ = _ := by ring

private theorem term_abs_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {m : ℕ} (hm : 2 * Real.logb 2 C ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) {N t : ℕ} (ht : t ≤ N) :
    recipWeight ω (N - t) * ‖ext f γ t‖ ≤
      recipWeight ω N * (C ^ 2 * gammaNorm f γ) * ((2 * (t : ℝ) + 2) ^ m * env f t) := by
  have hWN := (recip_pos hω N).le
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc recipWeight ω (N - t) * ‖ext f γ t‖
      ≤ (recipWeight ω N * (C ^ 2 * (2 * (t : ℝ) + 2) ^ m)) * (gammaNorm f γ * env f t) :=
        mul_le_mul (weight_le hω hC hm ht) (norm_ext_le f γ t) (norm_nonneg _)
          (mul_nonneg hWN (by positivity))
    _ = _ := by ring

private theorem ext_sq_sum_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {m : ℕ} (hm : 2 * Real.logb 2 C ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) (N : ℕ) :
    gramNorm ω N (exteriorPart f N γ) ^ 2 ≤
      recipWeight ω N * (C ^ 2 * gammaNorm f γ ^ 2 * kk f 0) * kk f m := by
  have hWN := (recip_pos hω N).le
  have hk0 := kk_nonneg f 0
  rw [gramNorm_sq hω]
  calc ∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2
      = ∑ t ∈ Finset.range (N + 1), recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2 :=
        sum_fin_reflect N fun k t => recipWeight ω k * ‖ext f γ t‖ ^ 2
    _ ≤ ∑ t ∈ Finset.range (N + 1), recipWeight ω N * (C ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
          ((2 * (t : ℝ) + 2) ^ m * env f t) :=
        Finset.sum_le_sum fun t ht =>
          term_sq_le hω hC hm f γ (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    _ = recipWeight ω N * (C ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
          ∑ t ∈ Finset.range (N + 1), (2 * (t : ℝ) + 2) ^ m * env f t := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_kk f m _) (by positivity)

private theorem ext_abs_sum_le {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) {m : ℕ} (hm : 2 * Real.logb 2 C ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) (N : ℕ) :
    ∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖ ≤
      recipWeight ω N * (C ^ 2 * gammaNorm f γ) * kk f m := by
  have hWN := (recip_pos hω N).le
  have hg := gammaNorm_nonneg f γ
  calc ∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖
      = ∑ t ∈ Finset.range (N + 1), recipWeight ω (N - t) * ‖ext f γ t‖ :=
        sum_fin_reflect N fun k t => recipWeight ω k * ‖ext f γ t‖
    _ ≤ ∑ t ∈ Finset.range (N + 1), recipWeight ω N * (C ^ 2 * gammaNorm f γ) *
          ((2 * (t : ℝ) + 2) ^ m * env f t) :=
        Finset.sum_le_sum fun t ht =>
          term_abs_le hω hC hm f γ (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    _ = recipWeight ω N * (C ^ 2 * gammaNorm f γ) *
          ∑ t ∈ Finset.range (N + 1), (2 * (t : ℝ) + 2) ^ m * env f t := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_kk f m _) (by positivity)

/-! ### Polynomial-exponential sequences are independent

These are `Lemma7Proof.expPoly` and `Lemma7Proof.expPoly_eq_zero` of `SupportingLemmas.lean`
with their helpers, copied because the body of `Lemma7Proof.expPoly` is not exposed to
importing modules. -/

/-- `k ↦ Σ_{z ∈ s} z ^ k P_z(k)`. -/
private noncomputable def expPoly (s : Finset ℂ) (P : ℂ → Poly) (k : ℕ) : ℂ :=
  ∑ z ∈ s, z ^ k * (P z).eval (k : ℂ)

/-- The polynomials after one application of `S - μ`. -/
private noncomputable def diffStep (μ : ℂ) (P : ℂ → Poly) (z : ℂ) : Poly :=
  C z * (P z).comp (X + C 1) - C μ * P z

private theorem expPoly_diffStep (s : Finset ℂ) (P : ℂ → Poly) (μ : ℂ) (k : ℕ) :
    expPoly s (diffStep μ P) k = expPoly s P (k + 1) - μ * expPoly s P k := by
  unfold expPoly diffStep
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one]
  ring

private theorem coeff_comp_natDegree (Q : Poly) :
    (Q.comp (X + C 1)).coeff Q.natDegree = Q.leadingCoeff := by
  have h1 : (X + C (1 : ℂ)).natDegree = 1 := natDegree_X_add_C 1
  have hdeg : (Q.comp (X + C 1)).natDegree = Q.natDegree := by
    rw [natDegree_comp, h1, mul_one]
  have := leadingCoeff_comp (p := Q) (q := X + C 1) (by rw [h1]; exact one_ne_zero)
  rw [leadingCoeff_X_add_C, one_pow, mul_one] at this
  rw [← this, leadingCoeff, hdeg]

private theorem diffStep_ne_zero {μ z : ℂ} {P : ℂ → Poly} (hz : z ≠ μ) (hP : P z ≠ 0) :
    diffStep μ P z ≠ 0 := by
  intro h0
  have h := congrArg (fun p => p.coeff (P z).natDegree) h0
  simp only [diffStep, coeff_sub, coeff_C_mul, coeff_comp_natDegree, coeff_zero] at h
  have h' : (z - μ) * (P z).leadingCoeff = 0 := by rw [sub_mul]; exact h
  rcases mul_eq_zero.1 h' with h2 | h2
  · exact hz (sub_eq_zero.1 h2)
  · exact hP (leadingCoeff_eq_zero.1 h2)

private theorem diffStep_self {μ : ℂ} {P : ℂ → Poly} {n : ℕ} (hP : P μ ≠ 0)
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

private theorem expPoly_insert_of_zero {μ : ℂ} {s : Finset ℂ} (hμ : μ ∉ s) {P : ℂ → Poly}
    (hPμ : P μ = 0) (k : ℕ) : expPoly (insert μ s) P k = expPoly s P k := by
  rw [expPoly, Finset.sum_insert hμ, hPμ, eval_zero, mul_zero, zero_add, expPoly]

/-- If `Σ_{z ∈ s} z ^ k P_z(k) = 0` for every `k` (distinct nonzero `z`), every `P_z = 0`. -/
private theorem expPoly_eq_zero (s : Finset ℂ) : ∀ P : ℂ → Poly, (∀ z ∈ s, z ≠ 0) →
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

/-! ### The lower bound of part (1): a fixed window determines `γ` -/

/-- `v_λ = conj(λ)⁻¹`. -/
private noncomputable def vv (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

private theorem vv_vv (z : ℂ) : vv (vv z) = z := by simp [vv]

private theorem vv_injective : Function.Injective vv := fun a b h => by
  rw [← vv_vv a, h, vv_vv]

/-- A polynomial whose recurrence the exterior modes `t ↦ t^h v_λ^t` solve. -/
private noncomputable def gpoly (f : Poly) : Poly :=
  ∏ z ∈ exteriorZeros f, (X - C (vv z)) ^ f.rootMultiplicity z

private theorem gpoly_ne_zero (f : Poly) : gpoly f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)

private theorem rec_ext (f : Poly) (γ : ℂ → ℕ → ℂ) (j : ℕ) :
    Lemma7Proof.rec (gpoly f) (ext f γ) j = 0 := by
  have hq : X ^ j * gpoly f ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (gpoly_ne_zero f)
  have hdeg : (X ^ j * gpoly f).natDegree = j + (gpoly f).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (gpoly_ne_zero f), natDegree_X_pow]
  rw [← Lemma7Proof.sum_coeff_X_pow_mul (gpoly f) (ext f γ) (le_refl (j + (gpoly f).natDegree))]
  unfold ext
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h hh => ?_
  have hm : h < (X ^ j * gpoly f).rootMultiplicity (vv z) :=
    lt_of_lt_of_le (Finset.mem_range.1 hh) ((le_rootMultiplicity_iff hq).2
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hz) _))
  have h0 := Lemma7Proof.sum_coeff_mul_pow_eq_zero hm
  rw [hdeg] at h0
  calc ∑ i ∈ Finset.range (j + (gpoly f).natDegree + 1),
        (X ^ j * gpoly f).coeff i * (γ z h * (i : ℂ) ^ h * (starRingEnd ℂ z)⁻¹ ^ i)
      = γ z h * ∑ i ∈ Finset.range (j + (gpoly f).natDegree + 1),
          (X ^ j * gpoly f).coeff i * vv z ^ i * (i : ℂ) ^ h := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [vv]; ring
    _ = 0 := by rw [h0, mul_zero]

private theorem ext_eq_zero_all {f : Poly} {γ : ℂ → ℕ → ℂ}
    (h0 : ∀ t < (gpoly f).natDegree, ext f γ t = 0) (t : ℕ) : ext f γ t = 0 :=
  Lemma7Proof.eq_zero_of_rec (gpoly_ne_zero f) (K := t) (fun j _ => rec_ext f γ j) h0 t le_rfl

private noncomputable def gpol (f : Poly) (γ : ℂ → ℕ → ℂ) (w : ℂ) : Poly :=
  ∑ h ∈ Finset.range (f.rootMultiplicity (vv w)), C (γ (vv w) h) * X ^ h

private theorem ext_eq_expPoly (f : Poly) (γ : ℂ → ℕ → ℂ) (t : ℕ) :
    ext f γ t = expPoly ((exteriorZeros f).image vv) (gpol f γ) t := by
  unfold expPoly ext
  rw [Finset.sum_image fun a _ b _ h => vv_injective h]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [gpol, vv_vv, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by simp only [vv]; ring

private theorem coord_eq_zero {f : Poly} {γ : ℂ → ℕ → ℂ}
    (h0 : ∀ t < (gpoly f).natDegree, ext f γ t = 0) {z : ℂ} (hz : z ∈ exteriorZeros f)
    {h : ℕ} (hh : h < f.rootMultiplicity z) : γ z h = 0 := by
  have hnz : ∀ w ∈ (exteriorZeros f).image vv, w ≠ 0 := by
    intro w hw
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hw
    have h1 : 1 < ‖z'‖ := (Finset.mem_filter.1 hz').2
    intro hv
    have hz0 : z' = 0 := by rw [← vv_vv z', hv]; simp [vv]
    rw [hz0, norm_zero] at h1
    linarith
  have hP := expPoly_eq_zero _ (gpol f γ) hnz
    (fun k => by rw [← ext_eq_expPoly]; exact ext_eq_zero_all h0 k) (vv z)
    (Finset.mem_image_of_mem _ hz)
  have hc := congrArg (fun p => p.coeff h) hP
  simp only [gpol, vv_vv, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Finset.sum_ite_eq,
    Finset.mem_range, hh, ↓reduceIte] at hc
  exact hc

/-- The index set `{(λ, h) : |λ| > 1, h < m_λ}`. -/
private noncomputable def jdx (f : Poly) : Finset (Σ _ : ℂ, ℕ) :=
  (exteriorZeros f).sigma fun z => Finset.range (f.rootMultiplicity z)

private noncomputable def cext (f : Poly) (c : ↥(jdx f) → ℂ) (z : ℂ) (h : ℕ) : ℂ :=
  if hy : (⟨z, h⟩ : Σ _ : ℂ, ℕ) ∈ jdx f then c ⟨⟨z, h⟩, hy⟩ else 0

/-- The window map `γ ↦ (e(N - t))_{t < D'}`. -/
private noncomputable def winMap (f : Poly) :
    (↥(jdx f) → ℂ) →ₗ[ℂ] (Fin (gpoly f).natDegree → ℂ) where
  toFun c i := ext f (cext f c) i.val
  map_add' a b := by
    funext i
    have hab : cext f (a + b) = fun z h => cext f a z h + cext f b z h := by
      funext z h
      simp only [cext, Pi.add_apply]
      split_ifs <;> simp
    simp only [hab, ext_add, Pi.add_apply]
  map_smul' t a := by
    funext i
    have hta : cext f (t • a) = fun z h => t * cext f a z h := by
      funext z h
      simp only [cext, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    simp only [hta, ext_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private theorem winMap_apply (f : Poly) (c : ↥(jdx f) → ℂ) (i : Fin (gpoly f).natDegree) :
    winMap f c i = ext f (cext f c) i.val := rfl

private theorem winMap_ker (f : Poly) : LinearMap.ker (winMap f) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have h0 : ∀ t < (gpoly f).natDegree, ext f (cext f c) t = 0 := fun t ht => by
    rw [← winMap_apply f c ⟨t, ht⟩, hc]
    rfl
  funext x
  have hx := Finset.mem_sigma.1 x.2
  have hz := coord_eq_zero h0 hx.1 (Finset.mem_range.1 hx.2)
  simp only [cext, Sigma.eta, x.2, ↓reduceDIte] at hz
  simpa using hz

private theorem exists_window_bound (f : Poly) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ : ℂ → ℕ → ℂ, gammaNorm f γ ^ 2 ≤
      B * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := (winMap f).exists_antilipschitzWith (winMap_ker f)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hM : (0 : ℝ) ≤ ∑ z ∈ exteriorZeros f, (f.rootMultiplicity z : ℝ) :=
    Finset.sum_nonneg fun z _ => Nat.cast_nonneg _
  refine ⟨((∑ z ∈ exteriorZeros f, (f.rootMultiplicity z : ℝ)) + 1) * (K : ℝ) ^ 2,
    by positivity, fun γ => ?_⟩
  have hR0 : 0 ≤ ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hext : ∀ t, ext f (cext f fun x : ↥(jdx f) => γ x.1.1 x.1.2) t = ext f γ t := by
    intro t
    unfold ext
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun h hh => ?_
    have hmem : (⟨z, h⟩ : Σ _ : ℂ, ℕ) ∈ jdx f := Finset.mem_sigma.2 ⟨hz, hh⟩
    simp only [cext, hmem, ↓reduceDIte]
  have hT : ‖winMap f fun x : ↥(jdx f) => γ x.1.1 x.1.2‖ ≤
      Real.sqrt (∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [winMap_apply, hext]
    refine le_sqrt_of_sq_le (norm_nonneg _) ?_
    exact Finset.single_le_sum (f := fun t => ‖ext f γ t‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 i.2)
  have hcoord : ∀ z ∈ exteriorZeros f, ∀ h ∈ Finset.range (f.rootMultiplicity z),
      ‖γ z h‖ ^ 2 ≤ (K : ℝ) ^ 2 *
        ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2 := by
    intro z hz h hh
    have hmem : (⟨z, h⟩ : Σ _ : ℂ, ℕ) ∈ jdx f := Finset.mem_sigma.2 ⟨hz, hh⟩
    have h1 : ‖γ z h‖ ≤ ‖fun x : ↥(jdx f) => γ x.1.1 x.1.2‖ :=
      norm_le_pi_norm (fun x : ↥(jdx f) => γ x.1.1 x.1.2) ⟨⟨z, h⟩, hmem⟩
    have h2 : ‖fun x : ↥(jdx f) => γ x.1.1 x.1.2‖ ≤
        K * ‖winMap f fun x : ↥(jdx f) => γ x.1.1 x.1.2‖ := by
      have h := hK.le_mul_dist (fun x : ↥(jdx f) => γ x.1.1 x.1.2) 0
      rwa [dist_zero_right, map_zero, dist_zero_right] at h
    have h3 : ‖γ z h‖ ≤ K * Real.sqrt
        (∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hT hK'.le))
    calc ‖γ z h‖ ^ 2 ≤ (K * Real.sqrt
          (∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hR0]
  rw [gammaNorm_sq]
  calc ∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z), ‖γ z h‖ ^ 2
      ≤ ∑ z ∈ exteriorZeros f, ∑ _h ∈ Finset.range (f.rootMultiplicity z), (K : ℝ) ^ 2 *
          ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2 :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun h hh => hcoord z hz h hh
    _ = (∑ z ∈ exteriorZeros f, (f.rootMultiplicity z : ℝ)) * ((K : ℝ) ^ 2 *
          ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ ((∑ z ∈ exteriorZeros f, (f.rootMultiplicity z : ℝ)) + 1) * ((K : ℝ) ^ 2 *
          ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

private theorem lower_sq {ω : Weight} (hω : NormalizedPositive ω) {C : ℝ}
    (hC : DoublingConst ω C) (f : Poly) {B : ℝ} (hB : 0 ≤ B)
    (hBw : ∀ γ : ℂ → ℕ → ℂ, gammaNorm f γ ^ 2 ≤
      B * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2)
    {N : ℕ} (hN : 2 * (gpoly f).natDegree ≤ N) (γ : ℂ → ℕ → ℂ) :
    recipWeight ω N * gammaNorm f γ ^ 2 ≤
      B * C ^ 2 * gramNorm ω N (exteriorPart f N γ) ^ 2 := by
  rw [gramNorm_sq hω]
  have h1 : ∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2 =
      ∑ t ∈ Finset.range (N + 1), recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2 :=
    sum_fin_reflect N fun k t => recipWeight ω k * ‖ext f γ t‖ ^ 2
  rw [h1]
  have hsub : Finset.range (gpoly f).natDegree ⊆ Finset.range (N + 1) :=
    Finset.range_subset_range.2 (by omega)
  have h2 : recipWeight ω N * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2 ≤
      C ^ 2 * ∑ t ∈ Finset.range (N + 1), recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun t ht => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
        mul_nonneg (sq_nonneg C) (mul_nonneg (recip_pos hω _).le (sq_nonneg _)))
    have ht' := Finset.mem_range.1 ht
    have hw := weight_ge hω hC (N := N) (k := N - t) (by omega) (Nat.sub_le _ _)
    calc recipWeight ω N * ‖ext f γ t‖ ^ 2
        ≤ (C ^ 2 * recipWeight ω (N - t)) * ‖ext f γ t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring
  calc recipWeight ω N * gammaNorm f γ ^ 2
      ≤ recipWeight ω N * (B * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hBw γ) (recip_pos hω N).le
    _ = B * (recipWeight ω N * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2) := by
        ring
    _ ≤ B * (C ^ 2 * ∑ t ∈ Finset.range (N + 1), recipWeight ω (N - t) * ‖ext f γ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = _ := by ring

/-- Part (1) at one `N`, with explicit constants. -/
private theorem part1_at {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) {m : ℕ} (hm : 2 * Real.logb 2 D ≤ m) (f : Poly) {B : ℝ}
    (hB : 0 < B)
    (hBw : ∀ γ : ℂ → ℕ → ℂ, gammaNorm f γ ^ 2 ≤
      B * ∑ t ∈ Finset.range (gpoly f).natDegree, ‖ext f γ t‖ ^ 2)
    {N : ℕ} (hN : 2 * (gpoly f).natDegree ≤ N) (γ : ℂ → ℕ → ℂ) :
    (Real.sqrt (B * D ^ 2))⁻¹ * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ≤
        gramNorm ω N (exteriorPart f N γ) ∧
      gramNorm ω N (exteriorPart f N γ) ≤
        Real.sqrt (D ^ 2 * kk f 0 * kk f m) * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ∧
      (∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖) ≤
        D ^ 2 * kk f m * recipWeight ω N * gammaNorm f γ := by
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD.1
  have hA : 0 < B * D ^ 2 := by positivity
  have hW := recip_pos hω N
  have hg := gammaNorm_nonneg f γ
  have hk0 := kk_nonneg f 0
  have hkm := kk_nonneg f m
  have hy := gramNorm_nonneg ω N (exteriorPart f N γ)
  rw [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, inv_mul_le_iff₀ (Real.sqrt_pos.2 hA)]
    exact sqrt_mul_le hA.le hy hg hW.le (lower_sq hω hD f hB.le hBw hN γ)
  · exact le_sqrt_mul hy (by positivity) hW.le hg
      ((ext_sq_sum_le hω hD hm f γ N).trans_eq (by ring))
  · exact (ext_abs_sum_le hω hD hm f γ N).trans_eq (by ring)

/-- **Lemma 13, part (1).** -/
theorem lemma13_part1 (ω : Weight) (f : Poly) (hω : NormalizedPositive ω) (hd : Doubling ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ γ : ℂ → ℕ → ℂ,
      c * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ≤ gramNorm ω N (exteriorPart f N γ) ∧
      gramNorm ω N (exteriorPart f N γ) ≤
        C * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ∧
      (∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖) ≤
        C * recipWeight ω N * gammaNorm f γ := by
  obtain ⟨D, hD1, hD2⟩ := hd
  have hD : DoublingConst ω D := ⟨hD1, hD2⟩
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  obtain ⟨B, hB, hBw⟩ := exists_window_bound f
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * Real.logb 2 D ≤ m := ⟨⌈2 * Real.logb 2 D⌉₊, Nat.le_ceil _⟩
  have hk0 := kk_nonneg f 0
  have hkm := kk_nonneg f m
  have hs : 0 ≤ Real.sqrt (D ^ 2 * kk f 0 * kk f m) := Real.sqrt_nonneg _
  refine ⟨(Real.sqrt (B * D ^ 2))⁻¹, by positivity,
    Real.sqrt (D ^ 2 * kk f 0 * kk f m) + D ^ 2 * kk f m + 1, by positivity,
    2 * (gpoly f).natDegree, fun N hN γ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := part1_at hω hD hm f hB hBw hN γ
  have hW := recip_pos hω N
  have hg := gammaNorm_nonneg f γ
  have hWs : 0 ≤ recipWeight ω N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW.le _
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hWs) hg
    have := mul_nonneg (sq_nonneg D) hkm
    linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hW.le) hg
    linarith

/-! ### The decomposition `a = u + e` of the Gram space -/

private theorem circlePart_add (f : Poly) (p₁ p₂ : ℂ → Poly) (k : ℕ) :
    circlePart f (fun ζ => p₁ ζ + p₂ ζ) k = circlePart f p₁ k + circlePart f p₂ k := by
  simp only [circlePart, eval_add, mul_add, Finset.sum_add_distrib]

private theorem circlePart_smul (f : Poly) (c : ℂ) (p : ℂ → Poly) (k : ℕ) :
    circlePart f (fun ζ => c • p ζ) k = c * circlePart f p k := by
  simp only [circlePart, eval_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ζ _ => by ring

/-- Every element of the Gram space is a circle part plus an exterior part. -/
theorem exists_decomposition (f : Poly) (hf : f ≠ 0) (hi : NoInteriorZero f) (N : ℕ) :
    ∀ a ∈ gramSpace f N, ∃ pj : ℂ → Poly, ∃ γ : ℂ → ℕ → ℂ, CircleFamily f pj ∧
      a = restrictN N (circlePart f pj) + exteriorPart f N γ := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨z, h, hlt, rfl⟩ := ha
    have hroot : z ∈ zeroSet f :=
      Multiset.mem_toFinset.2 ((mem_roots hf).2 ((rootMultiplicity_pos hf).1 (by omega)))
    have hz1 : 1 ≤ ‖z‖ := by
      by_contra hlt1
      exact hi z (not_le.1 hlt1) ((mem_roots hf).1 (Multiset.mem_toFinset.1 hroot))
    rcases hz1.lt_or_eq with hgt | heq
    · have hze : z ∈ exteriorZeros f := Finset.mem_filter.2 ⟨hroot, hgt⟩
      refine ⟨fun _ => 0, fun w i => if w = z then (if i ≤ h then
        (starRingEnd ℂ z) ^ N * ((h.choose i : ℕ) : ℂ) * (N : ℂ) ^ (h - i) * (-1) ^ i else 0)
        else 0, fun ζ _ => ?_, ?_⟩
      · rw [degree_zero]
        exact WithBot.bot_lt_coe _
      · funext k
        have hk : k.val ≤ N := Nat.lt_succ_iff.1 k.2
        have hz0 : starRingEnd ℂ z ≠ 0 := by
          intro h0
          have hz0' : z = 0 := by simpa using h0
          rw [hz0', norm_zero] at hgt
          linarith
        have hkc : (k.val : ℂ) = -((N - k.val : ℕ) : ℂ) + (N : ℂ) := by
          rw [Nat.cast_sub hk]
          ring
        have hpw : (starRingEnd ℂ z) ^ k.val =
            (starRingEnd ℂ z) ^ N * (starRingEnd ℂ z)⁻¹ ^ (N - k.val) := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hz0), ← pow_add]
          congr 1
          omega
        have hsub : Finset.range (h + 1) ⊆ Finset.range (f.rootMultiplicity z) :=
          Finset.range_subset_range.2 hlt
        simp only [Pi.add_apply, restrictN, circlePart, eval_zero, mul_zero,
          Finset.sum_const_zero, zero_add, zeroMode, exteriorPart]
        rw [Finset.sum_eq_single z (fun w _ hw => by simp [hw]) (fun hz => absurd hze hz)]
        simp only [↓reduceIte]
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          have hi' : ¬ i ≤ h := by
            have := Finset.mem_range.not.1 hi
            omega
          simp only [hi', ↓reduceIte, zero_mul])]
        rw [hpw, hkc, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        simp only [hi', ↓reduceIte]
        rw [neg_pow]
        ring
    · have hzc : z ∈ circleZeros f := Finset.mem_filter.2 ⟨hroot, heq.symm⟩
      refine ⟨fun w => if w = z then X ^ h else 0, fun _ _ => 0, fun ζ _ => ?_, ?_⟩
      · beta_reduce
        split_ifs with hw
        · rw [degree_X_pow, hw]
          exact_mod_cast hlt
        · rw [degree_zero]
          exact WithBot.bot_lt_coe _
      · funext k
        simp only [Pi.add_apply, restrictN, circlePart, exteriorPart, zero_mul,
          Finset.sum_const_zero, add_zero, zeroMode]
        rw [Finset.sum_eq_single z (fun w _ hw => by simp [hw]) (fun hz => absurd hzc hz)]
        simp
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => 0, fun ζ _ => ?_, ?_⟩
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _
    · funext k
      simp [restrictN, circlePart, exteriorPart]
  | add a b _ _ iha ihb =>
    obtain ⟨p₁, γ₁, h₁, rfl⟩ := iha
    obtain ⟨p₂, γ₂, h₂, rfl⟩ := ihb
    refine ⟨fun ζ => p₁ ζ + p₂ ζ, fun z h => γ₁ z h + γ₂ z h, fun ζ hζ => ?_, ?_⟩
    · exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (h₁ ζ hζ) (h₂ ζ hζ))
    · funext k
      simp only [Pi.add_apply, restrictN, circlePart_add, exteriorPart_apply, ext_add]
      ring
  | smul t a _ iha =>
    obtain ⟨p, γ, h, rfl⟩ := iha
    refine ⟨fun ζ => t • p ζ, fun z h => t * γ z h, fun ζ hζ => ?_, ?_⟩
    · exact lt_of_le_of_lt (degree_smul_le _ _) (h ζ hζ)
    · funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictN, circlePart_smul,
        exteriorPart_apply, ext_smul]
      ring

/-! ### Part (2): the circle part and the exterior part are almost orthogonal -/

private theorem norm_circlePart_le {f : Poly} {pj : ℂ → Poly} {k : ℕ} {R : ℝ}
    (h : ∀ ζ ∈ circleZeros f, ‖(pj ζ).eval (k : ℂ)‖ ≤ R) :
    ‖circlePart f pj k‖ ≤ (circleZeros f).card * R := by
  unfold circlePart
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ζ hζ => ?_
  have h1 : ‖ζ‖ = 1 := (Finset.mem_filter.1 hζ).2
  rw [norm_mul, norm_pow, Complex.norm_conj, h1, one_pow, one_mul]
  exact h ζ hζ

private theorem gramNorm_restrict_sq {ω : Weight} (hω : NormalizedPositive ω) (N : ℕ)
    (w : ℕ → ℂ) : gramNorm ω N (restrictN N w) ^ 2 =
      ∑ k ∈ Finset.range (N + 1), recipWeight ω k * ‖w k‖ ^ 2 := by
  rw [gramNorm_sq hω]
  exact Fin.sum_univ_eq_sum_range (fun k => recipWeight ω k * ‖w k‖ ^ 2) (N + 1)

/-- `W_N L σ² ≤ D² ‖u‖²_W` on the terminal block `[⌊N/2⌋ + 1, N]` of length `L`. -/
private theorem block_rms_le {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    recipWeight ω N * ((N - N / 2 : ℕ) : ℝ) * blockRms w (N / 2 + 1) (N - N / 2) ^ 2 ≤
      D ^ 2 * gramNorm ω N (restrictN N w) ^ 2 := by
  have hL : 0 < N - N / 2 := by omega
  have hLr : (0 : ℝ) < ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast hL
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico (N / 2 + 1) (N / 2 + 1 + (N - N / 2)), ‖w k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : recipWeight ω N * ((N - N / 2 : ℕ) : ℝ) * (((N - N / 2 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico (N / 2 + 1) (N / 2 + 1 + (N - N / 2)), ‖w k‖ ^ 2) =
      recipWeight ω N * ∑ k ∈ Finset.Ico (N / 2 + 1) (N / 2 + 1 + (N - N / 2)), ‖w k‖ ^ 2 := by
    rw [mul_assoc, mul_inv_cancel_left₀ hLr.ne']
  have hsub : Finset.Ico (N / 2 + 1) (N / 2 + 1 + (N - N / 2)) ⊆ Finset.range (N + 1) := by
    intro k hk
    have := Finset.mem_Ico.1 hk
    exact Finset.mem_range.2 (by omega)
  rw [blockRms, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hLr.le) hsum0), e1,
    gramNorm_restrict_sq hω, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      mul_nonneg (sq_nonneg D) (mul_nonneg (recip_pos hω _).le (sq_nonneg _)))
  have hk' := Finset.mem_Ico.1 hk
  have hw := weight_ge hω hD (N := N) (k := k) (by omega) (by omega)
  calc recipWeight ω N * ‖w k‖ ^ 2 ≤ (D ^ 2 * recipWeight ω k) * ‖w k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = D ^ 2 * (recipWeight ω k * ‖w k‖ ^ 2) := by ring

/-- The tail `k ≤ ⌊N/2⌋` of `‖e‖²_W` gains a factor `1/(N + 1)`. -/
private theorem tail_le {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) {m : ℕ} (hm : 2 * Real.logb 2 D ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) (N : ℕ) :
    ((N : ℝ) + 1) * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
        recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2 ≤
      recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) * kk f (m + 1) := by
  have hW := (recip_pos hω N).le
  have hk0 := kk_nonneg f 0
  have hc0 : 0 ≤ recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) := by positivity
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
        ((N : ℝ) + 1) * (recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2)
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
          recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
            ((2 * ((N - k.val : ℕ) : ℝ) + 2) ^ (m + 1) * env f (N - k.val)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := (Finset.mem_filter.1 hk).2
        have hkN : k.val ≤ N := Nat.lt_succ_iff.1 k.2
        have ht := term_sq_le hω hD hm f γ (N := N) (t := N - k.val) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hkN] at ht
        have hNt : (N : ℝ) + 1 ≤ 2 * ((N - k.val : ℕ) : ℝ) + 2 := by
          have : N + 1 ≤ 2 * (N - k.val) + 2 := by omega
          exact_mod_cast this
        have hen := env_nonneg f (N - k.val)
        have ht0 : (0 : ℝ) ≤ ((N - k.val : ℕ) : ℝ) := Nat.cast_nonneg _
        calc ((N : ℝ) + 1) * (recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2)
            ≤ (2 * ((N - k.val : ℕ) : ℝ) + 2) *
                (recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
                  ((2 * ((N - k.val : ℕ) : ℝ) + 2) ^ m * env f (N - k.val))) :=
              mul_le_mul hNt ht (mul_nonneg (recip_pos hω _).le (sq_nonneg _)) (by positivity)
          _ = _ := by ring
    _ ≤ ∑ k : Fin (N + 1), recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
          ((2 * ((N - k.val : ℕ) : ℝ) + 2) ^ (m + 1) * env f (N - k.val)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
          mul_nonneg hc0 (mul_nonneg (by positivity) (env_nonneg f _))
    _ = recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
          ∑ t ∈ Finset.range (N + 1), (2 * (t : ℝ) + 2) ^ (m + 1) * env f t := by
        rw [← Finset.mul_sum]
        exact congrArg (fun s => recipWeight ω N * (D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) * s)
          (sum_fin_reflect N fun _ t => (2 * (t : ℝ) + 2) ^ (m + 1) * env f t)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_kk f (m + 1) _) hc0

/-- Part (2) at one `N`: `N^{1/2} |⟨u, e⟩_W| ≤ K ‖u‖_W ‖e‖_W`. -/
private theorem inner_at {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) {m : ℕ} (hm : 2 * Real.logb 2 D ≤ m) (f : Poly) {L0 : ℕ}
    {c₁ C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hblk : BlockGramBound f L0 c₁ C₁) {A : ℝ} (hA : 0 ≤ A)
    {N : ℕ} (hN1 : 1 ≤ N) (hNL : 2 * L0 ≤ N) (γ : ℂ → ℕ → ℂ) (pj : ℂ → Poly)
    (hpj : CircleFamily f pj)
    (hlow : recipWeight ω N * gammaNorm f γ ^ 2 ≤
      A * gramNorm ω N (exteriorPart f N γ) ^ 2) :
    Real.sqrt N * ‖gramInner ω N (restrictN N (circlePart f pj)) (exteriorPart f N γ)‖ ≤
      (Real.sqrt (2 * ((circleZeros f).card * C₁ * (D ^ 2 * kk f m)) ^ 2 * D ^ 2 * A) +
        Real.sqrt (D ^ 2 * kk f 0 * kk f (m + 1) * A)) *
        (gramNorm ω N (restrictN N (circlePart f pj)) *
          gramNorm ω N (exteriorPart f N γ)) := by
  have hσ0 : 0 ≤ blockRms (circlePart f pj) (N / 2 + 1) (N - N / 2) := Real.sqrt_nonneg _
  have hW := recip_pos hω N
  have hPn : 0 ≤ (circleZeros f).card * C₁ * blockRms (circlePart f pj) (N / 2 + 1)
      (N - N / 2) := by positivity
  have hsup : ∀ k : Fin (N + 1), N / 2 < k.val → ‖restrictN N (circlePart f pj) k‖ ≤
      (circleZeros f).card * C₁ * blockRms (circlePart f pj) (N / 2 + 1) (N - N / 2) := by
    intro k hk
    have hb := (hblk (N - N / 2) (by omega) (N / 2 + 1) pj hpj).2 (by omega)
    have hkI : k.val ∈ Finset.Ico (N / 2 + 1) (N / 2 + 1 + (N - N / 2)) :=
      Finset.mem_Ico.2 ⟨hk, by have := k.2; omega⟩
    rw [mul_assoc]
    exact norm_circlePart_le fun ζ hζ => (hb ζ hζ).2.1 k.val hkI
  have hp : ‖gramInner ω N (restrictN N (circlePart f pj)) (exteriorPart f N γ)‖ ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => N / 2 < k.val),
        recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ * ‖exteriorPart f N γ k‖) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
        recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ * ‖exteriorPart f N γ k‖ := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold gramInner
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (recip_pos hω _).le,
      Complex.norm_conj]
  have h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => N / 2 < k.val),
        recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ * ‖exteriorPart f N γ k‖) ≤
      ((circleZeros f).card * C₁ * blockRms (circlePart f pj) (N / 2 + 1) (N - N / 2)) *
        (recipWeight ω N * (D ^ 2 * gammaNorm f γ) * kk f m) := by
    calc (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => N / 2 < k.val),
          recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ * ‖exteriorPart f N γ k‖)
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => N / 2 < k.val),
            ((circleZeros f).card * C₁ * blockRms (circlePart f pj) (N / 2 + 1)
              (N - N / 2)) * (recipWeight ω k.val * ‖exteriorPart f N γ k‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_filter.1 hk).2
          calc recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ *
                ‖exteriorPart f N γ k‖
              = ‖restrictN N (circlePart f pj) k‖ *
                  (recipWeight ω k.val * ‖exteriorPart f N γ k‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hsup k hk')
                (mul_nonneg (recip_pos hω _).le (norm_nonneg _))
      _ ≤ ∑ k : Fin (N + 1), ((circleZeros f).card * C₁ *
            blockRms (circlePart f pj) (N / 2 + 1) (N - N / 2)) *
              (recipWeight ω k.val * ‖exteriorPart f N γ k‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg hPn (mul_nonneg (recip_pos hω _).le (norm_nonneg _))
      _ = ((circleZeros f).card * C₁ * blockRms (circlePart f pj) (N / 2 + 1) (N - N / 2)) *
            ∑ k : Fin (N + 1), recipWeight ω k.val * ‖exteriorPart f N γ k‖ := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ext_abs_sum_le hω hD hm f γ N) hPn
  have hT0 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
      recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (recip_pos hω _).le (sq_nonneg _)
  have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
        recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ *
          ‖exteriorPart f N γ k‖) ^ 2 ≤
      gramNorm ω N (restrictN N (circlePart f pj)) ^ 2 *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ N / 2 < k.val),
          recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ.filter fun k : Fin (N + 1) => ¬ N / 2 < k.val)
      (r := fun k => recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ *
        ‖exteriorPart f N γ k‖)
      (f := fun k => recipWeight ω k.val * ‖restrictN N (circlePart f pj) k‖ ^ 2)
      (g := fun k => recipWeight ω k.val * ‖exteriorPart f N γ k‖ ^ 2)
      (fun k _ => mul_nonneg (recip_pos hω _).le (sq_nonneg _))
      (fun k _ => mul_nonneg (recip_pos hω _).le (sq_nonneg _))
      (fun k _ => le_of_eq (by ring))
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ hT0)
    rw [gramNorm_sq hω]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      mul_nonneg (recip_pos hω _).le (sq_nonneg _)
  have hnL : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N - N / 2) := by omega
    exact_mod_cast this
  exact alg_inner hW.le (gramNorm_nonneg _ _ _) (gramNorm_nonneg _ _ _) hA (kk_nonneg f 0)
    (kk_nonneg f (m + 1)) (Nat.cast_nonneg N)
    (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (recip_pos hω _).le (norm_nonneg _))
      (norm_nonneg _))
    (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (recip_pos hω _).le (norm_nonneg _))
      (norm_nonneg _))
    hlow (block_rms_le hω hD (circlePart f pj) hN1) h1 h2 (tail_le hω hD hm f γ N) hp hnL

/-! ### Part (3) -/

private theorem gramNorm_add_sq {ω : Weight} (hω : NormalizedPositive ω) (N : ℕ)
    (a b : Fin (N + 1) → ℂ) : gramNorm ω N (a + b) ^ 2 =
      gramNorm ω N a ^ 2 + gramNorm ω N b ^ 2 + 2 * (gramInner ω N a b).re := by
  rw [gramNorm_sq hω, gramNorm_sq hω, gramNorm_sq hω, gramInner, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]
  simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_add]
  ring

private theorem partialSum_le {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) {m : ℕ} (hm : 2 * Real.logb 2 D ≤ m) (N : ℕ) :
    partialSum ω N ≤ recipWeight ω N * (D ^ 2 * (2 * (N : ℝ) + 2) ^ (m + 1)) := by
  have hW := (recip_pos hω N).le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold partialSum
  calc ∑ k ∈ Finset.range (N + 1), recipWeight ω k
      ≤ ∑ _k ∈ Finset.range (N + 1), recipWeight ω N * (D ^ 2 * (2 * (N : ℝ) + 2) ^ m) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h := weight_le hω hD hm (N := N) (t := N - k) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hk'] at h
        refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)) hW)
        have h0 : (0 : ℝ) ≤ ((N - k : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : ((N - k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N k
        exact pow_le_pow_left₀ (by linarith) (by linarith) m
    _ = ((N : ℝ) + 1) * (recipWeight ω N * (D ^ 2 * (2 * (N : ℝ) + 2) ^ m)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 * (N : ℝ) + 2) * (recipWeight ω N * (D ^ 2 * (2 * (N : ℝ) + 2) ^ m)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- `S_N |e(0)|² ≤ D² κ₀ κ_{m+1} W_N |γ|²`. -/
private theorem ext_zero_le {ω : Weight} (hω : NormalizedPositive ω) {D : ℝ}
    (hD : DoublingConst ω D) {m : ℕ} (hm : 2 * Real.logb 2 D ≤ m) (f : Poly)
    (γ : ℂ → ℕ → ℂ) (N : ℕ) :
    partialSum ω N * ‖exteriorPart f N γ 0‖ ^ 2 ≤
      (D ^ 2 * kk f 0 * kk f (m + 1)) * (recipWeight ω N * gammaNorm f γ ^ 2) := by
  have hW := (recip_pos hω N).le
  have hk0 := kk_nonneg f 0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ‖exteriorPart f N γ 0‖ ^ 2 ≤ gammaNorm f γ ^ 2 * (kk f 0 * env f N) := by
    rw [exteriorPart_apply, Fin.val_zero, Nat.sub_zero]
    exact norm_ext_sq_le f γ N
  have h2 := partialSum_le hω hD hm N
  have h3 := term_le_kk f (m + 1) N
  calc partialSum ω N * ‖exteriorPart f N γ 0‖ ^ 2
      ≤ (recipWeight ω N * (D ^ 2 * (2 * (N : ℝ) + 2) ^ (m + 1))) *
          (gammaNorm f γ ^ 2 * (kk f 0 * env f N)) :=
        mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
    _ = (recipWeight ω N * D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) *
          ((2 * (N : ℝ) + 2) ^ (m + 1) * env f N) := by ring
    _ ≤ (recipWeight ω N * D ^ 2 * gammaNorm f γ ^ 2 * kk f 0) * kk f (m + 1) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

private theorem eval_zero_le {S a u e x y z P Q : ℝ} (hS : 0 < S) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (he : 0 ≤ e) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : a ≤ u + e)
    (h1 : S * u ^ 2 ≤ P * x ^ 2) (h2 : S * e ^ 2 ≤ Q * y ^ 2) (hxz : x ≤ 2 * z)
    (hyz : y ≤ 2 * z) :
    a ≤ (2 * (Real.sqrt P + Real.sqrt Q)) * (Real.sqrt S)⁻¹ * z := by
  have hs := Real.sqrt_pos.2 hS
  have t1 := sqrt_mul_le hP hx hu hS.le h1
  have t2 := sqrt_mul_le hQ hy he hS.le h2
  have key : Real.sqrt S * a ≤ 2 * (Real.sqrt P + Real.sqrt Q) * z := by
    calc Real.sqrt S * a ≤ Real.sqrt S * (u + e) := mul_le_mul_of_nonneg_left ha hs.le
      _ = Real.sqrt S * u + Real.sqrt S * e := by ring
      _ ≤ Real.sqrt P * x + Real.sqrt Q * y := add_le_add t1 t2
      _ ≤ Real.sqrt P * (2 * z) + Real.sqrt Q * (2 * z) :=
          add_le_add (mul_le_mul_of_nonneg_left hxz (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left hyz (Real.sqrt_nonneg _))
      _ = _ := by ring
  calc a = (Real.sqrt S)⁻¹ * (Real.sqrt S * a) := (inv_mul_cancel_left₀ hs.ne' a).symm
    _ ≤ (Real.sqrt S)⁻¹ * (2 * (Real.sqrt P + Real.sqrt Q) * z) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hs.le)
    _ = _ := by ring

end Lemma13Proof

/-! ### Lemma 13 from the conclusions of Lemmas 11 and 12 -/

open Lemma13Proof in
/-- **Lemma 13 (Exterior zeros)**, with the conclusions of Lemma 11 (`h11`) and Lemma 12
(`h12`) as hypotheses. -/
theorem lemma13_of_blocks (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω)
    (h11 : ∃ L0 : ℕ, 2 ≤ L0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ BlockGramBound f L0 c C)
    (h12 : ∀ L0 : ℕ, 2 ≤ L0 → (∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ BlockGramBound f L0 c C₁) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, L0 ≤ N → ∀ pj : ℂ → Poly, CircleFamily f pj →
        partialSum ω N * ‖circlePart f pj 0‖ ^ 2 ≤
          C * gramNorm ω N (restrictN N (circlePart f pj)) ^ 2 ∧
        ∀ ζ ∈ circleZeros f,
          ((dyadicBlocks L0 N).map fun I => blockMass ω I * blockSupAbs (pj ζ) I).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) * gramNorm ω N (restrictN N (circlePart f pj)) ∧
          ((dyadicBlocks L0 N).map fun I =>
              blockMass ω I * (blockLength I * blockSupDiff (pj ζ) I)).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) *
              gramNorm ω N (restrictN N (circlePart f pj))) :
    ((exteriorZeros f).Nonempty → exteriorRho f < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ γ : ℂ → ℕ → ℂ, ∀ pj : ℂ → Poly, CircleFamily f pj →
        let e := exteriorPart f N γ
        let u := restrictN N (circlePart f pj)
        (c * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ≤ gramNorm ω N e ∧
          gramNorm ω N e ≤ C * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ∧
          (∑ k : Fin (N + 1), recipWeight ω k.val * ‖e k‖) ≤
            C * recipWeight ω N * gammaNorm f γ) ∧
        ‖gramInner ω N u e‖ ≤
          C * (N : ℝ) ^ (-(1 / 2) : ℝ) * gramNorm ω N u * gramNorm ω N e ∧
        (gramNorm ω N u ≤ 2 * gramNorm ω N (u + e) ∧
          gramNorm ω N e ≤ 2 * gramNorm ω N (u + e) ∧
          ∀ a ∈ gramSpace f N,
            ‖a 0‖ ≤ C * partialSum ω N ^ (-(1 / 2) : ℝ) * gramNorm ω N a) := by
  have _ := ha
  have _ := hζ
  have _ := hS
  refine ⟨exteriorRho_lt_one f, ?_⟩
  obtain ⟨D, hD1, hD2⟩ := hd
  have hD : DoublingConst ω D := ⟨hD1, hD2⟩
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  obtain ⟨B, hB, hBw⟩ := exists_window_bound f
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * Real.logb 2 D ≤ m := ⟨⌈2 * Real.logb 2 D⌉₊, Nat.le_ceil _⟩
  obtain ⟨L0, hL0, c₁, hc₁, C₁, hC₁, hblk⟩ := h11
  obtain ⟨C₂, hC₂, h12'⟩ := h12 L0 hL0 ⟨c₁, C₁, hc₁, hC₁, hblk⟩
  have hk0 := kk_nonneg f 0
  have hkm := kk_nonneg f m
  have hkm1 := kk_nonneg f (m + 1)
  have hA : 0 < B * D ^ 2 := by positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Real.sqrt (D ^ 2 * kk f 0 * kk f m) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 =
      Real.sqrt (2 * ((circleZeros f).card * C₁ * (D ^ 2 * kk f m)) ^ 2 * D ^ 2 * (B * D ^ 2)) +
        Real.sqrt (D ^ 2 * kk f 0 * kk f (m + 1) * (B * D ^ 2)) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K3 : ℝ, K3 = 2 * (Real.sqrt C₂ +
      Real.sqrt (D ^ 2 * kk f 0 * kk f (m + 1) * (B * D ^ 2))) := ⟨_, rfl⟩
  have hK1' : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2' : 0 ≤ K2 := by rw [hK2]; positivity
  have hK3' : 0 ≤ K3 := by rw [hK3]; positivity
  have hDk : 0 ≤ D ^ 2 * kk f m := by positivity
  refine ⟨(Real.sqrt (B * D ^ 2))⁻¹, by positivity, K1 + D ^ 2 * kk f m + K2 + K3 + 1,
    by positivity, max (max (2 * (gpoly f).natDegree) (2 * L0)) (max 1 ⌈4 * K2 ^ 2⌉₊),
    fun N hN γ pj hpj => ?_⟩
  have hN1 : 2 * (gpoly f).natDegree ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 * L0 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : 4 * K2 ^ 2 ≤ N := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hW := recip_pos hω N
  have hWs : 0 ≤ recipWeight ω N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hW.le _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN3
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hlow : ∀ γ' : ℂ → ℕ → ℂ, recipWeight ω N * gammaNorm f γ' ^ 2 ≤
      B * D ^ 2 * gramNorm ω N (exteriorPart f N γ') ^ 2 :=
    fun γ' => lower_sq hω hD f hB.le hBw hN1 γ'
  have hin : ∀ (γ' : ℂ → ℕ → ℂ) (pj' : ℂ → Poly), CircleFamily f pj' →
      Real.sqrt N *
        ‖gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')‖ ≤
      K2 * (gramNorm ω N (restrictN N (circlePart f pj')) *
        gramNorm ω N (exteriorPart f N γ')) := by
    intro γ' pj' hpj'
    rw [hK2]
    exact inner_at hω hD hm f hC₁.le hblk hA.le hN3 hN2 γ' pj' hpj' (hlow γ')
  have hK2N : K2 ≤ 1 / 2 * Real.sqrt N := by
    have h : 2 * K2 ≤ Real.sqrt N := le_sqrt_of_sq_le (by positivity) (by nlinarith)
    linarith
  have htwo : ∀ (γ' : ℂ → ℕ → ℂ) (pj' : ℂ → Poly), CircleFamily f pj' →
      gramNorm ω N (restrictN N (circlePart f pj')) ≤
        2 * gramNorm ω N (restrictN N (circlePart f pj') + exteriorPart f N γ') ∧
      gramNorm ω N (exteriorPart f N γ') ≤
        2 * gramNorm ω N (restrictN N (circlePart f pj') + exteriorPart f N γ') := by
    intro γ' pj' hpj'
    have hx := gramNorm_nonneg ω N (restrictN N (circlePart f pj'))
    have hy := gramNorm_nonneg ω N (exteriorPart f N γ')
    refine norm_le_two hx hy (gramNorm_nonneg _ _ _) (gramNorm_add_sq hω N _ _) ?_
    have h1 := hin γ' pj' hpj'
    have h2 : |(gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')).re| ≤
        ‖gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')‖ :=
      Complex.abs_re_le_norm _
    have h3 : Real.sqrt N *
        |(gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')).re| ≤
        Real.sqrt N * (1 / 2 * (gramNorm ω N (restrictN N (circlePart f pj')) *
          gramNorm ω N (exteriorPart f N γ'))) := by
      calc Real.sqrt N *
            |(gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')).re|
          ≤ Real.sqrt N *
              ‖gramInner ω N (restrictN N (circlePart f pj')) (exteriorPart f N γ')‖ :=
            mul_le_mul_of_nonneg_left h2 hsN.le
        _ ≤ K2 * (gramNorm ω N (restrictN N (circlePart f pj')) *
              gramNorm ω N (exteriorPart f N γ')) := h1
        _ ≤ (1 / 2 * Real.sqrt N) * (gramNorm ω N (restrictN N (circlePart f pj')) *
              gramNorm ω N (exteriorPart f N γ')) :=
            mul_le_mul_of_nonneg_right hK2N (mul_nonneg hx hy)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hsN
  obtain ⟨p1, p2, p3⟩ := part1_at hω hD hm f hB hBw hN1 γ
  have hg := gammaNorm_nonneg f γ
  have hx := gramNorm_nonneg ω N (restrictN N (circlePart f pj))
  have hy := gramNorm_nonneg ω N (exteriorPart f N γ)
  intro e u
  refine ⟨⟨p1, p2.trans ?_, p3.trans ?_⟩, ?_, (htwo γ pj hpj).1, (htwo γ pj hpj).2, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hWs) hg
    rw [← hK1]
    linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hW.le) hg
    linarith
  · have h1 := hin γ pj hpj
    have hpw : (N : ℝ) ^ (-(1 / 2) : ℝ) = (Real.sqrt N)⁻¹ := by
      rw [Real.rpow_neg hNr.le, ← Real.sqrt_eq_rpow]
    rw [hpw]
    calc ‖gramInner ω N u e‖ = (Real.sqrt N)⁻¹ * (Real.sqrt N * ‖gramInner ω N u e‖) :=
          (inv_mul_cancel_left₀ hsN.ne' _).symm
      _ ≤ (Real.sqrt N)⁻¹ * (K2 * (gramNorm ω N u * gramNorm ω N e)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hsN.le)
      _ = K2 * ((Real.sqrt N)⁻¹ * gramNorm ω N u * gramNorm ω N e) := by ring
      _ ≤ (K1 + D ^ 2 * kk f m + K2 + K3 + 1) *
            ((Real.sqrt N)⁻¹ * gramNorm ω N u * gramNorm ω N e) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (mul_nonneg (inv_nonneg.2 hsN.le) hx) hy)
      _ = _ := by ring
  · intro a ha'
    obtain ⟨pj', γ', hpj', rfl⟩ := exists_decomposition f hf hi N a ha'
    obtain ⟨hxz, hyz⟩ := htwo γ' pj' hpj'
    have hSpos : 0 < partialSum ω N :=
      Finset.sum_pos (fun k _ => recip_pos hω k) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    have hu12 := (h12' N (by omega) pj' hpj').1
    have he0 : partialSum ω N * ‖exteriorPart f N γ' 0‖ ^ 2 ≤
        (D ^ 2 * kk f 0 * kk f (m + 1) * (B * D ^ 2)) *
          gramNorm ω N (exteriorPart f N γ') ^ 2 := by
      refine (ext_zero_le hω hD hm f γ' N).trans ?_
      rw [mul_assoc (D ^ 2 * kk f 0 * kk f (m + 1))]
      exact mul_le_mul_of_nonneg_left (hlow γ') (by positivity)
    have hsum : ‖(restrictN N (circlePart f pj') + exteriorPart f N γ') 0‖ ≤
        ‖circlePart f pj' 0‖ + ‖exteriorPart f N γ' 0‖ := by
      have hu0 : restrictN N (circlePart f pj') 0 = circlePart f pj' 0 := by simp [restrictN]
      rw [Pi.add_apply, hu0]
      exact norm_add_le _ _
    have hev := eval_zero_le hSpos (gramNorm_nonneg _ _ _) (gramNorm_nonneg _ _ _)
      (norm_nonneg _) (norm_nonneg _) hC₂.le (by positivity) hsum hu12 he0 hxz hyz
    have hpw : partialSum ω N ^ (-(1 / 2) : ℝ) = (Real.sqrt (partialSum ω N))⁻¹ := by
      rw [Real.rpow_neg hSpos.le, ← Real.sqrt_eq_rpow]
    rw [hpw, ← hK3] at *
    refine hev.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (inv_nonneg.2 (Real.sqrt_nonneg _))) (gramNorm_nonneg _ _ _))

/-- **Lemma 13 (Exterior zeros)**, the exact Spec statement: `lemma13_of_blocks` with the
conclusions of Lemma 11 and Lemma 12. -/
theorem lemma13_exterior_zeros (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ((exteriorZeros f).Nonempty → exteriorRho f < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ γ : ℂ → ℕ → ℂ, ∀ pj : ℂ → Poly, CircleFamily f pj →
        let e := exteriorPart f N γ
        let u := restrictN N (circlePart f pj)
        (c * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ≤ gramNorm ω N e ∧
          gramNorm ω N e ≤ C * recipWeight ω N ^ (1 / 2 : ℝ) * gammaNorm f γ ∧
          (∑ k : Fin (N + 1), recipWeight ω k.val * ‖e k‖) ≤
            C * recipWeight ω N * gammaNorm f γ) ∧
        ‖gramInner ω N u e‖ ≤
          C * (N : ℝ) ^ (-(1 / 2) : ℝ) * gramNorm ω N u * gramNorm ω N e ∧
        (gramNorm ω N u ≤ 2 * gramNorm ω N (u + e) ∧
          gramNorm ω N e ≤ 2 * gramNorm ω N (u + e) ∧
          ∀ a ∈ gramSpace f N,
            ‖a 0‖ ≤ C * partialSum ω N ^ (-(1 / 2) : ℝ) * gramNorm ω N a) := by
  exact lemma13_of_blocks ω f hω ha hd hf hi hζ hS
    (lemma11_block_gram_bound ω f hω ha hd hf hi hζ hS)
    (lemma12_dyadic_blocks ω f hω ha hd hf hi hζ hS)

end OptimalApproximantsOq6MultipleZeros
