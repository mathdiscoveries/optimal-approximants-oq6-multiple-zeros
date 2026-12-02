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
import OptimalApproximantsOq6MultipleZeros.CA01.Corollaries
import OptimalApproximantsOq6MultipleZeros.CA02.Asymptotic
import OptimalApproximantsOq6MultipleZeros.CA02.Consequences
import OptimalApproximantsOq6MultipleZeros.ThmB.Alternating
import OptimalApproximantsOq6MultipleZeros.ThmB.Cubic
import OptimalApproximantsOq6MultipleZeros.ThmB.Laguerre
import OptimalApproximantsOq6MultipleZeros.ThmB.Moments
import OptimalApproximantsOq6MultipleZeros.ThmB.Threshold
import OptimalApproximantsOq6MultipleZeros.ThmB.Top

/-! Weighted optimal approximants: the doubling criterion and the cyclic cubic. -/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

/-- CA01 answers OQ6 under the doubling condition (BMS (28)). -/
theorem doubling_criterion :
  ∀ (ω : Weight) (f : Poly), NormalizedPositive ω → AdjacentRatio ω →
    Doubling ω → f ≠ 0 → NoInteriorZero f → ForOptimal ω f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ ReciprocalDiverges ω := by
  intro ω f hω hr hD hf hi
  exact CA01Proof.criterion hω hr hD hf hi

/-- The cubic contradicts the multiple-zero extensions of Acuaviva–Seco Theorems 1.4
and 1.5. Theorem 1.3 concerns a separate question about the residual zeros. -/
theorem cyclic_cubic_counterexample :
  NormalizedPositive cubicWeight ∧ Antitone cubicWeight ∧ SqrtWindow cubicWeight ∧
    ReciprocalDiverges cubicWeight ∧ Cyclic cubicWeight cubic ∧
    ForOptimal cubicWeight cubic fun q =>
      CubicAsymptotic q ∧ Tendsto (fun n => wienerNorm (residual cubic (q n))) atTop atTop := by
  refine ⟨Support.cubic_weight_normalized, Support.cubic_weight_antitone,
    CA02Proof.cubic_sqrtWindow, Support.cubic_reciprocal_diverges, CA02Proof.cubic_cyclic,
    exists_optimalSequence cubicWeight (fun k => (Support.cubic_weight_positive k).le) cubic,
    fun q hq => ⟨CA02Proof.cubicAsymptotic hq, CA02Proof.tendsto_wienerNorm hq⟩⟩

/-- Multiplication by a nonzero polynomial is injective,
and each degree bound has a unique minimizer. -/
theorem optimal_existsUnique (f : Poly) (hf : f ≠ 0) :
    Function.Injective (fun p : Poly => p * f) ∧
    ∀ (ω : Weight), NormalizedPositive ω → ∀ n : ℕ, ∃! q : Poly, IsOptimal ω f n q := by
  refine ⟨mul_left_injective₀ hf, fun ω hω n => ?_⟩
  obtain ⟨q, hq⟩ := exists_isOptimal ω (fun k => (hω.2 k).le) f n
  exact ⟨q, hq, fun p hp => IsOptimal.unique hω.2 hf hp hq⟩

/-- Convergence for all eligible polynomials is equivalent to reciprocal divergence.
Convergence for the single polynomial 1 − X already forces divergence. -/
theorem all_polynomials_criterion (ω : Weight) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) :
    ((∀ f : Poly, f ≠ 0 → NoInteriorZero f → ForOptimal ω f (CompactConvergence f)) ↔
      ReciprocalDiverges ω) ∧
    (ForOptimal ω (1 - X) (CompactConvergence (1 - X)) → ReciprocalDiverges ω) := by
  exact ⟨CA01Proof.all_iff_diverges hω ha hd, CA01Proof.diverges_of_one_sub_X hω⟩

/-- For every real power, convergence holds for exterior roots alone and, with a boundary root,
exactly when the exponent is at most one. -/
theorem power_weight_criterion (a : ℝ) (f : Poly) (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal (fun k => ((k : ℝ) + 1) ^ a) f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ a ≤ 1 := by
  exact CA01Proof.power_criterion a f hf hi

/-- Each cubic residual is real at −1.
Its modulus there tends to infinity and its weighted norm to zero. -/
theorem cubic_residual_consequences :
    ForOptimal cubicWeight cubic fun q =>
      (∀ n, ((residual cubic (q n)).eval (-1)).im = 0) ∧
      Tendsto (fun n => ‖(residual cubic (q n)).eval (-1)‖) atTop atTop ∧
      Tendsto (fun n => Real.sqrt (energy cubicWeight (residual cubic (q n)))) atTop (𝓝 0) := by
  exact ⟨exists_optimalSequence cubicWeight (fun k => (Support.cubic_weight_positive k).le) cubic,
    fun q hq => ⟨fun n => CA02Proof.residual_eval_im (hq n), CA02Proof.tendsto_norm_eval hq,
      CA02Proof.tendsto_sqrt_energy hq⟩⟩

/-- The ratio at j and 2j has an explicit exponential formula
and is unbounded above, so doubling fails. -/
theorem cubic_weight_fails_doubling :
    (∀ j : ℕ, cubicWeight j / cubicWeight (2 * j) =
      Real.exp (((2 : ℝ) ^ (2 / 5 : ℝ) - 1) * (j : ℝ) ^ (2 / 5 : ℝ))) ∧
    (∀ C : ℝ, ∃ j : ℕ, C < cubicWeight j / cubicWeight (2 * j)) ∧ ¬ Doubling cubicWeight := by
  exact ⟨CA02Proof.cubicWeight_ratio, CA02Proof.cubicWeight_ratio_unbounded,
    Support.cubicWeight_not_doubling⟩

/-- The zero polynomial is always admissible, and residuals converge uniformly to zero on ∅. -/
theorem zero_admissible_and_residual_converges_on_empty :
    (∀ n : ℕ, (0 : Poly).natDegree ≤ n) ∧
    ∀ (f : Poly) (q : ℕ → Poly),
      TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0)
        atTop (∅ : Set ℂ) := by
  exact ⟨fun n => by simp, fun f q => tendstoUniformlyOn_empty⟩

/-! ## Revision 2026-12-01: every multiplicity and exponent -/

/-- Theorem B: the two-term endpoint asymptotic for every multiplicity `m` and every
exponent `0 < α < 1`, with `N = n + m`. -/
theorem endpoint_two_term (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + m) * (residual (onePow m) (q n)).eval (-1) -
          ((endpointLead m α (n + m) * (1 + endpointSecond m α / scaleU α (n + m)) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => endpointLead m α (n + m) *
          ((scaleU α (n + m) ^ 2)⁻¹ + (scaleL α (n + m))⁻¹) := by
  exact ThmBProof.endpoint_two_term_of hα hα' (fun q => (ThmBProof.moments' α hα hα' q).2.2)
    (fun l => ThmBProof.alternating' α hα hα' l) m hm

/-- Corollary D: compact convergence holds exactly when `mα < 1`. Above the threshold
`|r_n(−1)| → ∞`; at it, `|r_n(−1)| → α^m/(2(m−1)!)`. -/
theorem threshold (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (CompactConvergence (onePow m) q ↔ (m : ℝ) * α < 1) ∧
      (1 < (m : ℝ) * α →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop atTop) ∧
      ((m : ℝ) * α = 1 →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop
          (𝓝 (α ^ m / (2 * ((m - 1).factorial : ℝ))))) := by
  exact ThmBProof.threshold_of hα hα' (fun q => (ThmBProof.moments' α hα hα' q).2.2)
    (fun l => ThmBProof.alternating' α hα hα' l) m hm

/-- The second term for the cubic: with `N = n + 3`,
`(−1)^N r_n(−1) = (2/125) N^(1/5) + (6/125) N^(−1/5) + O(N^(−2/5))`. -/
theorem cubic_two_term :
    ForOptimal cubicWeight cubic fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) -
          (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) +
            (6 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ (-(2 / 5) : ℝ) := by
  have hα : (0 : ℝ) < 2 / 5 := by norm_num
  have hα' : (2 / 5 : ℝ) < 1 := by norm_num
  exact ThmBProof.cubic_two_term_of (fun q => (ThmBProof.moments' _ hα hα' q).2.2)
    (fun l => ThmBProof.alternating' _ hα hα' l)

/-- The weight near the top coefficient: `b_j = W_(N−j)/W_N`, the bound `b_j ≤ e^(−x_j)` for
every `j ≤ N`, and the second-order Taylor bounds for `2j ≤ N`. -/
theorem top_weight (α : ℝ) (hα : 0 < α) (hα' : α < 1) (N : ℕ) (hN : 1 ≤ N) :
    (∀ j : ℕ, j ≤ N →
      stretchedWeight α N / stretchedWeight α (N - j) = topRatio α N j ∧
      topNode α N j ≤ topExponent α N j ∧ 0 < topRatio α N j ∧
      topRatio α N j ≤ Real.exp (-topNode α N j)) ∧
    ∀ j : ℕ, 2 * j ≤ N →
      0 ≤ topExponent α N j - topNode α N j -
          (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ∧
      topExponent α N j - topNode α N j - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N) ≤
          8 / 3 * topNode α N j ^ 3 / scaleU α N ^ 2 ∧
      |topRatio α N j - Real.exp (-topNode α N j)| ≤
          2 * Real.exp (-topNode α N j) * topNode α N j ^ 2 / scaleU α N ∧
      |topRatio α N j - Real.exp (-topNode α N j) *
          (1 - (1 - α) * topNode α N j ^ 2 / (2 * scaleU α N))| ≤
        Real.exp (-topNode α N j) * (8 / 3 * topNode α N j ^ 3 + 2 * topNode α N j ^ 4) /
          scaleU α N ^ 2 := by
  exact ThmBProof.top_weight' α hα hα' N hN

/-- Moments: `|R_q − q!| ≤ 2q!/L`, `τ_q = O(U^q e^(−U/2))`, and
`M_q = q! − (1−α)(q+2)!/(2U) + O(U^(−2) + L^(−1))`. -/
theorem moments (α : ℝ) (hα : 0 < α) (hα' : α < 1) (q : ℕ) :
    (∀ N : ℕ, 1 ≤ N →
      |expMoment α N q - (q.factorial : ℝ)| ≤ 2 * (q.factorial : ℝ) / scaleL α N) ∧
    (fun N : ℕ => expTail α N q) =O[atTop]
      (fun N : ℕ => scaleU α N ^ q * Real.exp (-(scaleU α N / 2))) ∧
    (fun N : ℕ => topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N))) =O[atTop]
      (fun N : ℕ => (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹) := by
  exact ThmBProof.moments' α hα hα' q

/-- Alternating sums: for `N ≥ 20` and `U ≥ 1`,
`|T_l − δ_(l0)/2| ≤ (2 + 37 l!)/(4L) + (N + 2) max_(x ≥ U/2−1) x^l e^(−x)`,
and the last term is `O(e^(−U/3))`. -/
theorem alternating (α : ℝ) (hα : 0 < α) (hα' : α < 1) (l : ℕ) :
    (∀ N : ℕ, 20 ≤ N → 1 ≤ scaleU α N → ∀ B : ℝ,
      (∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B) →
      |topAlternating α N l - (if l = 0 then 1 / 2 else 0)| ≤
        (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) + ((N : ℝ) + 2) * B) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x →
      ((N : ℝ) + 2) * (x ^ l * Real.exp (-x)) ≤ C * Real.exp (-(scaleU α N / 3)) := by
  exact ThmBProof.alternating' α hα hα' l

/-- Laguerre entries: `G` and `G⁺` are the moment matrices of `e^(−x) dx` and `x² e^(−x) dx`
on `[0, ∞)`, and `(G⁻¹)_(0s)`, `(G⁻¹)_(0,s−1)` and `(G⁻¹G⁺G⁻¹)_(0s)` have closed forms. -/
theorem laguerre_entries (s : ℕ) :
    (∀ (c : ℕ) (i l : Fin (s + 1)), factorialHankel s c i l =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (i.val + l.val + c) * Real.exp (-x)) ∧
    (factorialHankel s 0)⁻¹ 0 (Fin.last s) = (-1) ^ s / (s.factorial : ℝ) ∧
    (∀ i : Fin (s + 1), i.val + 1 = s →
      (factorialHankel s 0)⁻¹ 0 i = (-1) ^ (s - 1) * ((s : ℝ) + 1) / ((s - 1).factorial : ℝ)) ∧
    ((factorialHankel s 0)⁻¹ * factorialHankel s 2 * (factorialHankel s 0)⁻¹) 0 (Fin.last s) =
      (-1) ^ s * ((s : ℝ) + 1) * (3 * (s : ℝ) + 2) / (s.factorial : ℝ) := by
  exact ThmBProof.laguerre_entries' s

/-- The case `s = 2`: `G⁻¹` explicitly, and `(G⁻¹G⁺G⁻¹)_(02) = 12`. -/
theorem laguerre_two :
    (factorialHankel 2 0)⁻¹ = !![3, -3, 1 / 2; -3, 5, -1; 1 / 2, -1, 1 / 4] ∧
    ((factorialHankel 2 0)⁻¹ * factorialHankel 2 2 * (factorialHankel 2 0)⁻¹) 0 2 = 12 := by
  exact ThmBProof.laguerre_two'

end OptimalApproximantsOq6MultipleZeros
