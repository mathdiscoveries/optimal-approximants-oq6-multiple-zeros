/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Span.Defs

/-! Weighted optimal approximants, their residuals, and the two convergence questions. -/

@[expose] public noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

namespace OptimalApproximantsOq6MultipleZeros

abbrev Poly := Polynomial ℂ
abbrev Weight := ℕ → ℝ

def residual (f q : Poly) : Poly := 1 - q * f

def energy (ω : Weight) (p : Poly) : ℝ :=
  ∑ k ∈ p.support, ω k * ‖p.coeff k‖ ^ 2

def IsOptimal (ω : Weight) (f : Poly) (n : ℕ) (q : Poly) : Prop :=
  q.natDegree ≤ n ∧ ∀ p : Poly, p.natDegree ≤ n →
    energy ω (residual f q) ≤ energy ω (residual f p)

def OptimalSequence (ω : Weight) (f : Poly) (q : ℕ → Poly) : Prop :=
  ∀ n, IsOptimal ω f n (q n)

/-- Includes existence so a conclusion about every optimal sequence has content. -/
def ForOptimal (ω : Weight) (f : Poly) (P : (ℕ → Poly) → Prop) : Prop :=
  (∃ q, OptimalSequence ω f q) ∧ ∀ q, OptimalSequence ω f q → P q

def NormalizedPositive (ω : Weight) : Prop := ω 0 = 1 ∧ ∀ k, 0 < ω k

def Doubling (ω : Weight) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 →
    ω j ≤ C * ω k ∧ ω k ≤ C * ω j

def AdjacentRatio (ω : Weight) : Prop :=
  Tendsto (fun k => ω k / ω (k + 1)) atTop (𝓝 1)

def ReciprocalDiverges (ω : Weight) : Prop :=
  Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (ω k)⁻¹) atTop atTop

def NoBoundaryZero (f : Poly) : Prop := ∀ z : ℂ, ‖z‖ = 1 → f.eval z ≠ 0

def NoInteriorZero (f : Poly) : Prop := ∀ z : ℂ, ‖z‖ < 1 → f.eval z ≠ 0

def CompactConvergence (f : Poly) (q : ℕ → Poly) : Prop :=
  ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ‖z‖ ≤ 1 ∧ f.eval z ≠ 0) →
    TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop K

/-- CA01 answers OQ6 under the doubling condition (BMS (28)). -/
theorem doubling_criterion :
  ∀ (ω : Weight) (f : Poly), NormalizedPositive ω → AdjacentRatio ω →
    Doubling ω → f ≠ 0 → NoInteriorZero f → ForOptimal ω f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ ReciprocalDiverges ω := by
  sorry

def cubic : Poly := (1 - X) ^ 3

def cubicWeight (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ (2 / 5 : ℝ)))

def SqrtWindow (ω : Weight) : Prop :=
  Tendsto (fun n => ω n / ω (n - Nat.sqrt n)) atTop (𝓝 1)

def Cyclic (ω : Weight) (f : Poly) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Poly, energy ω (residual f q) < ε

def wienerNorm (p : Poly) : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖

/-- The denominator is positive. The complex limit controls both coordinates
of the signed residual, without discarding any imaginary part. -/
def CubicAsymptotic (q : ℕ → Poly) : Prop :=
  Tendsto (fun n =>
    let N : ℕ := n + 3
    (-1 : ℂ) ^ N * (residual cubic (q n)).eval (-1) /
      (((2 / 125 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1)

/-- The cubic contradicts the multiple-zero extensions of Acuaviva–Seco Theorems 1.4
and 1.5. Theorem 1.3 concerns a separate question about the residual zeros. -/
theorem cyclic_cubic_counterexample :
  NormalizedPositive cubicWeight ∧ Antitone cubicWeight ∧ SqrtWindow cubicWeight ∧
    ReciprocalDiverges cubicWeight ∧ Cyclic cubicWeight cubic ∧
    ForOptimal cubicWeight cubic fun q =>
      CubicAsymptotic q ∧ Tendsto (fun n => wienerNorm (residual cubic (q n))) atTop atTop := by
  sorry

/-! ## Revision 2026-11-30 -/

/-- Multiplication by a nonzero polynomial is injective,
and each degree bound has a unique minimizer. -/
theorem optimal_existsUnique (f : Poly) (hf : f ≠ 0) :
    Function.Injective (fun p : Poly => p * f) ∧
    ∀ (ω : Weight), NormalizedPositive ω → ∀ n : ℕ, ∃! q : Poly, IsOptimal ω f n q := by sorry

/-- Convergence for all eligible polynomials is equivalent to reciprocal divergence.
Convergence for the single polynomial 1 − X already forces divergence. -/
theorem all_polynomials_criterion (ω : Weight) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) :
    ((∀ f : Poly, f ≠ 0 → NoInteriorZero f → ForOptimal ω f (CompactConvergence f)) ↔
      ReciprocalDiverges ω) ∧
    (ForOptimal ω (1 - X) (CompactConvergence (1 - X)) → ReciprocalDiverges ω) := by sorry

/-- For every real power, convergence holds for exterior roots alone and, with a boundary root,
exactly when the exponent is at most one. -/
theorem power_weight_criterion (a : ℝ) (f : Poly) (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal (fun k => ((k : ℝ) + 1) ^ a) f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ a ≤ 1 := by sorry

/-- Each cubic residual is real at −1.
Its modulus there tends to infinity and its weighted norm to zero. -/
theorem cubic_residual_consequences :
    ForOptimal cubicWeight cubic fun q =>
      (∀ n, ((residual cubic (q n)).eval (-1)).im = 0) ∧
      Tendsto (fun n => ‖(residual cubic (q n)).eval (-1)‖) atTop atTop ∧
      Tendsto (fun n => Real.sqrt (energy cubicWeight (residual cubic (q n)))) atTop (𝓝 0) := by
  sorry

/-- The ratio at j and 2j has an explicit exponential formula
and is unbounded above, so doubling fails. -/
theorem cubic_weight_fails_doubling :
    (∀ j : ℕ, cubicWeight j / cubicWeight (2 * j) =
      Real.exp (((2 : ℝ) ^ (2 / 5 : ℝ) - 1) * (j : ℝ) ^ (2 / 5 : ℝ))) ∧
    (∀ C : ℝ, ∃ j : ℕ, C < cubicWeight j / cubicWeight (2 * j)) ∧ ¬ Doubling cubicWeight := by sorry

/-- The zero polynomial is always admissible, and residuals converge uniformly to zero on ∅. -/
theorem zero_admissible_and_residual_converges_on_empty :
    (∀ n : ℕ, (0 : Poly).natDegree ≤ n) ∧
    ∀ (f : Poly) (q : ℕ → Poly),
      TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0)
        atTop (∅ : Set ℂ) := by sorry

/-! ## Revision 2026-12-01: every multiplicity and exponent -/

/-- The stretched exponential weight `ω_k = exp(−k^α)`. -/
def stretchedWeight (α : ℝ) (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ α))

/-- The polynomial `(1 − z)^m`. -/
def onePow (m : ℕ) : Poly := (1 - X) ^ m

/-- `U = α N^α`. -/
def scaleU (α : ℝ) (N : ℕ) : ℝ := α * (N : ℝ) ^ α

/-- `L = N^(1−α)/α`. -/
def scaleL (α : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 - α) / α

/-- The leading term `(−1)^(m−1) α^m N^(mα−1) / (2 (m−1)!)`. -/
def endpointLead (m : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  (-1) ^ (m - 1) * α ^ m * (N : ℝ) ^ ((m : ℝ) * α - 1) / (2 * ((m - 1).factorial : ℝ))

/-- The second-term coefficient `c₁ = m[(1−α)(3m−1)/2 − (m−1)]`. -/
def endpointSecond (m : ℕ) (α : ℝ) : ℝ :=
  (m : ℝ) * ((1 - α) * (3 * (m : ℝ) - 1) / 2 - ((m : ℝ) - 1))

/-- `ψ(j) = N^α − (N − j)^α`. -/
def topExponent (α : ℝ) (N j : ℕ) : ℝ := (N : ℝ) ^ α - ((N : ℝ) - (j : ℝ)) ^ α

/-- `b_j = e^(−ψ(j))`, the reversed weight ratio `W_(N−j)/W_N`. -/
def topRatio (α : ℝ) (N j : ℕ) : ℝ := Real.exp (-topExponent α N j)

/-- `x_j = j/L`. -/
def topNode (α : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / scaleL α N

/-- `M_q = L⁻¹ Σ_(j=0)^N b_j x_j^q`. -/
def topMoment (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑ j ∈ Finset.range (N + 1), topRatio α N j * topNode α N j ^ q

/-- `R_q = L⁻¹ Σ_(j≥0) e^(−j/L) (j/L)^q`. -/
def expMoment (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑' j : ℕ, Real.exp (-topNode α N j) * topNode α N j ^ q

/-- `τ_q = L⁻¹ Σ_(x_j > U/2) e^(−x_j) x_j^q`. -/
def expTail (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑' j : ℕ,
    if scaleU α N / 2 < topNode α N j then Real.exp (-topNode α N j) * topNode α N j ^ q else 0

/-- `T_l = Σ_(j=0)^N (−1)^j b_j x_j^l`. -/
def topAlternating (α : ℝ) (N l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (-1) ^ j * topRatio α N j * topNode α N j ^ l

/-- The Hankel matrix `((i + l + c)!)` for `0 ≤ i, l ≤ s`: `G` at `c = 0`, `G⁺` at `c = 2`. -/
def factorialHankel (s c : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i l => ((i.val + l.val + c).factorial : ℝ)

/-- Theorem B: the two-term endpoint asymptotic for every multiplicity `m` and every
exponent `0 < α < 1`, with `N = n + m`. -/
theorem endpoint_two_term (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + m) * (residual (onePow m) (q n)).eval (-1) -
          ((endpointLead m α (n + m) * (1 + endpointSecond m α / scaleU α (n + m)) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => endpointLead m α (n + m) *
          ((scaleU α (n + m) ^ 2)⁻¹ + (scaleL α (n + m))⁻¹) := by
  sorry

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
  sorry

/-- The second term for the cubic: with `N = n + 3`,
`(−1)^N r_n(−1) = (2/125) N^(1/5) + (6/125) N^(−1/5) + O(N^(−2/5))`. -/
theorem cubic_two_term :
    ForOptimal cubicWeight cubic fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) -
          (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) +
            (6 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ (-(2 / 5) : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- The case `s = 2`: `G⁻¹` explicitly, and `(G⁻¹G⁺G⁻¹)_(02) = 12`. -/
theorem laguerre_two :
    (factorialHankel 2 0)⁻¹ = !![3, -3, 1 / 2; -3, 5, -1; 1 / 2, -1, 1 / 4] ∧
    ((factorialHankel 2 0)⁻¹ * factorialHankel 2 2 * (factorialHankel 2 0)⁻¹) 0 2 = 12 := by
  sorry

/-! ## Supporting lemmas (Draft 3, Lemmas 7 to 14) -/

/-! ### Notation of the global setup -/

/-- `W_k = 1/ω_k` ("We write `d = \deg f`, `N = n + d`, `W_k = 1/\omega_k`"). -/
def recipWeight (ω : Weight) (k : ℕ) : ℝ := (ω k)⁻¹

/-- `S_N = \sum_{k=0}^N W_k` ("and `S_N = \sum_{k=0}^N W_k`"). The same sum as in
`ReciprocalDiverges`. -/
def partialSum (ω : Weight) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), recipWeight ω k

/-- Condition (28) with a named constant `C`: "`C^{-1}\omega_j \le \omega_k \le C\omega_j`
`(0 \le j \le k \le 2j+1)`", "with constant `C \ge 1`". This is the body of `Doubling`
with `C` exposed, so `Doubling ω ↔ ∃ C, DoublingConst ω C` holds by definition. The form
`ω_j ≤ C ω_k` is `C^{-1}ω_j ≤ ω_k` multiplied by `C > 0`. -/
def DoublingConst (ω : Weight) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ C * ω k ∧ ω k ≤ C * ω j

/-! ### Lemma 7: the space `E`, the inner product `⟨·,·⟩_W`, the representer `p` -/

/-- The function `k ↦ \cj{λ}^k k^h` on `{0,…,N}`, rendered on `Fin (N + 1)` with `k` read as
the natural number `k.val` ("spanned by `k \mapsto \cj{\lambda}^k k^h`"). Lean's `0 ^ 0 = 1`
matches the convention `k^0 = 1` at `k = 0`. -/
def zeroMode (N : ℕ) (z : ℂ) (h : ℕ) : Fin (N + 1) → ℂ :=
  fun k => (starRingEnd ℂ z) ^ k.val * ((k.val : ℕ) : ℂ) ^ h

/-- `E`: "the space of functions on `\{0,\dots,N\}` spanned by `k \mapsto \cj{\lambda}^k k^h`
with `0 \le h < m_\lambda`", over the distinct zeros `λ` of `f` with multiplicities
`m_λ = f.rootMultiplicity λ`. A non-root has multiplicity `0`, so `h < m_λ` already forces
`λ` to be a zero. Functions on `{0,…,N}` are `Fin (N + 1) → ℂ`. -/
def gramSpace (f : Poly) (N : ℕ) : Submodule ℂ (Fin (N + 1) → ℂ) :=
  Submodule.span ℂ {a | ∃ z : ℂ, ∃ h : ℕ, h < f.rootMultiplicity z ∧ a = zeroMode N z h}

/-- `⟨a, b⟩_W = \sum_{k=0}^N W_k\, a(k)\cj{b(k)}` ("Give `E` the inner product ..."). -/
def gramInner (ω : Weight) (N : ℕ) (a b : Fin (N + 1) → ℂ) : ℂ :=
  ∑ k : Fin (N + 1), ((recipWeight ω k.val : ℝ) : ℂ) * a k * starRingEnd ℂ (b k)

/-- `‖a‖_W = ⟨a, a⟩_W^{1/2} = (\sum_k W_k |a(k)|^2)^{1/2}`, the norm of `⟨·,·⟩_W`. -/
def gramNorm (ω : Weight) (N : ℕ) (a : Fin (N + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ k : Fin (N + 1), recipWeight ω k.val * ‖a k‖ ^ 2)

/-- `p` is the representer: "`p \in E` ... the vector with `\ip{p}{a}_W = \cj{a(0)}` for every
`a \in E`". -/
def IsRepresenter (ω : Weight) (f : Poly) (N : ℕ) (p : Fin (N + 1) → ℂ) : Prop :=
  p ∈ gramSpace f N ∧ ∀ a ∈ gramSpace f N, gramInner ω N p a = starRingEnd ℂ (a 0)

/-- The set `\{|a(0)|^2 : a \in E,\ \nrm{a}_W \le 1\}` whose supremum Lemma 7 names. -/
def evalSqSet (ω : Weight) (f : Poly) (N : ℕ) : Set ℝ :=
  {x | ∃ a ∈ gramSpace f N, gramNorm ω N a ≤ 1 ∧ x = ‖a 0‖ ^ 2}

/-- Restriction of a function on `ℕ` to `{0,…,N}`. -/
def restrictN (N : ℕ) (u : ℕ → ℂ) : Fin (N + 1) → ℂ := fun k => u k.val

/-! ### The circle-zero part `B` (standing text of the subsection) -/

/-- The distinct zeros of `f` (the roots multiset without repetition). -/
def zeroSet (f : Poly) : Finset ℂ := f.roots.toFinset

/-- "`\zeta_1, \dots, \zeta_P` be the zeros on `\T`": the distinct zeros of modulus one.
The index `j` of the text is the zero `ζ_j` itself. -/
def circleZeros (f : Poly) : Finset ℂ := (zeroSet f).filter fun z => ‖z‖ = 1

/-- The zeros "with `|\lambda| > 1`" (Lemma 13). -/
def exteriorZeros (f : Poly) : Finset ℂ := (zeroSet f).filter fun z => 1 < ‖z‖

/-- The polynomials `p_j` with "`\deg p_j < \mu_j`", where `μ_j` is the multiplicity of `ζ_j`;
`pj ζ` is the polynomial attached to the circle zero `ζ` (values off the circle zeros are
unused). `degree` is used so that `p_j = 0` (degree `⊥`) is allowed. -/
def CircleFamily (f : Poly) (pj : ℂ → Poly) : Prop :=
  ∀ ζ ∈ circleZeros f, (pj ζ).degree < ((f.rootMultiplicity ζ : ℕ) : WithBot ℕ)

/-- "`u(k) = \sum_j \cj{\zeta_j}^k p_j(k)`", as a function of every `k ∈ ℕ` (Lemma 11 uses
blocks `[a, a+L-1]` with arbitrary `a ≥ 0`, which the formula defines). -/
def circlePart (f : Poly) (pj : ℂ → Poly) (k : ℕ) : ℂ :=
  ∑ ζ ∈ circleZeros f, (starRingEnd ℂ ζ) ^ k * (pj ζ).eval (k : ℂ)

/-- "`B \subseteq E` their part: `u(k) = \sum_j \cj{\zeta_j}^k p_j(k)`, `\deg p_j < \mu_j`",
as functions on `{0,…,N}`. -/
def circleSpace (f : Poly) (N : ℕ) : Set (Fin (N + 1) → ℂ) :=
  {u | ∃ pj : ℂ → Poly, CircleFamily f pj ∧ u = restrictN N (circlePart f pj)}

/-! ### Lemma 11: `β_{jh}`, `σ(u, I)` and the block bound -/

/-- `β_{jh}` for `I = [a, a+L-1]`: "write `p_j(a + Lx) = \sum_h \beta_{jh} x^h`", i.e. the
`h`-th coefficient of `p_j(a + L X)`. -/
def blockBeta (pj : ℂ → Poly) (a L : ℕ) (ζ : ℂ) (h : ℕ) : ℂ :=
  ((pj ζ).comp (Polynomial.C (a : ℂ) + Polynomial.C (L : ℂ) * X)).coeff h

/-- `\sum_{j,h}|\beta_{jh}|^2`. Since `deg p_j < μ_j`, `β_{jh} = 0` for `h ≥ μ_j`, so the sum
over `h < μ_j` is the sum over all `h`. -/
def blockBetaSq (f : Poly) (pj : ℂ → Poly) (a L : ℕ) : ℝ :=
  ∑ ζ ∈ circleZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2

/-- "`\sigma(u,I) = \bigl(L^{-1}\sum_{k\in I}|u(k)|^2\bigr)^{1/2}`" for `I = [a, a+L-1]`,
which is `Finset.Ico a (a + L)`. -/
def blockRms (u : ℕ → ℂ) (a L : ℕ) : ℝ :=
  Real.sqrt ((L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico a (a + L), ‖u k‖ ^ 2)

/-- The conclusion of Lemma 11 for given `L_0`, `c`, `C`: for all `L ≥ L_0`, all `a ≥ 0` and
all `u ∈ B` (given by its polynomials `p_j`),
"`\frac{1}{L}\sum_{k\in I}|u(k)|^2 \ge c\sum_{j,h}|\beta_{jh}|^2`", and if `a ≤ 2L` then
"`|p_j(0)|`, `\sup_{k\in I}|p_j(k)|`, and `L\sup_{k\in I}|p_j(k+1) - p_j(k)|` are each bounded
by `C\,\sigma(u,I)`". A bound on a supremum over the finite set `I` is a bound on each term. -/
def BlockGramBound (f : Poly) (L0 : ℕ) (c C : ℝ) : Prop :=
  ∀ L : ℕ, L0 ≤ L → ∀ a : ℕ, ∀ pj : ℂ → Poly, CircleFamily f pj →
    c * blockBetaSq f pj a L ≤
        1 / (L : ℝ) * (∑ k ∈ Finset.Ico a (a + L), ‖circlePart f pj k‖ ^ 2) ∧
    (a ≤ 2 * L → ∀ ζ ∈ circleZeros f,
      ‖(pj ζ).eval 0‖ ≤ C * blockRms (circlePart f pj) a L ∧
      (∀ k ∈ Finset.Ico a (a + L),
        ‖(pj ζ).eval (k : ℂ)‖ ≤ C * blockRms (circlePart f pj) a L) ∧
      (∀ k ∈ Finset.Ico a (a + L),
        (L : ℝ) * ‖(pj ζ).eval ((k + 1 : ℕ) : ℂ) - (pj ζ).eval (k : ℂ)‖ ≤
          C * blockRms (circlePart f pj) a L))

/-! ### Lemma 12: the dyadic blocks, `μ(I)`, `L(I)`, `H_j(I)` -/

/-- One step of the procedure "while `M \ge 2L_0` remove the block `[\lfloor M/2\rfloor + 1, M]`
and replace `M` by `\lfloor M/2\rfloor`; keep the rest `[0, M]` as a last block". A block is
the pair `(lo, hi)` of the integer interval `[lo, hi]`. The first argument is fuel. -/
def dyadicBlocksAux (L0 : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, M => [(0, M)]
  | fuel + 1, M =>
    if 2 * L0 ≤ M then (M / 2 + 1, M) :: dyadicBlocksAux L0 fuel (M / 2) else [(0, M)]

/-- The blocks of Lemma 12, "starting from `M = N`". For `L_0 ≥ 1` each removal halves
`M ≥ 2`, so at most `log₂ N ≤ N` removals happen and fuel `N` never runs out before the
loop stops (when fuel reaches `0`, `M = 0 < 2L_0`). Lemma 12 uses it only with `L_0 ≥ 2`. -/
def dyadicBlocks (L0 N : ℕ) : List (ℕ × ℕ) := dyadicBlocksAux L0 N N

/-- "`\mu(I) = \sum_{k\in I} W_k`" for `I = [lo, hi]`. -/
def blockMass (ω : Weight) (I : ℕ × ℕ) : ℝ := ∑ k ∈ Finset.Icc I.1 I.2, recipWeight ω k

/-- "`L(I)` is the length of `I`": `hi + 1 - lo` integers. -/
def blockLength (I : ℕ × ℕ) : ℝ := ((I.2 + 1 - I.1 : ℕ) : ℝ)

/-- `\sup_I |p_j|` over the finite block `I = [lo, hi]` (a maximum; taken in `NNReal`, which
has a bottom element, then cast to `ℝ`). -/
def blockSupAbs (p : Poly) (I : ℕ × ℕ) : ℝ :=
  (((Finset.Icc I.1 I.2).sup fun k => ‖p.eval (k : ℂ)‖₊ : NNReal) : ℝ)

/-- `\sup_I|p_j(k+1)-p_j(k)|` over the finite block `I = [lo, hi]`. -/
def blockSupDiff (p : Poly) (I : ℕ × ℕ) : ℝ :=
  (((Finset.Icc I.1 I.2).sup fun k =>
      ‖p.eval ((k + 1 : ℕ) : ℂ) - p.eval (k : ℂ)‖₊ : NNReal) : ℝ)

/-! ### Lemma 13: the exterior part, `γ_{λh}`, `|γ|`, `ρ`, `H` -/

/-- An element `e` of "the part of `E` spanned by the zeros with `|\lambda| > 1`, written as
`e(N - t) = \sum_{\lambda,h} \gamma_{\lambda h} t^h \cj{\lambda}^{-t}`", with `h < m_λ` and
`t = N - k`. For fixed `N` these functions span the same space as `k ↦ \cj{λ}^k k^h`
(`|λ| > 1`, `h < m_λ`), so ranging over all `γ` ranges over that part. -/
def exteriorPart (f : Poly) (N : ℕ) (γ : ℂ → ℕ → ℂ) : Fin (N + 1) → ℂ := fun k =>
  ∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z),
    γ z h * ((N - k.val : ℕ) : ℂ) ^ h * (starRingEnd ℂ z)⁻¹ ^ (N - k.val)

/-- `|γ|`, the Euclidean norm of the coordinate vector `(γ_{λh})_{|λ|>1, h<m_λ}`. -/
def gammaNorm (f : Poly) (γ : ℂ → ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z), ‖γ z h‖ ^ 2)

/-- "`\rho = \max |\lambda|^{-1}`" over the zeros with `|λ| > 1` (taken in `NNReal`). -/
def exteriorRho (f : Poly) : ℝ :=
  (((exteriorZeros f).sup fun z => ‖z‖₊⁻¹ : NNReal) : ℝ)

/-- "`H` the largest multiplicity" of the zeros with `|λ| > 1`. It names a proof quantity and
enters no claim of Lemma 13. -/
def exteriorMaxMult (f : Poly) : ℕ := (exteriorZeros f).sup fun z => f.rootMultiplicity z

/-! ### The eight lemmas -/

/-- **Lemma 7 (Gram representation).** "Let `f` have distinct zeros `\lambda` with
multiplicities `m_\lambda`, and let `E` be the space of functions on `\{0,\dots,N\}` spanned by
`k \mapsto \cj{\lambda}^k k^h` with `0 \le h < m_\lambda`. Give `E` the inner product
`\ip{a}{b}_W = \sum_{k=0}^N W_k\, a(k)\cj{b(k)}`, and let `p \in E` be the vector with
`\ip{p}{a}_W = \cj{a(0)}` for every `a \in E`. Then `[z^k] r_n = W_k\, p(k)` `(0 \le k \le N)`,
`\nrm{r_n}_\omega^2 = r_n(0) = p(0) = \sup_{a\in E,\ \nrm{a}_W \le 1} |a(0)|^2`."

* Hypotheses: only the global setup (positive weights with `ω_0 = 1`; `f` nonzero with no
  zero in `\D`); the lemma states no condition on `ω`.
* `r_n` is the residual of every optimal sequence (`ForOptimal`, which also records that one
  exists); `n` is arbitrary and `N = n + d` with `d = f.natDegree`.
* "the vector `p`": its existence is stated, and the claims hold for every such `p` (they
  force `p(k) = ω_k [z^k] r_n`, so `p` is unique, as "the" presupposes).
* `‖r_n‖²_ω` is `energy ω r_n` (real), compared with the complex `r_n(0)` through `ℝ → ℂ`.
* "`= \sup`" is `IsLUB` of the set `{|a(0)|² : a ∈ E, ‖a‖_W ≤ 1}` at `‖r_n‖²_ω`; with the
  equalities of the chain this is `p(0) = sup`, and `IsLUB` avoids the junk value of `sSup`
  on unbounded sets. -/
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
  sorry

/-- **Lemma 8 (Necessity at a circle zero).** "Let `\omega` be any weight. If `f(\zeta) = 0`
for some `\zeta \in \T`, then `r_n(0) \ge 1/S_N` for every `n`. If moreover
`\sum_k 1/\omega_k < \infty`, compact convergence for `f` fails on `K = \{0\}`."

* "any weight": a weight of the global setup (positive, `ω_0 = 1`), with none of (1), (28) or
  divergence; `f` carries the global assumptions (nonzero, no zero in `\D`).
* `r_n(0) ≥ 1/S_N` compares a complex number with a real one, so it is read as in the
  complex order (`open scoped ComplexOrder`): `r_n(0)` is real and its real part is
  `≥ 1/S_N`, with `N = n + d`.
* `\sum_k 1/\omega_k < \infty` for positive terms is `Summable (fun k => (ω k)⁻¹)`.
* "fails on `K = \{0\}`": `\sup_K |r_n| \to 0` is false for `K = {0}`, i.e. the residuals do
  not tend uniformly to `0` on `{0}`; stated for every optimal sequence. -/
theorem lemma8_necessity (ω : Weight) (f : Poly) (hω : NormalizedPositive ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) :
    ForOptimal ω f fun q =>
      (∀ n : ℕ, ((residual f (q n)).eval 0).im = 0 ∧
        1 / partialSum ω (n + f.natDegree) ≤ ((residual f (q n)).eval 0).re) ∧
      (Summable (fun k => (ω k)⁻¹) →
        ¬ TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop
          ({0} : Set ℂ)) := by
  sorry

/-- **Lemma 9 (Polynomial growth under (28)).** "Under \BMS{} with constant `C`,
`C^{-1}\omega_{\lfloor k/2\rfloor} \le \omega_k \le C\omega_{\lfloor k/2\rfloor}` for every
`k`, and both `W_k/W_N` and `W_N/W_k` are at most `C^{2}(N+1)^{2\log_2 C}` for
`0 \le k \le N`. On the terminal block `\lfloor N/2\rfloor < k \le N`,
`C^{-2} \le W_k/W_N \le C^2`."

* "with constant `C`": `C` is a fixed constant for which (28) holds (`DoublingConst ω C`,
  which includes `C ≥ 1` as in the text's "with constant `C \ge 1`"); the claims are for that
  `C`.
* The lemma does not involve `f`; `N` ranges over all of `ℕ` (for constant `f`, `N = n`
  takes every value).
* `\log_2` is `Real.logb 2` and the power is the real power `rpow`; `\lfloor k/2\rfloor` is
  natural division `k / 2`; `W_k = 1/ω_k` is `recipWeight`.
* Positivity and `ω_0 = 1` come from the global setup. -/
theorem lemma9_polynomial_growth (ω : Weight) (hω : NormalizedPositive ω) (C : ℝ)
    (hC : DoublingConst ω C) :
    (∀ k : ℕ, C⁻¹ * ω (k / 2) ≤ ω k ∧ ω k ≤ C * ω (k / 2)) ∧
    (∀ N k : ℕ, k ≤ N →
      recipWeight ω k / recipWeight ω N ≤ C ^ 2 * ((N : ℝ) + 1) ^ (2 * Real.logb 2 C) ∧
      recipWeight ω N / recipWeight ω k ≤ C ^ 2 * ((N : ℝ) + 1) ^ (2 * Real.logb 2 C)) ∧
    (∀ N k : ℕ, N / 2 < k → k ≤ N →
      (C ^ 2)⁻¹ ≤ recipWeight ω k / recipWeight ω N ∧
      recipWeight ω k / recipWeight ω N ≤ C ^ 2) := by
  sorry

/-- **Lemma 10 (No zero on the circle).** "Let `\omega` satisfy \BMS. If `f` is nonconstant
and has no zero on `\T`, then `\sup_{|z|\le 1}|r_n(z)| \to 0` exponentially fast."

* Hypotheses: (28) (`Doubling`), `f` nonconstant (`0 < f.natDegree`), no zero on `\T`, and the
  global setup only; not (1) and not `S_N → ∞`.
* "exponentially fast": `∃ C, ∃ ρ ∈ (0, 1), ∀ n, \sup_{|z| \le 1}|r_n(z)| \le C ρ^n`. With
  `C` free this is the same as an eventual bound, and `ρ > 0` loses nothing against
  `ρ ≥ 0`. The bound on the supremum is a bound at every `z` with `‖z‖ ≤ 1`; it gives the
  convergence to `0`.
* `C` and `ρ` may depend on the optimal sequence (it is unique) but not on `n` or `z`; the
  claim is for every optimal sequence. -/
theorem lemma10_no_circle_zero (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f) (hnc : 0 < f.natDegree)
    (hb : NoBoundaryZero f) :
    ForOptimal ω f fun q => ∃ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(residual f (q n)).eval z‖ ≤ C * ρ ^ n := by
  sorry

/-- **Lemma 11 (Gram bound on a block).** "For an interval `I = [a, a+L-1]` of integers
write `p_j(a + Lx) = \sum_h \beta_{jh} x^h`. There are `L_0 \ge 2` and `c > 0` such that for
all `L \ge L_0`, all `a \ge 0` and all `u \in B`,
`\frac{1}{L}\sum_{k\in I}|u(k)|^2 \ge c\sum_{j,h}|\beta_{jh}|^2`. If moreover `a \le 2L`,
then `|p_j(0)|`, `\sup_{k\in I}|p_j(k)|`, and `L\sup_{k\in I}|p_j(k+1) - p_j(k)|` are each
bounded by `C\,\sigma(u,I)`, where
`\sigma(u,I) = \bigl(L^{-1}\sum_{k\in I}|u(k)|^2\bigr)^{1/2}`."

* Hypotheses: the subsection's standing assumptions "(1) and \BMS{} hold, `f` has a zero on
  `\T`, `S_N \to \infty`", with the global setup.
* Quantifiers: `∃ L_0 ≥ 2, ∃ c > 0, ∃ C > 0` (constants depending only on `f` and `ω`, per
  "`C, c > 0` depend only on `f` and `ω`"), then `∀ L ≥ L_0, ∀ a, ∀ u ∈ B`; see
  `BlockGramBound`.
* `u ∈ B` is given through its polynomials `p_j` (`CircleFamily`), and the claim is for every
  such family; `u` is the formula `circlePart`, defined at every `k ∈ I`.
* "If moreover `a ≤ 2L`": the three bounds for every circle zero `ζ_j`; each supremum over
  the finite set `I` is bounded termwise. -/
theorem lemma11_block_gram_bound (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ∃ L0 : ℕ, 2 ≤ L0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ BlockGramBound f L0 c C := by
  sorry

/-- **Lemma 12 (Dyadic blocks).** "Let `N \ge L_0`. Starting from `M = N`, while `M \ge 2L_0`
remove the block `[\lfloor M/2\rfloor + 1, M]` and replace `M` by `\lfloor M/2\rfloor`; keep the
rest `[0, M]` as a last block. Put `\mu(I) = \sum_{k\in I} W_k`. Then for every `u \in B`,
`S_N|u(0)|^2 \le C\nrm{u}_W^2`, `\sum_I \mu(I)\, H_j(I) \le C S_N^{1/2}\nrm{u}_W`, where
`H_j(I)` is `\sup_I |p_j|` or `L(I)\sup_I|p_j(k+1)-p_j(k)|`, `L(I)` is the length of `I`, and
the sums run over the blocks."

* Hypotheses: the subsection's standing assumptions, as in Lemma 11.
* `L_0` is the constant of Lemma 11: the claim is made for every `L_0 ≥ 2` for which Lemma 11's
  conclusion holds (with some `c, C₁ > 0`), so it holds whichever `L_0` Lemma 11 supplied.
* Quantifiers: then `∃ C > 0` (depending on `f`, `ω`, and that `L_0`), `∀ N ≥ L_0`,
  `∀ u ∈ B` (given by its `p_j`), and for every circle zero `ζ_j` both choices of `H_j`.
* The blocks are `dyadicBlocks L_0 N`; `\nrm{u}_W` is over `{0,…,N}`; `S_N^{1/2}` is the real
  power `1/2`; each block supremum is a maximum over a finite block. -/
theorem lemma12_dyadic_blocks (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ∀ L0 : ℕ, 2 ≤ L0 → (∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ BlockGramBound f L0 c C₁) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, L0 ≤ N → ∀ pj : ℂ → Poly, CircleFamily f pj →
        partialSum ω N * ‖circlePart f pj 0‖ ^ 2 ≤
          C * gramNorm ω N (restrictN N (circlePart f pj)) ^ 2 ∧
        ∀ ζ ∈ circleZeros f,
          ((dyadicBlocks L0 N).map fun I => blockMass ω I * blockSupAbs (pj ζ) I).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) * gramNorm ω N (restrictN N (circlePart f pj)) ∧
          ((dyadicBlocks L0 N).map fun I =>
              blockMass ω I * (blockLength I * blockSupDiff (pj ζ) I)).sum ≤
            C * partialSum ω N ^ (1 / 2 : ℝ) *
              gramNorm ω N (restrictN N (circlePart f pj)) := by
  sorry

/-- **Lemma 13 (Exterior zeros).** "Let `e` lie in the part of `E` spanned by the zeros with
`|\lambda| > 1`, written as `e(N - t) = \sum_{\lambda,h} \gamma_{\lambda h} t^h
\cj{\lambda}^{-t}` (so `e = 0` if `f` has no zero outside `\cD`), and when there are such
zeros let `\rho = \max |\lambda|^{-1} < 1` and `H` the largest multiplicity. For large `N`:
(1) `c\,W_N^{1/2}|\gamma| \le \nrm{e}_W \le C W_N^{1/2}|\gamma|` and
`\sum_k W_k|e(k)| \le C W_N|\gamma|`; (2) `|\ip{u}{e}_W| \le C N^{-1/2}\nrm{u}_W\nrm{e}_W` for
`u \in B`; (3) `\nrm{u}_W, \nrm{e}_W \le 2\nrm{u + e}_W`, and the norm of evaluation at `0` on
`E` is at most `C S_N^{-1/2}`."

* Hypotheses: the subsection's standing assumptions, as in Lemma 11.
* "`\rho = \max |\lambda|^{-1} < 1`" is kept as the claim that `ρ < 1` when exterior zeros
  exist; `H` enters no claim.
* "For large `N`": `∃ c > 0, ∃ C > 0, ∃ N₀, ∀ N ≥ N₀` (constants depending only on `f`, `ω`),
  then for every `e` (every coordinate vector `γ`) and every `u ∈ B` (every family `p_j`).
* `|γ|` is the Euclidean norm of `(γ_{λh})` (any fixed norm is equivalent up to constants
  depending only on `f`); `W_N^{1/2}`, `N^{-1/2}`, `S_N^{-1/2}` are real powers.
* "the norm of evaluation at `0` on `E` is at most `X`" is `|a(0)| ≤ X ‖a‖_W` for all
  `a ∈ E`. -/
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
  sorry

/-- **Lemma 14 (Convergence away from the circle zeros).** "Under the standing assumptions of
this subsection, `\sup_K|r_n| \to 0` for every nonempty compact
`K \subseteq \cD\smallsetminus Z(f)`."

* Hypotheses: the subsection's standing assumptions "(1) and \BMS{} hold, `f` has a zero on
  `\T`, `S_N \to \infty`" (`NormalizedPositive`, `AdjacentRatio`, `Doubling`, a zero on the
  circle, `ReciprocalDiverges`), with the global setup (`f ≠ 0`, no zero in `\D`).
  `S_N → ∞` along `N = n + d` is `ReciprocalDiverges`.
* `\sup_K|r_n| \to 0` is uniform convergence of `r_n` to `0` on `K`; `K ⊆ \cD ∖ Z(f)` is
  `‖z‖ ≤ 1 ∧ f(z) ≠ 0` on `K`; nonemptiness is kept as printed.
* Stated for every optimal sequence (`ForOptimal`). -/
theorem lemma14_convergence_off_circle_zeros (ω : Weight) (f : Poly)
    (hω : NormalizedPositive ω) (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0)
    (hS : ReciprocalDiverges ω) :
    ForOptimal ω f fun q => ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      (∀ z ∈ K, ‖z‖ ≤ 1 ∧ f.eval z ≠ 0) →
        TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop K := by
  sorry

end OptimalApproximantsOq6MultipleZeros
