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

/-! Palomar challenge: the frozen statements of `OptimalApproximantsOq6MultipleZeros/Spec.lean`
(all 24 theorems), with the Spec definitions inlined so the file imports Mathlib only.
Documentation of every definition and theorem is in `Spec.lean`. -/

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

def CubicAsymptotic (q : ℕ → Poly) : Prop :=
  Tendsto (fun n =>
    let N : ℕ := n + 3
    (-1 : ℂ) ^ N * (residual cubic (q n)).eval (-1) /
      (((2 / 125 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1)

theorem cyclic_cubic_counterexample :
  NormalizedPositive cubicWeight ∧ Antitone cubicWeight ∧ SqrtWindow cubicWeight ∧
    ReciprocalDiverges cubicWeight ∧ Cyclic cubicWeight cubic ∧
    ForOptimal cubicWeight cubic fun q =>
      CubicAsymptotic q ∧ Tendsto (fun n => wienerNorm (residual cubic (q n))) atTop atTop := by
  sorry

theorem optimal_existsUnique (f : Poly) (hf : f ≠ 0) :
    Function.Injective (fun p : Poly => p * f) ∧
    ∀ (ω : Weight), NormalizedPositive ω → ∀ n : ℕ, ∃! q : Poly, IsOptimal ω f n q := by sorry

theorem all_polynomials_criterion (ω : Weight) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) :
    ((∀ f : Poly, f ≠ 0 → NoInteriorZero f → ForOptimal ω f (CompactConvergence f)) ↔
      ReciprocalDiverges ω) ∧
    (ForOptimal ω (1 - X) (CompactConvergence (1 - X)) → ReciprocalDiverges ω) := by sorry

theorem power_weight_criterion (a : ℝ) (f : Poly) (hf : f ≠ 0) (hi : NoInteriorZero f) :
    ForOptimal (fun k => ((k : ℝ) + 1) ^ a) f fun q =>
      CompactConvergence f q ↔ NoBoundaryZero f ∨ a ≤ 1 := by sorry

theorem cubic_residual_consequences :
    ForOptimal cubicWeight cubic fun q =>
      (∀ n, ((residual cubic (q n)).eval (-1)).im = 0) ∧
      Tendsto (fun n => ‖(residual cubic (q n)).eval (-1)‖) atTop atTop ∧
      Tendsto (fun n => Real.sqrt (energy cubicWeight (residual cubic (q n)))) atTop (𝓝 0) := by
  sorry

theorem cubic_weight_fails_doubling :
    (∀ j : ℕ, cubicWeight j / cubicWeight (2 * j) =
      Real.exp (((2 : ℝ) ^ (2 / 5 : ℝ) - 1) * (j : ℝ) ^ (2 / 5 : ℝ))) ∧
    (∀ C : ℝ, ∃ j : ℕ, C < cubicWeight j / cubicWeight (2 * j)) ∧ ¬ Doubling cubicWeight := by sorry

theorem zero_admissible_and_residual_converges_on_empty :
    (∀ n : ℕ, (0 : Poly).natDegree ≤ n) ∧
    ∀ (f : Poly) (q : ℕ → Poly),
      TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0)
        atTop (∅ : Set ℂ) := by sorry

def stretchedWeight (α : ℝ) (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ α))

def onePow (m : ℕ) : Poly := (1 - X) ^ m

def scaleU (α : ℝ) (N : ℕ) : ℝ := α * (N : ℝ) ^ α

def scaleL (α : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 - α) / α

def endpointLead (m : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  (-1) ^ (m - 1) * α ^ m * (N : ℝ) ^ ((m : ℝ) * α - 1) / (2 * ((m - 1).factorial : ℝ))

def endpointSecond (m : ℕ) (α : ℝ) : ℝ :=
  (m : ℝ) * ((1 - α) * (3 * (m : ℝ) - 1) / 2 - ((m : ℝ) - 1))

def topExponent (α : ℝ) (N j : ℕ) : ℝ := (N : ℝ) ^ α - ((N : ℝ) - (j : ℝ)) ^ α

def topRatio (α : ℝ) (N j : ℕ) : ℝ := Real.exp (-topExponent α N j)

def topNode (α : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / scaleL α N

def topMoment (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑ j ∈ Finset.range (N + 1), topRatio α N j * topNode α N j ^ q

def expMoment (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑' j : ℕ, Real.exp (-topNode α N j) * topNode α N j ^ q

def expTail (α : ℝ) (N q : ℕ) : ℝ :=
  (scaleL α N)⁻¹ * ∑' j : ℕ,
    if scaleU α N / 2 < topNode α N j then Real.exp (-topNode α N j) * topNode α N j ^ q else 0

def topAlternating (α : ℝ) (N l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (-1) ^ j * topRatio α N j * topNode α N j ^ l

def factorialHankel (s c : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun i l => ((i.val + l.val + c).factorial : ℝ)

theorem endpoint_two_term (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + m) * (residual (onePow m) (q n)).eval (-1) -
          ((endpointLead m α (n + m) * (1 + endpointSecond m α / scaleU α (n + m)) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => endpointLead m α (n + m) *
          ((scaleU α (n + m) ^ 2)⁻¹ + (scaleL α (n + m))⁻¹) := by
  sorry

theorem threshold (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ForOptimal (stretchedWeight α) (onePow m) fun q =>
      (CompactConvergence (onePow m) q ↔ (m : ℝ) * α < 1) ∧
      (1 < (m : ℝ) * α →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop atTop) ∧
      ((m : ℝ) * α = 1 →
        Tendsto (fun n => ‖(residual (onePow m) (q n)).eval (-1)‖) atTop
          (𝓝 (α ^ m / (2 * ((m - 1).factorial : ℝ))))) := by
  sorry

theorem cubic_two_term :
    ForOptimal cubicWeight cubic fun q =>
      (fun n : ℕ => (-1 : ℂ) ^ (n + 3) * (residual cubic (q n)).eval (-1) -
          (((2 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (1 / 5 : ℝ) +
            (6 / 125 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) : ℝ) : ℂ))
        =O[atTop] fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ (-(2 / 5) : ℝ) := by
  sorry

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

theorem moments (α : ℝ) (hα : 0 < α) (hα' : α < 1) (q : ℕ) :
    (∀ N : ℕ, 1 ≤ N →
      |expMoment α N q - (q.factorial : ℝ)| ≤ 2 * (q.factorial : ℝ) / scaleL α N) ∧
    (fun N : ℕ => expTail α N q) =O[atTop]
      (fun N : ℕ => scaleU α N ^ q * Real.exp (-(scaleU α N / 2))) ∧
    (fun N : ℕ => topMoment α N q -
        ((q.factorial : ℝ) - (1 - α) * ((q + 2).factorial : ℝ) / (2 * scaleU α N))) =O[atTop]
      (fun N : ℕ => (scaleU α N ^ 2)⁻¹ + (scaleL α N)⁻¹) := by
  sorry

theorem alternating (α : ℝ) (hα : 0 < α) (hα' : α < 1) (l : ℕ) :
    (∀ N : ℕ, 20 ≤ N → 1 ≤ scaleU α N → ∀ B : ℝ,
      (∀ x : ℝ, scaleU α N / 2 - 1 ≤ x → x ^ l * Real.exp (-x) ≤ B) →
      |topAlternating α N l - (if l = 0 then 1 / 2 else 0)| ≤
        (2 + 37 * (l.factorial : ℝ)) / (4 * scaleL α N) + ((N : ℝ) + 2) * B) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, scaleU α N / 2 - 1 ≤ x →
      ((N : ℝ) + 2) * (x ^ l * Real.exp (-x)) ≤ C * Real.exp (-(scaleU α N / 3)) := by
  sorry

theorem laguerre_entries (s : ℕ) :
    (∀ (c : ℕ) (i l : Fin (s + 1)), factorialHankel s c i l =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (i.val + l.val + c) * Real.exp (-x)) ∧
    (factorialHankel s 0)⁻¹ 0 (Fin.last s) = (-1) ^ s / (s.factorial : ℝ) ∧
    (∀ i : Fin (s + 1), i.val + 1 = s →
      (factorialHankel s 0)⁻¹ 0 i = (-1) ^ (s - 1) * ((s : ℝ) + 1) / ((s - 1).factorial : ℝ)) ∧
    ((factorialHankel s 0)⁻¹ * factorialHankel s 2 * (factorialHankel s 0)⁻¹) 0 (Fin.last s) =
      (-1) ^ s * ((s : ℝ) + 1) * (3 * (s : ℝ) + 2) / (s.factorial : ℝ) := by
  sorry

theorem laguerre_two :
    (factorialHankel 2 0)⁻¹ = !![3, -3, 1 / 2; -3, 5, -1; 1 / 2, -1, 1 / 4] ∧
    ((factorialHankel 2 0)⁻¹ * factorialHankel 2 2 * (factorialHankel 2 0)⁻¹) 0 2 = 12 := by
  sorry

def recipWeight (ω : Weight) (k : ℕ) : ℝ := (ω k)⁻¹

def partialSum (ω : Weight) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), recipWeight ω k

def DoublingConst (ω : Weight) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ j k : ℕ, j ≤ k → k ≤ 2 * j + 1 → ω j ≤ C * ω k ∧ ω k ≤ C * ω j

def zeroMode (N : ℕ) (z : ℂ) (h : ℕ) : Fin (N + 1) → ℂ :=
  fun k => (starRingEnd ℂ z) ^ k.val * ((k.val : ℕ) : ℂ) ^ h

def gramSpace (f : Poly) (N : ℕ) : Submodule ℂ (Fin (N + 1) → ℂ) :=
  Submodule.span ℂ {a | ∃ z : ℂ, ∃ h : ℕ, h < f.rootMultiplicity z ∧ a = zeroMode N z h}

def gramInner (ω : Weight) (N : ℕ) (a b : Fin (N + 1) → ℂ) : ℂ :=
  ∑ k : Fin (N + 1), ((recipWeight ω k.val : ℝ) : ℂ) * a k * starRingEnd ℂ (b k)

def gramNorm (ω : Weight) (N : ℕ) (a : Fin (N + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ k : Fin (N + 1), recipWeight ω k.val * ‖a k‖ ^ 2)

def IsRepresenter (ω : Weight) (f : Poly) (N : ℕ) (p : Fin (N + 1) → ℂ) : Prop :=
  p ∈ gramSpace f N ∧ ∀ a ∈ gramSpace f N, gramInner ω N p a = starRingEnd ℂ (a 0)

def evalSqSet (ω : Weight) (f : Poly) (N : ℕ) : Set ℝ :=
  {x | ∃ a ∈ gramSpace f N, gramNorm ω N a ≤ 1 ∧ x = ‖a 0‖ ^ 2}

def restrictN (N : ℕ) (u : ℕ → ℂ) : Fin (N + 1) → ℂ := fun k => u k.val

def zeroSet (f : Poly) : Finset ℂ := f.roots.toFinset

def circleZeros (f : Poly) : Finset ℂ := (zeroSet f).filter fun z => ‖z‖ = 1

def exteriorZeros (f : Poly) : Finset ℂ := (zeroSet f).filter fun z => 1 < ‖z‖

def CircleFamily (f : Poly) (pj : ℂ → Poly) : Prop :=
  ∀ ζ ∈ circleZeros f, (pj ζ).degree < ((f.rootMultiplicity ζ : ℕ) : WithBot ℕ)

def circlePart (f : Poly) (pj : ℂ → Poly) (k : ℕ) : ℂ :=
  ∑ ζ ∈ circleZeros f, (starRingEnd ℂ ζ) ^ k * (pj ζ).eval (k : ℂ)

def circleSpace (f : Poly) (N : ℕ) : Set (Fin (N + 1) → ℂ) :=
  {u | ∃ pj : ℂ → Poly, CircleFamily f pj ∧ u = restrictN N (circlePart f pj)}

def blockBeta (pj : ℂ → Poly) (a L : ℕ) (ζ : ℂ) (h : ℕ) : ℂ :=
  ((pj ζ).comp (Polynomial.C (a : ℂ) + Polynomial.C (L : ℂ) * X)).coeff h

def blockBetaSq (f : Poly) (pj : ℂ → Poly) (a L : ℕ) : ℝ :=
  ∑ ζ ∈ circleZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity ζ), ‖blockBeta pj a L ζ h‖ ^ 2

def blockRms (u : ℕ → ℂ) (a L : ℕ) : ℝ :=
  Real.sqrt ((L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico a (a + L), ‖u k‖ ^ 2)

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

def dyadicBlocksAux (L0 : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, M => [(0, M)]
  | fuel + 1, M =>
    if 2 * L0 ≤ M then (M / 2 + 1, M) :: dyadicBlocksAux L0 fuel (M / 2) else [(0, M)]

def dyadicBlocks (L0 N : ℕ) : List (ℕ × ℕ) := dyadicBlocksAux L0 N N

def blockMass (ω : Weight) (I : ℕ × ℕ) : ℝ := ∑ k ∈ Finset.Icc I.1 I.2, recipWeight ω k

def blockLength (I : ℕ × ℕ) : ℝ := ((I.2 + 1 - I.1 : ℕ) : ℝ)

def blockSupAbs (p : Poly) (I : ℕ × ℕ) : ℝ :=
  (((Finset.Icc I.1 I.2).sup fun k => ‖p.eval (k : ℂ)‖₊ : NNReal) : ℝ)

def blockSupDiff (p : Poly) (I : ℕ × ℕ) : ℝ :=
  (((Finset.Icc I.1 I.2).sup fun k =>
      ‖p.eval ((k + 1 : ℕ) : ℂ) - p.eval (k : ℂ)‖₊ : NNReal) : ℝ)

def exteriorPart (f : Poly) (N : ℕ) (γ : ℂ → ℕ → ℂ) : Fin (N + 1) → ℂ := fun k =>
  ∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z),
    γ z h * ((N - k.val : ℕ) : ℂ) ^ h * (starRingEnd ℂ z)⁻¹ ^ (N - k.val)

def gammaNorm (f : Poly) (γ : ℂ → ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ z ∈ exteriorZeros f, ∑ h ∈ Finset.range (f.rootMultiplicity z), ‖γ z h‖ ^ 2)

def exteriorRho (f : Poly) : ℝ :=
  (((exteriorZeros f).sup fun z => ‖z‖₊⁻¹ : NNReal) : ℝ)

def exteriorMaxMult (f : Poly) : ℕ := (exteriorZeros f).sup fun z => f.rootMultiplicity z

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

theorem lemma8_necessity (ω : Weight) (f : Poly) (hω : NormalizedPositive ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) :
    ForOptimal ω f fun q =>
      (∀ n : ℕ, ((residual f (q n)).eval 0).im = 0 ∧
        1 / partialSum ω (n + f.natDegree) ≤ ((residual f (q n)).eval 0).re) ∧
      (Summable (fun k => (ω k)⁻¹) →
        ¬ TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop
          ({0} : Set ℂ)) := by
  sorry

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

theorem lemma10_no_circle_zero (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f) (hnc : 0 < f.natDegree)
    (hb : NoBoundaryZero f) :
    ForOptimal ω f fun q => ∃ C : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(residual f (q n)).eval z‖ ≤ C * ρ ^ n := by
  sorry

theorem lemma11_block_gram_bound (ω : Weight) (f : Poly) (hω : NormalizedPositive ω)
    (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0) (hi : NoInteriorZero f)
    (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0) (hS : ReciprocalDiverges ω) :
    ∃ L0 : ℕ, 2 ≤ L0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ BlockGramBound f L0 c C := by
  sorry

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

theorem lemma14_convergence_off_circle_zeros (ω : Weight) (f : Poly)
    (hω : NormalizedPositive ω) (ha : AdjacentRatio ω) (hd : Doubling ω) (hf : f ≠ 0)
    (hi : NoInteriorZero f) (hζ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f.eval ζ = 0)
    (hS : ReciprocalDiverges ω) :
    ForOptimal ω f fun q => ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      (∀ z ∈ K, ‖z‖ ≤ 1 ∧ f.eval z ≠ 0) →
        TendstoUniformlyOn (fun n z => (residual f (q n)).eval z) (fun _ => 0) atTop K := by
  sorry

end OptimalApproximantsOq6MultipleZeros
