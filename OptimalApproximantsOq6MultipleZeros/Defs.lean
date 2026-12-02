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

end OptimalApproximantsOq6MultipleZeros
