# Optimal polynomial approximants with repeated zeros

## Definitions

Let ω be a sequence of positive real numbers with ω₀ = 1. For a
complex polynomial g(z) = ∑gₖzᵏ, put ‖g‖²ω = ∑ωₖ|gₖ|². For a nonzero
complex polynomial f and an integer n ≥ 0, qₙ is the unique polynomial
of degree at most n minimizing ‖1 − qf‖ω. The zero polynomial is
admissible. The minimum exists by finite-dimensional orthogonal
projection, and multiplication by f is injective. Write rₙ = 1 − qₙf.

## CA01. Convergence under a doubling condition

**CA01 answers OQ6 under the doubling condition (BMS (28)).**
Assume ωₖ/ωₖ₊₁ → 1 and there is a constant C ≥ 1 such that
C⁻¹ωⱼ ≤ ωₖ ≤ Cωⱼ for all integers j ≥ 0 and j ≤ k ≤ 2j+1.
Let f be any nonzero complex polynomial with no zero in the open unit
disk. Both boundary and exterior zeros may have arbitrary multiplicity.
Then the following statements are equivalent.

1. For every nonempty compact K ⊆ {z ∈ ℂ : |z| ≤ 1 and f(z) ≠ 0},
   sup on K of |rₙ| tends to zero as n → ∞.
2. Either f has no zero on the unit circle or ∑ₖ₌₀^∞ 1/ωₖ diverges.

The empty compact set imposes no condition. A fixed weight has this
convergence property for **all** such polynomials precisely when its
reciprocal series diverges. The reverse implication for that formulation
already follows by testing f(z) = 1 − z. For ωₖ = (k+1)ᵃ and any real a,
the criterion with a boundary root is a ≤ 1. Every a is allowed when
all roots are strictly exterior.

Bénéteau and Centner posed OQ6 under the adjacent-ratio limit. Bénéteau,
Manolaki and Seco proved Theorem 6.1 for simple circle zeros under
monotonicity, divergence and (28). Acuaviva and Seco's Theorem 1.5
covers simple zeros, including exterior zeros, under Definition 1.2.
The simple-root conclusions overlap on the common weight class.
[OQ6](https://arxiv.org/pdf/2102.01725) · [BMS §6, (28)](https://arxiv.org/pdf/1901.00694) · [Acuaviva–Seco, Definition 1.2 and Theorem 1.5](https://arxiv.org/pdf/2110.06788)

## CA02. A cubic with one boundary zero

Take f(z) = (1−z)³, ωₖ = exp(−k^(2/5)), and N = n+3. Then

    lim[n → ∞] (−1)^N rₙ(−1) / N^(1/5) = 2/125.

Here rₙ(−1) is real because the least-squares problem is invariant
under complex conjugation and the minimizer is unique. This positive
limit implies |rₙ(−1)| → ∞. The Wiener norm ∑ₖ|[zᵏ]rₙ| also tends to
infinity. The weight satisfies the four explicit conditions normalized-positive
(ω₀ = 1, ωₖ > 0), nonincreasing, ωₙ/ωₙ₋⌊√n⌋ → 1, and ∑ 1/ωₖ = ∞, and f is
cyclic (1-approximable in H²_ω, implying full polynomial density on this weight),
so ‖rₙ‖ω → 0. Matching these four conditions to Acuaviva–Seco Definition 1.2 as
a named literature class is recorded outside Lean (claim C25 in `fidelity.json`).
This tests the printed expectation on p. 23 that the simplicity assumption could
be removed. The example fails BMS (28) since ωⱼ/ω₂ⱼ = exp((2^(2/5)−1)j^(2/5)) is
unbounded.
[Acuaviva–Seco, §5](https://arxiv.org/pdf/2110.06788)

## General stretched-exponential endpoint law and threshold

For every integer m ≥ 1 and real 0 < α < 1, take f(z) = (1 − z)^m,
ωₖ = exp(−k^α), N = n + m, β = 1 − α, U = α N^α, L = N^(1−α)/α, and
c₁ = m[β(3m − 1)/2 − (m − 1)].

- **Two-term endpoint law (`endpoint_two_term`):** As n → ∞,
  (−1)^N rₙ(−1) = (−1)^(m−1) α^m N^(mα−1) / (2(m − 1)!) · (1 + c₁/U + O(U⁻² + L⁻¹)).
- **Threshold (`threshold`):** Compact convergence for f holds if and only if
  mα < 1; if mα > 1 then |rₙ(−1)| → ∞; if mα = 1 then
  |rₙ(−1)| → α^m / (2(m − 1)!).
- **Cubic two-term law (`cubic_two_term`):** At m = 3, α = 2/5, and N = n + 3,
  (−1)^N rₙ(−1) = (2/125) N^(1/5) + (6/125) N^(−1/5) + O(N^(−2/5)) as n → ∞.

## Stretched-exponential supporting lemmas

For 0 < α < 1, N ≥ 1, U = α N^α, L = N^(1−α)/α, β = 1 − α, xⱼ = j/L,
ψ(j) = N^α − (N − j)^α, and bⱼ = exp(−ψ(j)):

- **Top-weight bounds (`top_weight`):** For 0 ≤ j ≤ N, ω_N / ω_{N−j} = bⱼ,
  ψ(j) ≥ xⱼ, and 0 < bⱼ ≤ e^(−xⱼ). For 0 ≤ 2j ≤ N,
  0 ≤ ψ(j) − xⱼ − β xⱼ²/(2U) ≤ (8/3) xⱼ³/U²,
  |bⱼ − e^(−xⱼ)| ≤ 2 e^(−xⱼ) xⱼ²/U, and
  |bⱼ − e^(−xⱼ)(1 − β xⱼ²/(2U))| ≤ e^(−xⱼ)((8/3) xⱼ³ + 2 xⱼ⁴)/U².
- **Moments (`moments`):** For every q ∈ ℕ, with
  R_q = L⁻¹ ∑_{j ≥ 0} e^(−xⱼ) xⱼ^q, τ_q = L⁻¹ ∑_{xⱼ > U/2} e^(−xⱼ) xⱼ^q,
  and M_q = L⁻¹ ∑_{j=0}^N bⱼ xⱼ^q: |R_q − q!| ≤ 2 q!/L for all N ≥ 1,
  τ_q = O(U^q e^(−U/2)), and
  M_q − (q! − β(q + 2)!/(2U)) = O(U⁻² + L⁻¹) as N → ∞.
- **Alternating sums (`alternating`):** For every l ∈ ℕ, with
  T_l = ∑_{j=0}^N (−1)^j bⱼ xⱼ^l: for N ≥ 20 with U ≥ 1 and any upper bound B
  on x^l e^(−x) for x ≥ U/2 − 1, |T_l − δ_{l0}/2| ≤ (2 + 37 l!)/(4L) + (N + 2) B;
  moreover there exists C ∈ ℝ with (N + 2) x^l e^(−x) ≤ C e^(−U/3) uniformly
  for x ≥ U/2 − 1 and large N.
- **Factorial Hankel / Laguerre entries (`laguerre_entries`, `laguerre_two`):**
  For every s ∈ ℕ and G_c = ((i + l + c)!)_{i,l=0}^s (G = G₀, G⁺ = G₂):
  (G_c)_{i,l} = ∫₀^∞ x^(i+l+c) e^(−x) dx; (G⁻¹)_{0,s} = (−1)^s / s!;
  for s ≥ 1, (G⁻¹)_{0,s−1} = (−1)^(s−1) (s + 1)/(s − 1)!; and
  (G⁻¹ G⁺ G⁻¹)_{0,s} = (−1)^s (s + 1)(3s + 2)/s!. At s = 2, the rows of G⁻¹
  are (3, −3, 1/2), (−3, 5, −1), (1/2, −1, 1/4), and (G⁻¹ G⁺ G⁻¹)_{0,2} = 12.

## Doubling-condition supporting lemmas (Lemmas 7–14)

Write Wₖ = 1/ωₖ and S_N = ∑_{k=0}^N Wₖ, with N = n + deg f.

- **Lemma 7 (`lemma7_gram_representation`):** On {0, …, N}, let E be the
  ℂ-linear span of k ↦ conj(λ)^k k^h over distinct zeros λ of f and 0 ≤ h < m_λ,
  with ⟨a, b⟩_W = ∑_{k=0}^N Wₖ a(k) conj(b(k)). There exists p ∈ E with
  ⟨p, a⟩_W = conj(a(0)) for all a ∈ E, and for every such p: [z^k] rₙ = Wₖ p(k)
  for 0 ≤ k ≤ N, ‖rₙ‖²ω = rₙ(0) = p(0) = sup { |a(0)|² : a ∈ E, ‖a‖_W ≤ 1 }.
- **Lemma 8 (`lemma8_necessity`):** If f has a zero on 𝕋, then rₙ(0) is real
  with rₙ(0) ≥ 1/S_N for all n ∈ ℕ; if ∑ 1/ωₖ < ∞ then uniform convergence of
  rₙ to 0 fails on {0}.
- **Lemma 9 (`lemma9_polynomial_growth`):** Under BMS (28) with constant C ≥ 1,
  C⁻¹ ω_{⌊k/2⌋} ≤ ωₖ ≤ C ω_{⌊k/2⌋} for all k, Wₖ/W_N and W_N/Wₖ are at most
  C² (N + 1)^(2 log₂ C) for 0 ≤ k ≤ N, and C⁻² ≤ Wₖ/W_N ≤ C² on ⌊N/2⌋ < k ≤ N.
- **Lemma 10 (`lemma10_no_circle_zero`):** Under BMS (28), if f is nonconstant
  with no zero in 𝔻 or on 𝕋, there exist C ∈ ℝ and 0 < ρ < 1 with
  |rₙ(z)| ≤ C ρ^n for all n ∈ ℕ and |z| ≤ 1.
- **Lemma 11 (`lemma11_block_gram_bound`):** Under (1), BMS (28), ∑ 1/ωₖ = ∞,
  and a zero on 𝕋, there exist L₀ ≥ 2 and c, C > 0 such that for every L ≥ L₀,
  a ≥ 0, and circle-zero family u(k) = ∑_{ζ ∈ Z(f) ∩ 𝕋} conj(ζ)^k p_ζ(k)
  (deg p_ζ < m_ζ), on I = [a, a + L − 1] with p_ζ(a + Lx) = ∑ β_{ζ,h} x^h and
  A = L⁻¹ ∑_{k ∈ I} |u(k)|²: A ≥ c ∑_{ζ,h} |β_{ζ,h}|², and when a ≤ 2L each of
  |p_ζ(0)|, |p_ζ(k)|, and L |p_ζ(k + 1) − p_ζ(k)| is at most C √A for all k ∈ I.
- **Lemma 12 (`lemma12_dyadic_blocks`):** Under the same hypotheses and any
  L₀ ≥ 2 admitting a block Gram bound, there exists C > 0 such that for all
  N ≥ L₀ and every circle-zero family u, over the dyadic partition of [0, N]
  with μ(I) = ∑_{k ∈ I} Wₖ and length L(I): S_N |u(0)|² ≤ C ‖u‖²_W,
  ∑_I μ(I) sup_{k ∈ I} |p_ζ(k)| ≤ C S_N^(1/2) ‖u‖_W, and
  ∑_I μ(I) L(I) sup_{k ∈ I} |p_ζ(k + 1) − p_ζ(k)| ≤ C S_N^(1/2) ‖u‖_W.
- **Lemma 13 (`lemma13_exterior_zeros`):** Under the same hypotheses, with
  exteriorRho = sup_{|λ| > 1, f(λ) = 0} |λ|⁻¹ (< 1 when exterior zeros exist),
  there exist c, C > 0 and N₀ such that for all N ≥ N₀, every exterior part
  e(k) = ∑_{|λ| > 1} ∑_{h < m_λ} γ_{λ,h} (N − k)^h conj(λ)^(−(N − k)), and
  every circle-zero family u: c W_N^(1/2) ‖γ‖ ≤ ‖e‖_W ≤ C W_N^(1/2) ‖γ‖,
  ∑_{k=0}^N Wₖ |e(k)| ≤ C W_N ‖γ‖, |⟨u, e⟩_W| ≤ C N^(−1/2) ‖u‖_W ‖e‖_W,
  ‖u‖_W, ‖e‖_W ≤ 2 ‖u + e‖_W, and |a(0)| ≤ C S_N^(−1/2) ‖a‖_W for all a ∈ E.
- **Lemma 14 (`lemma14_convergence_off_circle_zeros`):** Under (1), BMS (28),
  ∑ 1/ωₖ = ∞, and a zero on 𝕋, sup_K |rₙ| → 0 for every nonempty compact
  K ⊆ {z ∈ ℂ : |z| ≤ 1, f(z) ≠ 0}.
