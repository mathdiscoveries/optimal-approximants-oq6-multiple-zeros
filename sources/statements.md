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
infinity. The weight satisfies Definition 1.2 and f is cyclic, so
‖rₙ‖ω → 0. This tests the printed expectation on p. 23 that the
simplicity assumption could be removed. The example fails BMS (28)
since ωⱼ/ω₂ⱼ = exp((2^(2/5)−1)j^(2/5)) is unbounded.
[Acuaviva–Seco, §5](https://arxiv.org/pdf/2110.06788)
