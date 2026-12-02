# Lean-facing claims: CA01 and CA02, optimal approximants with repeated zeros

Target `OptimalApproximantsOq6MultipleZeros`; frozen statements in
`OptimalApproximantsOq6MultipleZeros/Spec.lean` (sha256
`7d9d5ba1d4ae9bc6a573576cca802c515dd9292f7a5c6cb51cf2df58591f7d81`): the two
headline theorems, then a section dated 2026-11-30 with six more, a section
dated 2026-12-01 with eight more (C15 to C22), and a supporting-lemma section
with eight more (C23 to C30, Draft 3 Lemmas 7 to 14).

Scope: CA01 answers OQ6 under the doubling condition (BMS (28)) and not
without it. CA02 is one cubic with one weight.

## Sources

The informal statements are quoted verbatim, line breaks aside, from the pod's
written object `object/statements.md` (sha256
`2969fa430d38ca424de808b5537de0a5e165e8b568ac47320dfe7ad95c0991e3`, commit
`0136332`). The paper ledger `paper/claims.md` holds only an empty table
header, so the written object is the only source of claims today. When the
ledger is filled, each of its rows must map to an id here or join the
uncovered list.

Rows C15 to C22 quote the LaTeX source of the paper's Draft 1,
`papers/optimal-approximants-oq6-multiple-zeros/draft1/hughes-optimal-approximants-oq6-multiple-zeros-draft1.tex`
on branch `fv2/oq6-d1` at commit `44f0188` (sha256
`7e9ff0a0656164dea1e95aeb5ef226f66266e89978af1a503465f2ea7b75120f`), with line
breaks and display delimiters collapsed; the parenthetical names the Draft 1
trust-boundary id. Their Spec theorems are in the section of `Spec.lean`
dated 2026-12-01.

Rows C23 to C30 quote Part 3 of `sources/claims-source.md`, the LaTeX of
Draft 3 (`sources/hughes-optimal-approximants-oq6-multiple-zeros-draft3.tex`,
sha256 `e02673fecc8aed6370c7ec0ad79fc367f3ce739351b119f4eb0504c0efbbf04d`), each lemma body from its label to `\end{lemma}` with
line breaks collapsed; the parenthetical names the Draft 3 label. Their Spec
theorems are in the supporting-lemma section of `Spec.lean`.

## Claims with a Spec theorem

| claim_id | is_main | informal_statement (verbatim) | Spec theorem |
|---|---|---|---|
| C1 | true | "Then the following statements are equivalent. 1. For every nonempty compact K ⊆ {z ∈ ℂ : \|z\| ≤ 1 and f(z) ≠ 0}, sup on K of \|rₙ\| tends to zero as n → ∞. 2. Either f has no zero on the unit circle or ∑ₖ₌₀^∞ 1/ωₖ diverges." (with the hypotheses of the same paragraph) | `doubling_criterion` |
| C2 | true | "lim[n → ∞] (−1)^N rₙ(−1) / N^(1/5) = 2/125." | `cyclic_cubic_counterexample` |
| C3 | false | "The Wiener norm ∑ₖ\|[zᵏ]rₙ\| also tends to infinity." | `cyclic_cubic_counterexample` |
| C4 | false | "The weight satisfies Definition 1.2 and f is cyclic" | `cyclic_cubic_counterexample` |
| C5 | false | "qₙ is the unique polynomial of degree at most n minimizing ‖1 − qf‖ω." | `optimal_existsUnique` |
| C6 | false | "multiplication by f is injective." | `optimal_existsUnique` |
| C7 | false | "A fixed weight has this convergence property for **all** such polynomials precisely when its reciprocal series diverges. The reverse implication for that formulation already follows by testing f(z) = 1 − z." | `all_polynomials_criterion` |
| C8 | false | "For ωₖ = (k+1)ᵃ and any real a, the criterion with a boundary root is a ≤ 1. Every a is allowed when all roots are strictly exterior." | `power_weight_criterion` |
| C9 | false | "Here rₙ(−1) is real" | `cubic_residual_consequences` |
| C10 | false | "This positive limit implies \|rₙ(−1)\| → ∞." | `cubic_residual_consequences` |
| C11 | false | "so ‖rₙ‖ω → 0." | `cubic_residual_consequences` |
| C12 | false | "The example fails BMS (28) since ωⱼ/ω₂ⱼ = exp((2^(2/5)−1)j^(2/5)) is unbounded." | `cubic_weight_fails_doubling` |
| C13 | false | "The zero polynomial is admissible." | `zero_admissible_and_residual_converges_on_empty` |
| C14 | false | "The empty compact set imposes no condition." | `zero_admissible_and_residual_converges_on_empty` |
| C15 | true | "With $c_1 = m\bigl[\beta(3m-1)/2 - (m-1)\bigr]$, \[ (-1)^N r_n(-1) = \frac{(-1)^{m-1}\alpha^m N^{m\alpha-1}}{2\,(m-1)!} \Bigl(1 + \frac{c_1}{U} + O\bigl(U^{-2} + L^{-1}\bigr)\Bigr). \]" (Draft 1 `thm_general`) | `endpoint_two_term` |
| C16 | true | "For $f = (1-z)^m$ and $\omega_k = \exp(-k^\alpha)$, compact convergence holds if and only if $m\alpha < 1$. If $m\alpha > 1$, then $\|r_n(-1)\| \to \infty$ (compare~\cite[Lemma~3]{sovik2026}); if $m\alpha = 1$, then $\|r_n(-1)\| \to \alpha^m/(2(m-1)!)$." (Draft 1 `cor_threshold`) | `threshold` |
| C17 | false | "For $f(z) = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$, \begin{align*} (-1)^N r_n(-1) &= \val{leadConst}\,N^{1/5} + \val{secondConst}\,N^{-1/5} \\ &\quad + O\bigl(N^{-2/5}\bigr) \qquad (n\to\infty). \end{align*}" (Draft 1 `cor_cubic_second`; `leadConst` = 2/125, `secondConst` = 6/125 in `numbers.gen.tex`) | `cubic_two_term` |
| C18 | false | "Let $y = j/N$. Then: \begin{enumerate} \item $\psi(j) \ge x_j$, so $0 < b_j \le e^{-x_j}$, for $0 \le j \le N$; \item for $0 \le j \le N/2$, $0 \le \psi(j) - x_j - \beta x_j^2/(2U) \le \tfrac{8}{3}x_j^3/U^2$; \item for $0 \le j \le N/2$, $\|b_j - e^{-x_j}\| \le 2e^{-x_j}x_j^2/U$ and $\|b_j - e^{-x_j}(1 - \beta x_j^2/(2U))\| \le e^{-x_j}(\tfrac83 x_j^3 + 2x_j^4)/U^2$. \end{enumerate}" (Draft 1 `lem_top`) | `top_weight` |
| C19 | false | "Let $R_q = L^{-1}\sum_{j\ge0} e^{-j/L}(j/L)^q$ and $\tau_q = L^{-1}\sum_{x_j > U/2} e^{-x_j}x_j^q$. Then $\|R_q - q!\| \le 2q!/L$; $\tau_q = O(U^qe^{-U/2})$; and \[ M_q = q! - \frac{\beta\,(q+2)!}{2U} + O\bigl(U^{-2} + L^{-1}\bigr). \]" (Draft 1 `lem_moments`) | `moments` |
| C20 | false | "For $N \ge 20$, $U \ge 1$ and every integer $l \ge 0$, \[ \Bigl\|T_l - \frac{\delta_{l0}}{2}\Bigr\| \le \frac{2 + 37\, l!}{4L} + (N+2)\max_{x\ge U/2-1}x^le^{-x}. \] The last term is $O(e^{-U/3})$, since $N = (U/\alpha)^{1/\alpha}$ is a power of $U$." (Draft 1 `lem_alt`) | `alternating` |
| C21 | false | "Let $G = ((i+l)!)_{i,l=0}^s$ and $G^+ = ((i+l+2)!)_{i,l=0}^s$, the moment matrices of $e^{-x}dx$ and $x^2e^{-x}dx$ on $[0,\infty)$. Then \begin{gather*} (G^{-1})_{0s} = \frac{(-1)^s}{s!},\\ (G^{-1})_{0,s-1} = \frac{(-1)^{s-1}(s+1)}{(s-1)!}\ (s\ge1),\\ (G^{-1}G^+G^{-1})_{0s} = \frac{(-1)^s(s+1)(3s+2)}{s!}. \end{gather*}" (Draft 1 `lem_laguerre`, general part) | `laguerre_entries` |
| C22 | false | "For $s = 2$, $G^{-1} = \bigl(\begin{smallmatrix}3&-3&1/2\\-3&5&-1\\ 1/2&-1&1/4\end{smallmatrix}\bigr)$ and $(G^{-1}G^+G^{-1})_{02} = 12$." (Draft 1 `lem_laguerre`, case s = 2) | `laguerre_two` |
| C23 | false | "Let $f$ have distinct zeros $\lambda$ with multiplicities $m_\lambda$, and let $E$ be the space of functions on $\{0,\dots,N\}$ spanned by $k \mapsto \cj{\lambda}^k k^h$ with $0 \le h < m_\lambda$. Give $E$ the inner product $\ip{a}{b}_W = \sum_{k=0}^N W_k\, a(k)\cj{b(k)}$, and let $p \in E$ be the vector with $\ip{p}{a}_W = \cj{a(0)}$ for every $a \in E$. Then \begin{gather*} [z^k] r_n = W_k\, p(k) \quad (0 \le k \le N),\\ \nrm{r_n}_\omega^2 = r_n(0) = p(0) = \sup_{a\in E,\ \nrm{a}_W \le 1} \|a(0)\|^2 . \end{gather*}" (Draft 3 `lem:kernel`, Lemma 7) | `lemma7_gram_representation` |
| C24 | false | "Let $\omega$ be any weight. If $f(\zeta) = 0$ for some $\zeta \in \T$, then $r_n(0) \ge 1/S_N$ for every $n$. If moreover $\sum_k 1/\omega_k < \infty$, compact convergence for $f$ fails on $K = \{0\}$." (Draft 3 `lem:nec`, Lemma 8) | `lemma8_necessity` |
| C25 | false | "Under \BMS{} with constant $C$, $C^{-1}\omega_{\lfloor k/2\rfloor} \le \omega_k \le C\omega_{\lfloor k/2\rfloor}$ for every $k$, and both $W_k/W_N$ and $W_N/W_k$ are at most $C^{2}(N+1)^{2\log_2 C}$ for $0 \le k \le N$. On the terminal block $\lfloor N/2\rfloor < k \le N$, $C^{-2} \le W_k/W_N \le C^2$." (Draft 3 `lem:growth`, Lemma 9) | `lemma9_polynomial_growth` |
| C26 | false | "Let $\omega$ satisfy \BMS. If $f$ is nonconstant and has no zero on $\T$, then $\sup_{\|z\|\le 1}\|r_n(z)\| \to 0$ exponentially fast." (Draft 3 `lem:exterior-only`, Lemma 10) | `lemma10_no_circle_zero` |
| C27 | false | "For an interval $I = [a, a+L-1]$ of integers write $p_j(a + Lx) = \sum_h \beta_{jh} x^h$. There are $L_0 \ge 2$ and $c > 0$ such that for all $L \ge L_0$, all $a \ge 0$ and all $u \in B$, \[ \frac{1}{L}\sum_{k\in I}\|u(k)\|^2 \ge c\sum_{j,h}\|\beta_{jh}\|^2 . \] If moreover $a \le 2L$, then $\|p_j(0)\|$, $\sup_{k\in I}\|p_j(k)\|$, and $L\sup_{k\in I}\|p_j(k+1) - p_j(k)\|$ are each bounded by $C\,\sigma(u,I)$, where $\sigma(u,I) = \bigl(L^{-1}\sum_{k\in I}\|u(k)\|^2\bigr)^{1/2}$." (Draft 3 `lem:block`, Lemma 11) | `lemma11_block_gram_bound` |
| C28 | false | "Let $N \ge L_0$. Starting from $M = N$, while $M \ge 2L_0$ remove the block $[\lfloor M/2\rfloor + 1, M]$ and replace $M$ by $\lfloor M/2\rfloor$; keep the rest $[0, M]$ as a last block. Put $\mu(I) = \sum_{k\in I} W_k$. Then for every $u \in B$, \[ S_N\|u(0)\|^2 \le C\nrm{u}_W^2,\qquad \sum_I \mu(I)\, H_j(I) \le C S_N^{1/2}\nrm{u}_W , \] where $H_j(I)$ is $\sup_I \|p_j\|$ or $L(I)\sup_I\|p_j(k+1)-p_j(k)\|$, $L(I)$ is the length of $I$, and the sums run over the blocks." (Draft 3 `lem:dyadic`, Lemma 12) | `lemma12_dyadic_blocks` |
| C29 | false | "Let $e$ lie in the part of $E$ spanned by the zeros with $\|\lambda\| > 1$, written as $e(N - t) = \sum_{\lambda,h} \gamma_{\lambda h} t^h \cj{\lambda}^{-t}$ (so $e = 0$ if $f$ has no zero outside $\cD$), and when there are such zeros let $\rho = \max \|\lambda\|^{-1} < 1$ and $H$ the largest multiplicity. For large $N$: \begin{enumerate} \item $c\,W_N^{1/2}\|\gamma\| \le \nrm{e}_W \le C W_N^{1/2}\|\gamma\|$ and $\sum_k W_k\|e(k)\| \le C W_N\|\gamma\|$; \item $\|\ip{u}{e}_W\| \le C N^{-1/2}\nrm{u}_W\nrm{e}_W$ for $u \in B$; \item $\nrm{u}_W, \nrm{e}_W \le 2\nrm{u + e}_W$, and the norm of evaluation at $0$ on $E$ is at most $C S_N^{-1/2}$. \end{enumerate}" (Draft 3 `lem:exterior`, Lemma 13) | `lemma13_exterior_zeros` |
| C30 | false | "Under the standing assumptions of this subsection, $\sup_K\|r_n\| \to 0$ for every nonempty compact $K \subseteq \cD\smallsetminus Z(f)$." (Draft 3 `lem:conv`, Lemma 14) | `lemma14_convergence_off_circle_zeros` |

Every Spec theorem name above is in the namespace
`OptimalApproximantsOq6MultipleZeros`. A parenthetical after a quote is this
file's gloss. A `\|` inside a table cell is the character `|` of the source.

### How the Spec reads each claim

These record what the frozen Spec states, so the fidelity audit can grade it.
They are not fidelity grades.

- **C1.** For every weight with ω₀ = 1 and positive terms, `AdjacentRatio`,
  `Doubling`, and every nonzero f with no zero in the open disk: a sequence of
  minimizers exists, and for every such sequence, uniform convergence of the
  residuals to 0 on every compact K in the set is equivalent to "no zero on
  the circle, or the partial sums of 1/ωₖ tend to infinity". Uniform
  convergence replaces "sup on K of |rₙ| tends to zero", and K = ∅ is allowed
  (item C14); the two agree on nonempty K. Multiplicities are unrestricted.
- **C2.** `CubicAsymptotic`: the complex quotient
  `(-1)^N * rₙ(-1) / ((2/125) N^(1/5))` with N = n + 3 tends to 1, for every
  sequence of minimizers (which exists). The written limit is the real one;
  the complex limit and C9 give it.
- **C3.** `wienerNorm (rₙ)` (the sum of |coefficient| over the support) tends
  to infinity for every sequence of minimizers.
- **C4.** The Spec states the weight's properties it supplies
  (`NormalizedPositive`, `Antitone`, `SqrtWindow`, `ReciprocalDiverges`) and
  `Cyclic cubicWeight cubic` (the constant 1 is approximated in energy). It
  does not name Acuaviva and Seco's Definition 1.2; the audit compares.
- **C5.** For every nonzero f, every weight with ω₀ = 1 and positive terms and
  every n, there is exactly one `IsOptimal` polynomial.
- **C6.** `Function.Injective (fun p => p * f)` for every nonzero f.
- **C7.** The two sides of the equivalence both range over all nonzero f with
  no open-disk zero, under `AdjacentRatio` and `Doubling`; the second conjunct
  is the test with `1 - X`.
- **C8.** The weight `(k+1)^a` for a real power a; the theorem says convergence
  iff no circle zero or a ≤ 1, which is both sentences together.
- **C9 to C11.** For every sequence of minimizers: the value at −1 has zero
  imaginary part for every n; its modulus tends to infinity; the square root
  of the residual energy tends to 0.
- **C12.** The ratio identity at j and 2j for every j, unboundedness above, and
  the negation of `Doubling`.
- **C13, C14.** `natDegree 0 ≤ n`, and uniform convergence to 0 on ∅ for every f
  and every sequence.
- **C15.** For every m ≥ 1 and 0 < α < 1, with N = n + m, U = αN^α,
  L = N^(1−α)/α and β = 1 − α: a sequence of minimizers exists, and for every
  one, in ℂ, `(-1)^N rₙ(-1) - lead·(1 + c₁/U) =O[atTop] lead·(U⁻² + L⁻¹)`
  along n, where lead = (−1)^(m−1) α^m N^(mα−1)/(2(m−1)!) (`endpointLead`) and
  c₁ = m((1−α)(3m−1)/2 − (m−1)) (`endpointSecond`). The written relative
  O-term is multiplied out; the two agree because lead ≠ 0 for N ≥ 1.
- **C16.** For every m ≥ 1, 0 < α < 1 and every sequence of minimizers (one
  exists): `CompactConvergence` (uniform convergence on every admissible
  compact K, K = ∅ allowed, as in C1) iff mα < 1; mα > 1 gives
  ‖rₙ(−1)‖ → ∞; mα = 1 gives ‖rₙ(−1)‖ → α^m/(2(m−1)!).
- **C17.** `ForOptimal cubicWeight cubic`: the complex difference
  `(-1)^(n+3) rₙ(-1) - ((2/125) N^(1/5) + (6/125) N^(-1/5))` is
  `=O[atTop] N^(-2/5)` along n, N = n + 3.
- **C18.** For N ≥ 1 and every j ≤ N: b_j = ω_N/ω_(N−j) (the setup's
  definition of b_j), x_j ≤ ψ(j), 0 < b_j, b_j ≤ e^(−x_j); and for 2j ≤ N the
  two Taylor bounds and the two exponential bounds with the printed constants.
  "Let y = j/N" is notation only.
- **C19.** R_q and τ_q are `tsum`s over all j ≥ 0 (`expMoment`, `expTail`);
  the first bound for every N ≥ 1; the two O-terms as `IsBigO` along N → ∞
  with α and q fixed.
- **C20.** The max is rendered as "for every B bounding x^l e^(−x) on
  x ≥ U/2 − 1, the bound holds with B in its place", which is the same since
  the max is the least such bound; "O(e^(−U/3))" as: some C with, eventually
  in N, (N + 2) x^l e^(−x) ≤ C e^(−U/3) for every x ≥ U/2 − 1.
- **C21.** G and G⁺ are `factorialHankel s 0` and `factorialHankel s 2`. The
  moment-matrix description is stated as the integral identity for every
  shift c (the written cases are c = 0 and c = 2); the (0, s−1) entry is
  stated for every index i with i + 1 = s, which exists exactly when s ≥ 1.
- **C22.** The 3×3 inverse as an explicit matrix literal and the entry 12.
- **C23 to C30** (the supporting-lemma section of `Spec.lean`, appended
  2026-12-01 after Draft 3). Standing hypotheses as printed: `ω` normalized
  positive, `f ≠ 0` with no zero in the open disk; (1) is `AdjacentRatio`,
  (28) is `Doubling` (or `DoublingConst ω C` where the constant is named), and
  `S_N → ∞` is `ReciprocalDiverges`. Residual statements quantify over every
  optimal sequence (`ForOptimal`, which also asserts one exists), with
  N = n + deg f. "C" and "c" are existential constants depending on f and ω
  only; "for large N" is `∃ N₀, ∀ N ≥ N₀`.
- **C23.** E is `gramSpace f N` (span of k ↦ conj(λ)^k k^h, h < mult λ) in
  `Fin (N+1) → ℂ`; ⟨·,·⟩_W is `gramInner`; a representer exists and every
  representer p gives the coefficient identity, ‖rₙ‖² = rₙ(0) = p(0) (cast to
  ℂ), and ‖rₙ‖² is the least upper bound of the set of |a(0)|², a ∈ E,
  ‖a‖_W ≤ 1.
- **C24.** rₙ(0) is real and ≥ 1/S_N for every n; summable 1/ωₖ excludes
  uniform convergence to 0 on {0}.
- **C25.** The three displayed bounds, for every k and every k ≤ N, with
  W_k = 1/ω_k and log base 2.
- **C26.** "exponentially fast": ∃ C, ∃ ρ ∈ (0, 1), ∀ n, ∀ |z| ≤ 1,
  |rₙ(z)| ≤ C ρⁿ; "nonconstant" is `0 < natDegree f`; (28) only.
- **C27.** B is the set of `restrictN N (circlePart f pj)` for families pj
  with deg p_ζ < mult ζ; β is the coefficient of `pj ζ (a + L X)`; the block
  is `Ico a (a + L)`; suprema over I are stated pointwise for every k ∈ I.
- **C28.** The dyadic blocks are `dyadicBlocks L0 N` (pairs of endpoints);
  μ(I) is `blockMass`; both H_j choices are stated; the Lemma 11 conclusion
  (`BlockGramBound`) is a premise, as the text uses it.
- **C29.** e is `exteriorPart f N γ`, |γ| the ℓ² norm `gammaNorm`; ρ < 1 is
  its own conjunct when an exterior zero exists; "norm of evaluation at 0 on
  E is at most C S_N^(-1/2)" is |a(0)| ≤ C S_N^(-1/2) ‖a‖_W for every a ∈ E.
- **C30.** `TendstoUniformlyOn` to 0 on every nonempty compact K inside the
  closed disk off the zeros of f, under the subsection's standing
  assumptions (a circle zero, (1), (28), S_N → ∞).

## Written claims with no Spec theorem (uncovered)

| id | written claim (verbatim or fragment) | kind |
|---|---|---|
| U1 | "answers OQ6" (the identification of CA01 with the printed question and of `Doubling` with BMS (28)) | literature identification |
| U2 | "The weight satisfies Definition 1.2" as a named class of the cited paper | definitional identification |
| U3 | "the least-squares problem is invariant under complex conjugation" | proof step behind C9 |
| U4 | "cubic with one boundary zero" (degree three and the single circle zero at 1) | definitional remark |
| U5 | "2/125" is positive, used in "This positive limit" | numerical, implicit in C10 |
| U6 | "Bénéteau, Manolaki and Seco proved Theorem 6.1 …", "Acuaviva and Seco's Theorem 1.5 covers …", "The simple-root conclusions overlap on the common weight class" | statements about cited results |
| L1 | "exists by finite-dimensional orthogonal projection" (the projection characterization) | proof method |
| M1 | the rate in Corollary C2 and the steps of `CA02-proof.md` not stated as C15 to C22 (Theorem A's second term, Theorem B, Corollary D, Lemmas 3 to 6 are now C15 to C22) | not formalized |

The wording of the object's proof notes (`CA01-proof.md`, `CA02-proof.md`) is
not a claim of the pod's object and is not listed here except M1.

## Ledger note

`object/statements.md` sha256 above is the file at lab main when this list was
written; any later edit to it must be re-read against this list.
