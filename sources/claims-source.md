# Source statements for the Lean claims of optimal-approximants-oq6-multiple-zeros

This file joins the two documents the claims in `claims.md` and `fidelity.json`
quote, so one source document holds every quotation. Part 1 is the pod's
written object `object/statements.md` (sha256 2969fa430d38ca424de808b5537de0a5e165e8b568ac47320dfe7ad95c0991e3), the
source of claims C1 to C14. Part 2 is the LaTeX source of the paper's Draft 1,
`papers/optimal-approximants-oq6-multiple-zeros/draft1/hughes-optimal-approximants-oq6-multiple-zeros-draft1.tex`
on mathdisc branch `fv2/oq6-d1` at commit `44f0188` (sha256 7e9ff0a0656164dea1e95aeb5ef226f66266e89978af1a503465f2ea7b75120f),
the source of claims C15 to C22; the same file is bundled beside this one. Part 3
is the LaTeX source of the paper's Draft 3,
`papers/optimal-approximants-oq6-multiple-zeros/draft3/hughes-optimal-approximants-oq6-multiple-zeros-draft3.tex`
on mathdisc main at commit `5c1172d` (sha256 e02673fecc8aed6370c7ec0ad79fc367f3ce739351b119f4eb0504c0efbbf04d),
the source of the claims for its supporting Lemmas 7 to 14; it is also bundled beside
this one. Each part is the file's bytes, unchanged, between its two marker lines.

<!-- BEGIN PART 1: object/statements.md -->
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
<!-- END PART 1 -->

<!-- BEGIN PART 2: hughes-optimal-approximants-oq6-multiple-zeros-draft1.tex -->
% BEGIN OUROPEN GENERATED FRONTMATTER (managed from paper.toml — do not hand-edit)
\documentclass{hughes-article}

\seriesaccent{MATHDISCOVERIES}
\seriesmain{Complex Analysis Preprint}
\articletype{Research Preprint}
\draftnotice{AI-assisted preprint. No human mathematician has yet refereed the proof.}

\title{Optimal polynomial approximants with repeated boundary zeros: a criterion under the doubling condition and a cubic counterexample}
\pdftitletext{Optimal polynomial approximants with repeated boundary zeros: a criterion under the doubling condition and a cubic counterexample}

\author{Tyler B.\ Hughes}
\affiliations{Independent Researcher, United States}
\suppinfo{}

\graphicalabstract{%
  \includegraphics[width=0.96\linewidth]{figures/hero.png}%
}

\abstracttext{%
  For a polynomial $f$ without zeros in the unit disk, let $q_n$ be the optimal polynomial approximant of $1/f$ in the weighted Hardy space $H^2_\omega$, $\omega_k/\omega_{k+1}\to 1$. Bénéteau and Centner's Open Question 6 (OQ6) asks for which weights $1 - q_n f\to 0$ uniformly on compact subsets of $\overline{\mathbb{D}}\smallsetminus Z(f)$. For zeros of every multiplicity, this paper answers OQ6 under the doubling condition (BMS (28)): convergence holds if and only if $f$ has no zero on $\mathbb{T}$ or $\sum 1/\omega_k = \infty$. For $f = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$, $(-1)^N(1-q_nf)(-1)/N^{1/5}\to \tfrac{2}{125}$ and the Wiener norms diverge while $\|1-q_nf\|_\omega\to 0$. This refutes the printed expectation of Acuaviva--Seco p.~23. Written proofs also give a second term $\tfrac{6}{125}N^{-1/5}+O(N^{-2/5})$ and the law for $(1-z)^m$ and $\exp(-k^\alpha)$ (threshold $m\alpha = 1$). By our computation, an earlier lemma of Søvik implies unbounded $1 - q_nf$ on $\mathbb{T}$. AI systems generated and checked the work. No human mathematician has yet refereed the proof. Companion page and archive: \url{https://mathdiscoveries.org/results/optimal-approximants-oq6-multiple-zeros}.%
}

\input{numbers.gen.tex}
\input{trust-boundary.gen.tex}
\verificationscope{\tbVerificationScope}

\msccodes{30H10, 41A10, 47A16}
\keywords{optimal polynomial approximant, weighted Hardy space, cyclic function, doubling condition, boundary zero, Laguerre polynomial}
\footerleft{AI-assisted preprint $\cdot$ Not yet journal-refereed}
\footerright{mathdiscoveries.org (2026)}
\titleformat{\section}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}\thesection.\hspace{4pt}}{0pt}{}
\titleformat{name=\section,numberless}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}}{0pt}{}
% END OUROPEN GENERATED FRONTMATTER

\newcommand{\C}{\mathbb{C}}
\newcommand{\N}{\mathbb{N}}
\newcommand{\D}{\mathbb{D}}
\newcommand{\cD}{\overline{\mathbb{D}}}
\newcommand{\T}{\mathbb{T}}
\newcommand{\nrm}[1]{\lVert #1\rVert}
\newcommand{\ip}[2]{\langle #1, #2\rangle}
\newcommand{\cj}[1]{\overline{#1}}
\newcommand{\BMS}{\textup{(28)}}
\begin{document}
\maketitle

% =============================================================================
\section{Introduction and Main Results}\label{sec:intro}
% =============================================================================

Let $\omega = (\omega_k)_{k\ge 0}$ be positive weights with $\omega_0 = 1$,
and let $H^2_\omega$ be the space of power series $g = \sum g_k z^k$ with
$\nrm{g}_\omega^2 = \sum_k \omega_k |g_k|^2 < \infty$. For a polynomial $f$
and an integer $n \ge 0$, the optimal polynomial approximant $q_n$ of $1/f$
is the polynomial of degree at most $n$ that minimizes
$\nrm{1 - qf}_\omega$; we write
\[
r_n = 1 - q_n f
\]
for the residual. Bénéteau and Centner, in a survey whose standing
hypothesis on the weights is
\begin{equation}\label{eq:ar}
\omega_k > 0,\qquad \omega_0 = 1,\qquad \omega_k/\omega_{k+1} \to 1,
\end{equation}
asked the following question~\cite[Open Question~6, p.~24]{bc2021}.

\begin{quote}
\emph{Suppose $f$ is a polynomial with zeros $Z(f)$ in the complement of
$\D$ and let $q_n$ be the $n$-th opa of $1/f$ in $H^2_\omega$. For which
weights $\{\omega_k\}_{k\in\N}$ is it true that $1 - q_n f$ converges to
$0$ uniformly on compact subsets of $\cD \smallsetminus Z(f)$?}
\end{quote}

For polynomials with \emph{simple} zeros two answers were known. Bénéteau,
Manolaki and Seco proved convergence when all zeros lie on the circle $\T$
and the weight is monotone, has $\sum 1/\omega_k = \infty$, and satisfies
their doubling condition
\begin{equation}
C^{-1}\omega_j \le \omega_k \le C\omega_j \qquad (0 \le j \le k \le 2j+1)
\tag{28}
\end{equation}
\cite[Theorem~6.1]{bms2021}. Acuaviva and Seco proved it for simple zeros on
or outside $\T$ under their Definition~1.2: $\omega$ monotone,
$\omega_0 = 1$, $\omega_n/\omega_{n-\sqrt{n}} \to 1$ and
$\sum 1/\omega_k = \infty$ \cite[Theorem~1.5]{as2022}. They also proved
that the Wiener norms $\sum_k |[z^k] r_n|$ stay bounded
\cite[Theorem~1.4]{as2022}, and closed with the expectation that simplicity
can be removed: ``Finally, it seems desirable to remove our requirement
that the zeros of the function in study be simple. Although we believe this
to be possible, we decided not to include such complications in here''
\cite[\S5, p.~23]{as2022}.

This paper treats zeros of arbitrary multiplicity. Throughout, $f$ is a
nonzero complex polynomial with no zero in the open disk $\D$; its zeros on
$\T$ and outside $\cD$ may have any multiplicity. We write $d = \deg f$,
$N = n + d$, $W_k = 1/\omega_k$ and $S_N = \sum_{k=0}^N W_k$. ``Compact
convergence for $f$'' means that $\sup_K |r_n| \to 0$ for every nonempty
compact set $K \subseteq \{z : |z| \le 1,\ f(z) \ne 0\}$.

\begin{highlightbox}
\begin{theorem}[Criterion under the doubling condition]\label{thm:doubling}
Let $\omega$ satisfy \eqref{eq:ar} and \BMS. Then compact convergence for
$f$ holds if and only if $f$ has no zero on $\T$ or
$\sum_{k\ge 0} 1/\omega_k = \infty$.
\end{theorem}
\begin{theorem}[A cyclic cubic]\label{thm:cubic}
Let $f(z) = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$. Then
$\omega$ is positive and nonincreasing with $\omega_0 = 1$,
$\omega_n/\omega_{n-\sqrt{n}} \to 1$ and $\sum_{k\ge 0} 1/\omega_k = \infty$;
$f$ is cyclic in $H^2_\omega$; and
\[
\lim_{n\to\infty}\frac{(-1)^N r_n(-1)}{N^{1/5}} = \val{leadConst},
\qquad
\sum_{k=0}^N |[z^k] r_n| \to \infty.
\]
\end{theorem}
\end{highlightbox}

Theorem~\ref{thm:doubling} answers OQ6 under the doubling condition
(BMS~(28)), for zeros of every multiplicity on and outside $\T$ and without
monotonicity of $\omega$. For simple zeros its conclusion overlaps
\cite[Theorem~6.1]{bms2021} and \cite[Theorem~1.5]{as2022} on the weights
that both sets of hypotheses admit. The four weight properties in
Theorem~\ref{thm:cubic} are the clauses of Definition~1.2 of~\cite{as2022},
so Theorem~\ref{thm:cubic} refutes the printed expectation of
Acuaviva--Seco p.~23: for a weight of their Definition~1.2 and a cyclic $f$
with one triple zero, both conclusions of their Theorems~1.4 and~1.5 fail.
Their theorems assume simple zeros and are not contradicted. (In the
deposited Lean~4 audit, the named Definition~1.2 claim C4 is graded
\emph{different} and excluded from the formal count because the deposit's
statement file did not print the clauses of Definition~1.2; every other
audited deposit claim is graded exact, and Section~\ref{sec:trust-boundary}
reports the manuscript's claim-by-claim trust boundary.)

That residuals can be unbounded on $\T \smallsetminus Z(f)$ for a weight with
$\omega_k/\omega_{k+1} \to 1$ follows, by our computation, from an earlier
lemma of Søvik~\cite[Lemma~3]{sovik2026}, proved for $(1-z)^2$ and a block weight that
lies outside Definition~1.2 of~\cite{as2022}, along a subsequence of $n$; his
stated result~\cite[Theorem~2]{sovik2026} concerns the zeros of $q_n$. Section~\ref{sec:prior} compares Theorem~\ref{thm:cubic} with it.
Written proofs (not in Lean; listed uncovered (M1) in the deposit) refine
Theorem~\ref{thm:cubic} with a second term
$(-1)^N r_n(-1) = \val{leadConst}\,N^{1/5} + \val{secondConst}\,N^{-1/5} +
O(N^{-2/5})$ (Corollary~\ref{cor:cubic-second}) and establish the
corresponding law for every $(1-z)^m$ and $\exp(-k^\alpha)$,
$0 < \alpha < 1$ (Theorem~\ref{thm:general}), whose threshold is
$m\alpha = 1$ (Corollary~\ref{cor:threshold}).

This paper does not treat weights outside \BMS{} other than the stretched
exponential weights $\exp(-k^\alpha)$ of Theorem~\ref{thm:general}. Søvik's
block weight~\cite[(2)]{sovik2026} is an example outside both. For $f = (1-z)^2$,
\cite[Lemma~3]{sovik2026} at $s = 0$ gives, by our computation
(Section~\ref{sec:prior}), that at each fixed
$\zeta \in \T\smallsetminus\{1\}$ the residuals for this weight satisfy
$|r_n(\zeta)| \to \infty$ along $n = M_m - 2$, $m$ even, $M_m = 4^m$ (one
sequence of $n$ for all $\zeta$); his~\cite[Theorem~2]{sovik2026} uses the
lemma to locate zeros of $q_n$.

\begin{corollary}[All polynomials at once]\label{cor:all}
Let $\omega$ satisfy \eqref{eq:ar} and \BMS. Compact convergence holds for
every nonzero polynomial $f$ without zeros in $\D$ if and only if
$\sum_k 1/\omega_k = \infty$; for the converse it suffices to test
$f(z) = 1 - z$.
\end{corollary}

\begin{corollary}[Power weights]\label{cor:power}
Let $\omega_k = (k+1)^a$ with $a \in \mathbb{R}$. If $f$ has a zero on $\T$,
compact convergence for $f$ holds if and only if $a \le 1$. If $f$ has no
zero on $\T$, it holds for every $a$.
\end{corollary}

Table~\ref{tab:compare} sets the main results beside the earlier results.

\begin{table}[!htbp]
\centering
\caption{Compact convergence of $r_n$ on $\cD \smallsetminus Z(f)$: earlier
results and this paper. ``Multiple'' means zeros of any multiplicity on and
outside $\T$; $m$ is the multiplicity on $\T$.}
\label{tab:compare}
\small
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.21\linewidth}>{\raggedright\arraybackslash}p{0.34\linewidth}>{\raggedright\arraybackslash}p{0.35\linewidth}@{}}
\toprule
Source & Weights & Zeros and conclusion \\
\midrule
\cite[Thm~6.1]{bms2021} & monotone, $\sum 1/\omega_k = \infty$, \BMS & simple, on $\T$; convergence \\
\cite[Thm~1.5]{as2022} & Definition~1.2 & simple; convergence \\
Theorem~\ref{thm:doubling} & \eqref{eq:ar}, \BMS & multiple; convergence if and only if no zero on $\T$ or $\sum 1/\omega_k = \infty$ \\
Theorem~\ref{thm:cubic} & $\exp(-k^{2/5})$ (Definition~1.2) & $(1-z)^3$; $|r_n(-1)| \to \infty$ \\
Theorem~\ref{thm:general} \& Cor.~\ref{cor:threshold} & $\exp(-k^\alpha)$, $0<\alpha<1$ & $(1-z)^m$; convergence if and only if $m\alpha < 1$ (written proof, M1) \\
\cite[Lem~3]{sovik2026} & block weight~(2) & $(1-z)^2$; gives, by our computation, $|r_n(\zeta)| \to \infty$ at each $\zeta \in \T\smallsetminus\{1\}$ along a subsequence \\
\bottomrule
\end{tabular}
\end{table}

\begin{figure*}[!tp]
\centering
\includegraphics[width=0.96\textwidth]{figures/discovery_architecture.png}
\caption{Discovery and proof architecture: (i)~what was found, (ii)~how it
was found, (iii)~how each part is proved. AI systems wrote the criterion
under \BMS{} first, then the cubic as a test of the expectation
of~\cite[p.~23]{as2022}, then the general stretched-exponential law
(Theorem~\ref{thm:general}, written proof only). Every result has a written
proof in Section~\ref{sec:proofs}; the Lean~4 share is stated in
Section~\ref{sec:trust-boundary}. Script:
\texttt{figures/make\_discovery\_architecture.py}.}
\label{fig:arch}
\end{figure*}

Every residual in this paper comes from one finite Gram system
(Lemma~\ref{lem:kernel}): the coefficients of $r_n$ are
$[z^k] r_n = W_k\,p(k)$, where $p$ lies in the span of the sequences
$k \mapsto \cj{\lambda}^k k^h$ over the zeros $\lambda$ of $f$ and $h$ below
their multiplicities. For a single zero at $1$ this is
\cite[Theorem~7.1]{bms2021}. The box below runs the system for $(1-z)^3$
and the weight $\omega_k = 1/(k+1)$, which satisfies \eqref{eq:ar} and
\BMS{} and has $\sum 1/\omega_k = \infty$.

\begin{pythonbox}{Concept in Action: the Gram system for $(1-z)^3$ (run verbatim by \texttt{compute.py})}
\begin{Verbatim}
from fractions import Fraction as F
# Gram system for f = (1 - z)^3 and the weight 1/(k + 1)
def det(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    return a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

for N in (10, 20, 40):
    W = range(1, N + 2)
    M = [sum(w * k**q for k, w in enumerate(W))
         for q in range(5)]
    E = [[F(M[i + l]) for l in range(3)] for i in range(3)]
    p = [det([[F(r == 0) if l == i else E[r][l]
               for l in range(3)] for r in range(3)])
         / det(E) for i in range(3)]
    c = [w * (p[0] + p[1]*k + p[2]*k*k)
         for k, w in enumerate(W)]
    assert sum(c) == 1
    assert all(sum(k**h * x for k, x in enumerate(c)) == 0
               for h in (1, 2))
    s = sum((-1)**k * x for k, x in enumerate(c))
    print(N, c[0], s)
\end{Verbatim}
\end{pythonbox}

The asserts check $r_n(1) = 1$ and $r_n'(1) = r_n''(1) = 0$, that is,
$(1-z)^3$ divides $1 - r_n$. The box prints the exact rationals
$r_n(0) = \nrm{r_n}_\omega^2$ and $r_n(-1)$; rounded down, $r_n(-1)$ is
$\val{boxRminus10}$, $\val{boxRminus20}$ and $\val{boxRminus40}$ at
$N = 10, 20, 40$, as Theorem~\ref{thm:doubling} predicts for this weight.
For the weight of Theorem~\ref{thm:cubic} the same system gives values at
$-1$ that grow like $N^{1/5}$.

The following sections prove these results. First,
Section~\ref{sec:setup} fixes the hypotheses and proves the Gram
representation. Second, Section~\ref{sec:proofs} proves
Theorem~\ref{thm:doubling}, then Theorems~\ref{thm:cubic}
and~\ref{thm:general} and their corollaries. Third,
Section~\ref{sec:computation} lists the exact computations and the
certified numerics, Section~\ref{sec:trust-boundary} states what is in
Lean~4, and Section~\ref{sec:prior} compares prior work and states the
scope.

% =============================================================================
\section{Definitions and Setup}\label{sec:setup}
% =============================================================================

\emph{Weights.} Every weight is a sequence of positive reals with
$\omega_0 = 1$. Condition \eqref{eq:ar} adds $\omega_k/\omega_{k+1} \to 1$.
Condition \BMS{} is the doubling condition of
\cite[\S6]{bms2021}: a constant $C \ge 1$ with
$C^{-1}\omega_j \le \omega_k \le C\omega_j$ whenever $0 \le j \le k \le
2j+1$. Their (27) is $\sum 1/\omega_k = \infty$. Definition~1.2 of
\cite{as2022} asks for a monotone weight with $\omega_0 = 1$,
$\omega_n/\omega_{n-\sqrt{n}} \to 1$ and $\sum_{k\ge 1} 1/\omega_k = \infty$.

\emph{Approximants.} For a polynomial $g$ write $[z^k]g$ for its $k$-th
coefficient. The space of polynomials of degree at most $n$ is $P_n$, and
the zero polynomial is in $P_n$. Since $\omega_k > 0$, $\nrm{\cdot}_\omega$
is a Hilbert norm on $P_{N}$.

\begin{proposition}[Existence, uniqueness, and injectivity]\label{prop:exists-unique}
For every nonzero complex polynomial $f$, multiplication $p \mapsto pf$ is
injective; for every positive weight $\omega$ with $\omega_0 = 1$ and every
$n \ge 0$, there is a unique polynomial $q_n \in P_n$ minimizing
$\nrm{1 - qf}_\omega$.
\end{proposition}

\begin{proof}
Because $\C[z]$ is an integral domain and $f \ne 0$, multiplication by $f$
is injective. Hence $fP_n$ is a finite-dimensional subspace of the Hilbert
space $(P_N, \nrm{\cdot}_\omega)$, so $1$ has a unique orthogonal projection
$q_n f$ onto $fP_n$, and injectivity makes $q_n$ unique.
\end{proof}

\begin{lemma}[Zero admissibility and empty compact sets]\label{lem:zero-empty}
For every $n \ge 0$, the zero polynomial has degree at most $n$ (so
$0 \in P_n$); for every polynomial $f$ and sequence $(q_n)$, the residuals
$r_n = 1 - q_n f$ converge uniformly to $0$ on the empty set $\emptyset$.
\end{lemma}

\begin{proof}
Both statements hold by definition of $P_n$ and vacuity of uniform
quantification over $\emptyset$.
\end{proof}

If $f$ is constant, $q_n = 1/f$ and $r_n = 0$; from now on $d \ge 1$
whenever a proof uses the zeros of $f$. Since $f$ has no zero in $\D$,
every zero $\lambda$ of $f$ has $|\lambda| \ge 1$; in particular
$f(0) \ne 0$ and $0$ belongs to every admissible compact set we use.

\begin{lemma}[Gram representation]\label{lem:kernel}
Let $f$ have distinct zeros $\lambda$ with multiplicities $m_\lambda$, and
let $E$ be the space of functions on $\{0,\dots,N\}$ spanned by
$k \mapsto \cj{\lambda}^k k^h$ with $0 \le h < m_\lambda$. Give $E$ the
inner product $\ip{a}{b}_W = \sum_{k=0}^N W_k\, a(k)\cj{b(k)}$, and let
$p \in E$ be the vector with $\ip{p}{a}_W = \cj{a(0)}$ for every $a \in E$.
Then
\begin{gather*}
[z^k] r_n = W_k\, p(k) \quad (0 \le k \le N),\\
\nrm{r_n}_\omega^2 = r_n(0) = p(0) = \sup_{a\in E,\ \nrm{a}_W \le 1}
|a(0)|^2 .
\end{gather*}
\end{lemma}

\begin{proof}
Let $r$ be a polynomial of degree at most $N$ with coefficients $c_k$. The
polynomial $1 - r$ lies in $fP_n$ if and only if $f$ divides $1 - r$: if
$1 - r = qf$, then $\deg q \le N - d = n$, and conversely. Divisibility by
$f$ means $r(\lambda) = 1$ and $r^{(h)}(\lambda) = 0$ for
$1 \le h < m_\lambda$, at every zero $\lambda$. Since
$\lambda^h r^{(h)}(\lambda) = \sum_k c_k\, k(k-1)\cdots(k-h+1)\,\lambda^k$
and $\lambda \ne 0$, and the falling factorials of degree $h < m_\lambda$
span the polynomials of degree less than $m_\lambda$, these conditions say that
\begin{equation}\label{eq:moments}
\sum_{k=0}^N c_k\, \lambda^k P(k) = P(0)
\end{equation}
for every polynomial $P$ with $\deg P < m_\lambda$.
As $P$ runs over these polynomials so does $\cj{P}$, so \eqref{eq:moments}
for all zeros is $\sum_k c_k \cj{a(k)} = \cj{a(0)}$ for every $a \in E$.
The coefficients $c_k = W_k p(k)$ satisfy it, because
$\sum_k W_k p(k)\cj{a(k)} = \ip{p}{a}_W$. If $c + \delta$ also satisfies
it, then $\sum_k \delta_k \cj{a(k)} = 0$ for all $a \in E$, and taking
$a = p$ gives $\sum_k \omega_k \delta_k \cj{c_k} = \sum_k \delta_k
\cj{p(k)} = 0$. Hence $\nrm{c + \delta}_\omega^2 = \nrm{c}_\omega^2 +
\nrm{\delta}_\omega^2$, so $c$ is the unique minimizer and $r_n$ has the
stated coefficients. Finally
$\nrm{r_n}_\omega^2 = \sum_k W_k |p(k)|^2 = \ip{p}{p}_W = \cj{p(0)}$, so
$p(0)$ is real and nonnegative, $r_n(0) = W_0\,p(0) = p(0)$, and
$\nrm{p}_W^2 = p(0)$ is the squared norm of evaluation at $0$ on $E$.
\end{proof}

For $f = (z-1)^d$ the lemma is \cite[Theorem~7.1]{bms2021}: there
$[z^k] r_n$ is $1/\omega_k$ times a polynomial of degree less than $d$
determined by a $d \times d$ moment system. For several zeros with
multiplicities, \cite[\S8(G)]{bms2021} describes the conditions in outline:
``the conditions that one will need to impose to determine the coefficients
are that the corresponding derivatives (up to multiplicity of the zeros
minus 1) cancel at the selected points''. The proof above follows the same
orthogonality argument.

\emph{Reversed coordinates.} For the stretched exponential weights
$\omega_k = \exp(-k^\alpha)$ ($0 < \alpha < 1$) and $f = (1-z)^m$ ($m \ge 1$)
of Theorems~\ref{thm:cubic} and~\ref{thm:general}, we index from the top
coefficient. Put $j = N - k$, $L = N^{1-\alpha}/\alpha$,
$U = \alpha N^\alpha = N/L$,
\[
b_j = \frac{W_{N-j}}{W_N} = e^{-\psi(j)},\quad
\psi(j) = N^\alpha - (N-j)^\alpha,\quad x_j = \frac{j}{L}.
\]
The point $k = 0$ is $j = N$, where $x_N = U$. Writing
$\tilde p(j) = W_N\,p(N-j)$, Lemma~\ref{lem:kernel} becomes
\begin{equation}\label{eq:reversed}
[z^{N-j}] r_n = b_j\,\tilde p(j), \qquad
\sum_{j=0}^N b_j\, \tilde p(j)\cj{a(j)} = \cj{a(N)} \text{ for all } a.
\end{equation}
Put $s = m - 1$, $M_q = L^{-1}\sum_{j=0}^N b_j x_j^q$,
$A = (M_{i+l})_{i,l=0}^{s}$ and $v(u) = (1, u, \dots, u^s)^{\mathsf T}$.
The matrix $A$ is a Gram matrix of the monomials of degree at most $s$ on
$N + 1 > s$ points, so it is positive definite. Writing
$\tilde p(j) = L^{-1}\sum_l \kappa_l x_j^l$, \eqref{eq:reversed} with
$a(j) = x_j^i$ reads $A\kappa = v(U)$. Hence
\begin{equation}\label{eq:endpoint}
\begin{gathered}
(-1)^N r_n(-1) = \frac{1}{L}\sum_{l=0}^{s}\kappa_l T_l,\\
T_l = \sum_{j=0}^N (-1)^j b_j x_j^l,\qquad \kappa = A^{-1}v(U),
\end{gathered}
\end{equation}
and $[z^{N-j}] r_n = L^{-1} b_j \sum_l \kappa_l x_j^l$. All quantities are
real.

% =============================================================================
\section{Proof of the Main Results}\label{sec:proofs}
% =============================================================================

\subsection{Two elementary cases}

\begin{lemma}[Necessity at a circle zero]\label{lem:nec}
Let $\omega$ be any weight. If $f(\zeta) = 0$ for some $\zeta \in \T$, then
$r_n(0) \ge 1/S_N$ for every $n$. If moreover $\sum_k 1/\omega_k <
\infty$, compact convergence for $f$ fails on $K = \{0\}$.
\end{lemma}

\begin{proof}
Since $f$ divides $1 - r_n$, $r_n(\zeta) = 1$. By the Cauchy--Schwarz
inequality, $1 = |\sum_k [z^k]r_n\,\zeta^k| \le \nrm{r_n}_\omega
S_N^{1/2}$, so $r_n(0) = \nrm{r_n}_\omega^2 \ge 1/S_N \ge 1/\sum_k W_k$
by Lemma~\ref{lem:kernel}. The set $\{0\}$ is admissible since $f(0)\ne0$.
\end{proof}

\begin{lemma}[Polynomial growth under (28)]\label{lem:growth}
Under \BMS{} with constant $C$, $C^{-1}\omega_{\lfloor k/2\rfloor} \le
\omega_k \le C\omega_{\lfloor k/2\rfloor}$ for every $k$, and both
$W_k/W_N$ and $W_N/W_k$ are at most $C^{2}(N+1)^{2\log_2 C}$ for
$0 \le k \le N$. On the terminal block $\lfloor N/2\rfloor < k \le N$,
$C^{-2} \le W_k/W_N \le C^2$.
\end{lemma}

\begin{proof}
With $j = \lfloor k/2\rfloor$ we have $j \le k \le 2j+1$, which gives the
first claim. Iterating $k \mapsto \lfloor k/2\rfloor$ reaches $0$ after at
most $1 + \log_2 \max(k,1)$ steps, so $W_k/W_0$ and $W_0/W_k$ are at most
$C^{1 + \log_2(N+1)} = C (N+1)^{\log_2 C}$ for $k \le N$; multiply the two
bounds for $k$ and $N$. On the terminal block both $k$ and $N$ lie in
$[j, 2j+1]$ with $j = \lfloor N/2\rfloor$.
\end{proof}

\begin{lemma}[No zero on the circle]\label{lem:exterior-only}
Let $\omega$ satisfy \BMS. If $f$ is nonconstant and has no zero on $\T$,
then $\sup_{|z|\le 1}|r_n(z)| \to 0$ exponentially fast.
\end{lemma}

\begin{proof}
Choose $1 < R < \min\{|\lambda| : f(\lambda) = 0\}$. The function $1/f$ is
holomorphic on $\{|z| < R'\}$ for some $R' > R$, so by Cauchy's estimate its
Taylor coefficients $a_k$ satisfy $|a_k| \le C_f R^{-k}$. Let $t_n$ be the
Taylor polynomial of $1/f$ of degree $n$. Then $1 - t_n f = f\cdot\sum_{k>n}
a_k z^k$ is a polynomial of degree at most $N$ divisible by $z^{n+1}$, and
each of its at most $d$ nonzero coefficients is bounded by
$C_f R^{-n}\sum_i |[z^i]f|$. Under \BMS{}, Lemma~\ref{lem:growth} bounds
$\omega_k$ for $k \le N$ by a polynomial in $N$, so optimality gives
$\nrm{r_n}_\omega \le \nrm{1 - t_n f}_\omega \le C(N+1)^{B}R^{-n}$ for
constants $C, B$. By the Cauchy--Schwarz inequality,
$|r_n(z)| \le S_N^{1/2}\nrm{r_n}_\omega$ for $|z| \le 1$, and
$S_N \le (N+1)\max_{k\le N} W_k$ grows at most polynomially under \BMS, so
the product tends to $0$ exponentially fast.
\end{proof}

\subsection{The doubling condition: proof of Theorem~\ref{thm:doubling}}
\label{sec:proof-doubling}

In this subsection $\omega$ satisfies \eqref{eq:ar} and \BMS, $f$ has at
least one zero on $\T$, and $S_N \to \infty$. Constants $C, c > 0$ depend
only on $f$ and $\omega$, never on $n$ or on a block location. Let
$\zeta_1, \dots, \zeta_P$ be the distinct zeros on $\T$, with multiplicities
$\mu_j$, and let $B \subseteq E$ be their part:
$u(k) = \sum_j \cj{\zeta_j}^k p_j(k)$ with $\deg p_j < \mu_j$.

\begin{lemma}[Gram bound on a block]\label{lem:block}
For an interval $I = [a, a+L-1]$ of integers write
$p_j(a + Lx) = \sum_h \beta_{jh} x^h$. There are $L_0 \ge 2$ and $c > 0$
such that for all $L \ge L_0$, all $a \ge 0$ and all $u \in B$,
\[
\frac{1}{L}\sum_{k\in I}|u(k)|^2 \ge c\sum_{j,h}|\beta_{jh}|^2 .
\]
If moreover $a \le 2L$, then each of $|p_j(0)|$, $\sup_{k\in I}|p_j(k)|$
and $L\sup_{k\in I}|p_j(k+1) - p_j(k)|$ is at most $C$ times
$\bigl(L^{-1}\sum_{k\in I}|u(k)|^2\bigr)^{1/2}$.
\end{lemma}

\begin{proof}
The left side is a Hermitian form in the $\beta_{jh}$ with entries
$L^{-1}\sum_{i=0}^{L-1} w^{a+i} (i/L)^{h+h'}$, where
$w = \zeta_j\cj{\zeta_{j'}}$. On a diagonal block ($j = j'$, $w = 1$) the
entry is a left-endpoint Riemann sum of $\int_0^1 x^{h+h'}\,dx$ for a
monotone function bounded by $1$, so it differs from the integral by at most
$1/L$, whatever $a$ is. The limiting diagonal blocks are Hilbert matrices,
which are positive definite since $\int_0^1|q|^2 > 0$ for every nonzero
polynomial $q$. On an off-diagonal block, $w \in \T\smallsetminus\{1\}$, the
partial sums of $w^i$ are bounded by $2/|1-w|$, and Abel summation against
the nondecreasing sequence $(i/L)^{h+h'} \in [0,1]$ bounds the entry by
$4/(L|1-w|)$, again uniformly in $a$. An entrywise error at most $\eta$
changes the form by at most $\eta D$ times $\sum|\beta_{jh}|^2$, where
$D = \sum_j \mu_j$. Choosing $L_0$ with $\eta D$ below half the least
eigenvalue of the limit proves the first claim.

For the second, $p_j(0) = \sum_h \beta_{jh}(-a/L)^h$ with
$|a/L| \le 2$; for $k \in I$ the point $x = (k-a)/L$ lies in $[0,1)$; and
$p_j(k+1) - p_j(k)$ is the change of $\sum_h\beta_{jh}x^h$ between $x$ and
$x + 1/L$, both in $[0,1]$, which is at most $L^{-1}\sum_h h|\beta_{jh}|$.
Each quantity is thus at most a constant times $(\sum|\beta_{jh}|^2)^{1/2}$,
and the first claim finishes the proof.
\end{proof}

\begin{lemma}[Dyadic blocks]\label{lem:dyadic}
Let $N \ge L_0$. Starting from $M = N$, while $M \ge 2L_0$ remove the block
$[\lfloor M/2\rfloor + 1, M]$ and replace $M$ by $\lfloor M/2\rfloor$; keep
the rest $[0, M]$ as a last block. Put $\mu(I) = \sum_{k\in I} W_k$. Then
for every $u \in B$,
\[
S_N|u(0)|^2 \le C\nrm{u}_W^2,\qquad
\sum_I \mu(I)\, H_j(I) \le C S_N^{1/2}\nrm{u}_W ,
\]
where $H_j(I)$ is $\sup_I |p_j|$ or $L(I)\sup_I|p_j(k+1)-p_j(k)|$, $L(I)$ is
the length of $I$, and the sums run over the blocks.
\end{lemma}

\begin{proof}
A removed block has length $L = \lceil M/2\rceil \ge L_0$ and starts at
$a = \lfloor M/2\rfloor + 1 \le 2L$, and it lies in $[j, 2j+1]$ with
$j = \lfloor M/2\rfloor$, so its weights $W_k$ agree within the factor
$C^2$ by \BMS. The last block has length between $L_0 + 1$ and $2L_0$ and
lies in the fixed prefix $[0, 2L_0]$, where the finitely many positive
weights also agree within a fixed factor. Hence $\mu(I) \le C L\, W_k$ for
every $k \in I$, and Lemma~\ref{lem:block} gives
$\mu(I)\,Q(I)^2 \le C\sum_{k\in I} W_k|u(k)|^2$ for each of the three
quantities $Q(I)$ there. Summing over the blocks with $Q = |p_j(0)|$, which
does not depend on $I$, gives $S_N|p_j(0)|^2 \le C\nrm{u}_W^2$, and
$u(0) = \sum_j p_j(0)$. For the other two, the Cauchy--Schwarz inequality
over the blocks gives $\sum_I \mu(I)H_j(I) \le (\sum_I\mu(I))^{1/2}
(\sum_I \mu(I) H_j(I)^2)^{1/2} \le C S_N^{1/2}\nrm{u}_W$.
\end{proof}

\begin{lemma}[Exterior zeros]\label{lem:exterior}
Let $e$ lie in the part of $E$ spanned by the zeros with $|\lambda| > 1$,
written as $e(N - t) = \sum_{\lambda,h} \gamma_{\lambda h} t^h
\cj{\lambda}^{-t}$, and let $\rho = \max |\lambda|^{-1} < 1$ and $H$ the
largest multiplicity. For large $N$:
\begin{enumerate}
\item $c\,W_N^{1/2}|\gamma| \le \nrm{e}_W \le C W_N^{1/2}|\gamma|$ and
$\sum_k W_k|e(k)| \le C W_N|\gamma|$;
\item $|\ip{u}{e}_W| \le C N^{-1/2}\nrm{u}_W\nrm{e}_W$ for $u \in B$;
\item $\nrm{u}_W, \nrm{e}_W \le 2\nrm{u + e}_W$, and the norm of
evaluation at $0$ on $E$ is at most $C S_N^{-1/2}$.
\end{enumerate}
\end{lemma}

\begin{proof}
The span of $k \mapsto \cj{\lambda}^k p(k)$, $\deg p < m_\lambda$, equals the
span of $t^h\cj{\lambda}^{-t}$ in $t = N - k$, since $\cj{\lambda}^k =
\cj{\lambda}^N\cj{\lambda}^{-t}$. Clearly $|e(N-t)| \le C(1+t)^H\rho^t
|\gamma|$. On the terminal block ($t < \lceil N/2\rceil$) the ratios
$W_{N-t}/W_N$ lie in $[C^{-2}, C^2]$ (Lemma~\ref{lem:growth}), and
$\sum_t (1+t)^{2H}\rho^{2t} < \infty$. On the rest, $W_{N-t}/W_N$ is at most a
polynomial in $N$ while $(1+t)^{2H}\rho^{2t} \le C(1+N)^{2H}\rho^{N}$, so
that part is $o(W_N)|\gamma|^2$. This gives the upper bounds in~(1). For
the lower bound let $D'$ be the number of coordinates of $\gamma$. For
$N \ge 2D'$,
$\nrm{e}_W^2 \ge C^{-2} W_N \sum_{t<D'}|e(N-t)|^2$, and the map from $\gamma$
to $(e(N-t))_{t<D'}$ does not depend on $N$. It is injective: the sequences
$t \mapsto t^h v^t$ ($v = \cj{\lambda}^{-1}$) solve the linear recurrence
with characteristic polynomial $\prod (X - v)^{m_\lambda}$ of order $D'$, so
a combination vanishing at $t < D'$ vanishes for all $t$; and they are
linearly independent, since the generating function of $t^h v^t$ is
rational with a pole of exact order $h + 1$ at $1/v$. So
$\sum_{t<D'}|e(N-t)|^2 \ge c|\gamma|^2$.

For~(2), apply Lemma~\ref{lem:block} on the terminal block $I$, which is
the first block removed in Lemma~\ref{lem:dyadic}; there
$\mu(I) \ge cNW_N$, so $\sup_I |u| \le C\nrm{u}_W (NW_N)^{-1/2}$. Hence the
part of $\ip{u}{e}_W$ over $I$ is at most $C\nrm{u}_W(NW_N)^{-1/2}\,W_N
|\gamma| \le CN^{-1/2}\nrm{u}_W\nrm{e}_W$ by~(1). The part over the other
indices is at most $\nrm{u}_W$ times
$(\sum_{t\ge\lceil N/2\rceil}W_{N-t}|e(N-t)|^2)^{1/2} = o(N^{-1/2})
\nrm{e}_W$ by the polynomial-times-exponential bound above.

For~(3), (2) gives $\nrm{u+e}_W^2 \ge (1 - CN^{-1/2})(\nrm{u}_W^2 +
\nrm{e}_W^2)$, which is at least half the bracket for large $N$. Then
$|u(0)| \le CS_N^{-1/2}\nrm{u}_W$ by Lemma~\ref{lem:dyadic}, and
$|e(0)| \le C(1+N)^H\rho^N|\gamma| \le C(1+N)^H\rho^N W_N^{-1/2}
\nrm{e}_W$, which is $o(S_N^{-1/2})\nrm{e}_W$ because $S_N/W_N \le
(N+1)\max_k W_k/W_N$ is polynomial in $N$. If $f$ has no zero outside
$\cD$, Lemma~\ref{lem:dyadic} alone gives the bound.
\end{proof}

\begin{lemma}[Convergence away from the circle zeros]\label{lem:conv}
Under the standing assumptions of this subsection, $\sup_K|r_n| \to 0$ for
every nonempty compact $K \subseteq \cD\smallsetminus Z(f)$.
\end{lemma}

\begin{proof}
By Lemmas~\ref{lem:kernel} and~\ref{lem:exterior}, $\nrm{p}_W \le
CS_N^{-1/2}$, and its parts satisfy $\nrm{u}_W,\nrm{e}_W \le CS_N^{-1/2}$.
The exterior part of $r_n$ is $\sum_k W_k e(k)z^k$, bounded on $\cD$ by
$\sum_k W_k|e(k)| \le CW_N^{1/2}\nrm{e}_W \le C(W_N/S_N)^{1/2}$, which tends
to $0$ since $S_N \ge \mu(I) \ge cNW_N$ for the terminal block $I$.

For the circle part, Lemma~\ref{lem:dyadic} gives
$\sum_I\mu(I)\sup_I|p_j| \le C$ and
$\sum_I \mu(I)L(I)\sup_I|p_j(k+1)-p_j(k)| \le C$, uniformly in $N$.
Lemma~\ref{lem:block} on the fixed block $[0, L_0-1]$ bounds the
coefficients of $p_j$ by a constant times
$(\max_{k<L_0}\omega_k)^{1/2}\nrm{u}_W \to 0$, so $p_j$ and its differences
tend to $0$ uniformly on every fixed prefix. Write $\Delta g(k) =
g(k+1) - g(k)$. Blocks of length at least $K'$ contribute at most $C/K'$ to
$\sum_{k<N}W_k|\Delta p_j(k)|$, and a block of length below $K' \ge L_0$
lies in $[0, 2K']$, where the contribution tends to $0$; so
$\sum_{k<N} W_k|\Delta p_j(k)| \to 0$. By \eqref{eq:ar},
$\eta_k = |W_{k+1}/W_k - 1| \to 0$ and $W_{k+1} \le C W_k$; splitting at a
fixed prefix and using $\sum_k W_k|p_j(k)| \le \sum_I\mu(I)\sup_I|p_j| \le
C$ gives $\sum_{k<N}\eta_k W_k|p_j(k)| \to 0$. With
$a_k = W_k p_j(k)$, the identity $\Delta a(k) = W_{k+1}\Delta p_j(k) +
(W_{k+1} - W_k)p_j(k)$ yields $\sum_{k<N}|\Delta a(k)| \to 0$. Also
$a_0 \to 0$, and $W_N|p_j(N)| \le C/N$ because $\mu(I)\sup_I|p_j| \le C$
on the terminal block.

Extend $a$ by $a_{-1} = a_{N+1} = 0$. For $|w| \le 1$,
\begin{equation}\label{eq:abel}
(1 - w)\sum_{k=0}^N a_k w^k = \sum_{k=0}^{N+1}(a_k - a_{k-1})w^k ,
\end{equation}
which is at most $|a_0| + \sum_{k<N}|\Delta a(k)| + |a_N| \to 0$. With
$w = \cj{\zeta_j}z$ and $z \in K$, $|1 - w| = |\zeta_j - z| \ge
\operatorname{dist}(K, \zeta_j) > 0$. Summing over the finitely many
$\zeta_j$ proves the lemma.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:doubling} and its corollaries]
If $f$ is constant, $r_n = 0$. If $f$ is nonconstant without zeros on $\T$,
Lemma~\ref{lem:exterior-only} gives convergence on all of $\cD$. If $f$ has a
zero on $\T$ and $\sum_k 1/\omega_k < \infty$, Lemma~\ref{lem:nec} shows that
compact convergence fails. If $f$ has a zero on $\T$ and
$\sum_k 1/\omega_k = \infty$, Lemma~\ref{lem:conv} gives it. For
Corollary~\ref{cor:all}, one direction is the theorem and the other is
Lemma~\ref{lem:nec} with $f = 1 - z$. For Corollary~\ref{cor:power}, the
weight $(k+1)^a$ satisfies \eqref{eq:ar} and \BMS{} with $C = 2^{|a|}$,
since $(k+1)/(j+1) \in [1, 2]$ for $j \le k \le 2j+1$, and
$\sum_k (k+1)^{-a} = \infty$ exactly when $a \le 1$.
\end{proof}

The proof uses \eqref{eq:ar} only in Lemma~\ref{lem:conv}, and monotonicity
nowhere. No conclusion of \cite[Theorem~1.5]{as2022} or
\cite[Theorem~6.1]{bms2021} is used.

\subsection{Stretched exponential weights: Theorems~\ref{thm:cubic}
and~\ref{thm:general}}\label{sec:proof-cubic}

In this subsection $f = (1-z)^m$ with $m \ge 1$, $s = m - 1$,
$\omega_k = \exp(-k^\alpha)$ with $0 < \alpha < 1$, and $\beta = 1 - \alpha$.
In the notation of Section~\ref{sec:setup},
$L = N^{1-\alpha}/\alpha \ge 1$ and $U = \alpha N^\alpha$.
Theorem~\ref{thm:general}, Corollary~\ref{cor:threshold} and
Corollary~\ref{cor:cubic-second} below rest on written proofs only (not in
Lean; listed uncovered (M1) in the deposit).

\begin{theorem}[Every multiplicity and exponent; written proof, M1]\label{thm:general}
With $c_1 = m\bigl[\beta(3m-1)/2 - (m-1)\bigr]$,
\[
(-1)^N r_n(-1) = \frac{(-1)^{m-1}\alpha^m N^{m\alpha-1}}{2\,(m-1)!}
\Bigl(1 + \frac{c_1}{U} + O\bigl(U^{-2} + L^{-1}\bigr)\Bigr).
\]
\end{theorem}

\begin{corollary}[The threshold $m\alpha = 1$; written proof, M1]\label{cor:threshold}
For $f = (1-z)^m$ and $\omega_k = \exp(-k^\alpha)$, compact convergence holds
if and only if $m\alpha < 1$. If $m\alpha > 1$, then $|r_n(-1)| \to \infty$
(compare~\cite[Lemma~3]{sovik2026}); if $m\alpha = 1$, then
$|r_n(-1)| \to \alpha^m/(2(m-1)!)$.
\end{corollary}

\begin{corollary}[Second term for the cubic; written proof, M1]\label{cor:cubic-second}
For $f(z) = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$,
\begin{align*}
(-1)^N r_n(-1) &= \val{leadConst}\,N^{1/5} + \val{secondConst}\,N^{-1/5} \\
&\quad + O\bigl(N^{-2/5}\bigr) \qquad (n\to\infty).
\end{align*}
\end{corollary}

\begin{corollary}[Residual consequences for the cubic]\label{cor:cubic-conseq}
For $f(z) = (1-z)^3$ and $\omega_k = \exp(-k^{2/5})$, $r_n(-1)$ is real for
every $n$, $|r_n(-1)| \to \infty$, and $\nrm{r_n}_\omega \to 0$.
\end{corollary}

\begin{corollary}[Failure of (28) for the cubic weight]\label{cor:cubic-nodoubling}
For $\omega_k = \exp(-k^{2/5})$ and every $j \ge 0$,
$\omega_j/\omega_{2j} = \exp\bigl((2^{2/5}-1)j^{2/5}\bigr)$, which is
unbounded above; hence $\omega$ fails \BMS.
\end{corollary}

Theorem~\ref{thm:cubic} and Corollary~\ref{cor:cubic-second} come from the
case $m = 3$, $\alpha = 2/5$ of Theorem~\ref{thm:general} together with the
weight and cyclicity checks below: there
$\alpha^3/(2\cdot 2!) = \val{leadConst}$, $c_1 = \val{cOne}$ and
$c_1/U = 3N^{-2/5}$, and the relative error
$O(N^{-4/5} + N^{-3/5})$ becomes $O(N^{-2/5})$ after multiplication by
$N^{1/5}$. As for Søvik's block weight (by our computation from \cite[Lemma~3]{sovik2026}), the residuals are unbounded at a point of $\T\smallsetminus Z(f)$ for a weight
with $\omega_k/\omega_{k+1} \to 1$; here the weight satisfies Definition~1.2
of~\cite{as2022}, and the growth holds along the full sequence with an
explicit asymptotic.

\begin{lemma}[The weight near the top]\label{lem:top}
Let $y = j/N$. Then:
\begin{enumerate}
\item $\psi(j) \ge x_j$, so $0 < b_j \le e^{-x_j}$, for $0 \le j \le N$;
\item for $0 \le j \le N/2$,
$0 \le \psi(j) - x_j - \beta x_j^2/(2U) \le \tfrac{8}{3}x_j^3/U^2$;
\item for $0 \le j \le N/2$, $|b_j - e^{-x_j}| \le 2e^{-x_j}x_j^2/U$ and
$|b_j - e^{-x_j}(1 - \beta x_j^2/(2U))| \le e^{-x_j}(\tfrac83 x_j^3 +
2x_j^4)/U^2$.
\end{enumerate}
\end{lemma}

\begin{proof}
$\psi(j) = N^\alpha(1 - (1-y)^\alpha) = N^\alpha\sum_{k\ge1} c_k y^k$ with
$c_k = \alpha(1-\alpha)(2-\alpha)\cdots(k-1-\alpha)/k! > 0$, and the series
converges on $[0,1]$. The term $k = 1$ is $\alpha N^\alpha y = x_j$, which
gives~(1), and the term $k = 2$ is $\beta x_j^2/(2U)$. For $y \le 1/2$ the
Lagrange remainder after $k = 2$ is
$N^\alpha\alpha\beta(2-\alpha)(1-\theta y)^{\alpha-3}y^3/6 \le
N^\alpha\cdot 2\alpha\cdot 8\,y^3/6 = \tfrac83 x_j^3/U^2$, which gives~(2).
For~(3) put $\tau = \psi(j) - x_j \ge 0$. Since $x_j \le U/2$,
(2) gives $\tau \le (\beta/2 + 4/3)x_j^2/U \le 2x_j^2/U$. Then
$|e^{-\tau} - 1| \le \tau$ and $|e^{-\tau} - 1 + \beta x_j^2/(2U)| \le
\tau^2/2 + |\tau - \beta x_j^2/(2U)|$.
\end{proof}

\begin{lemma}[Moments]\label{lem:moments}
Let $R_q = L^{-1}\sum_{j\ge0} e^{-j/L}(j/L)^q$ and $\tau_q =
L^{-1}\sum_{x_j > U/2} e^{-x_j}x_j^q$. Then $|R_q - q!| \le 2q!/L$;
$\tau_q = O(U^qe^{-U/2})$; and
\[
M_q = q! - \frac{\beta\,(q+2)!}{2U} + O\bigl(U^{-2} + L^{-1}\bigr).
\]
\end{lemma}

\begin{proof}
The function $g(x) = x^qe^{-x}$ increases on $[0,q]$ and decreases
afterwards, with maximum $q^qe^{-q} \le q!$, so its total variation on
$[0,\infty)$ is at most $2q!$. A left-endpoint Riemann sum with step $1/L$
differs from $\int_0^\infty g = q!$ by at most the variation divided by
$L$. For $\tau_q$, once $U/2 - 1 \ge q$ each term is at most the integral of
$g$ over the preceding cell, so $\tau_q \le \int_{U/2-1}^\infty g$. For the
expansion, split $M_q - R_q + \beta R_{q+2}/(2U)$ into $j \le N/2$, $N/2 < j
\le N$ and $j > N$. Lemma~\ref{lem:top}(3) bounds the first part by
$(\tfrac83 R_{q+3} + 2R_{q+4})/U^2$. On $j > N/2$ the term
$\beta R_{q+2}/(2U)$ contributes at most $\tau_{q+2}$, and since
$0 < b_j \le e^{-x_j}$ the remaining two pieces have the same sign and
total at most $\tau_q$. Finally $R_{q+2} = (q+2)! + O(1/L)$.
\end{proof}

\begin{lemma}[Alternating sums]\label{lem:alt}
For $N \ge 20$, $U \ge 1$ and every integer $l \ge 0$,
\[
\Bigl|T_l - \frac{\delta_{l0}}{2}\Bigr| \le \frac{2 + 37\, l!}{4L} +
(N+2)\max_{x\ge U/2-1}x^le^{-x}.
\]
The last term is $O(e^{-U/3})$, since $N = (U/\alpha)^{1/\alpha}$ is a power
of $U$.
\end{lemma}

\begin{proof}
For numbers $g_0,\dots,g_N$ with $\Delta_j = g_j - g_{j+1}$, telescoping
gives $2\sum_{j=0}^N(-1)^jg_j = g_0 + (-1)^Ng_N + \sum_{j<N}(-1)^j\Delta_j$.
Applying it twice,
\begin{align*}
4T_l &= 2g_0 + 2(-1)^Ng_N + \Delta_0 + (-1)^{N-1}\Delta_{N-1} \\
&\quad + \sum_{j=0}^{N-2}(-1)^j(g_j - 2g_{j+1} + g_{j+2})
\end{align*}
with $g_j = b_jx_j^l$, so $g_0 = \delta_{l0}$ (with $0^0 = 1$). First,
$|\Delta_0| \le 2/L$: for $l = 0$, $1 - b_1 \le \psi(1) \le
\alpha(N-1)^{\alpha-1} \le 2/L$, and for $l \ge 1$, $g_1 \le L^{-l} \le
1/L$. Second, $g_N$, $\Delta_{N-1}$ and the second differences with
$j > J = \lfloor N/2\rfloor$ involve only indices with $x_j > U/2$; by
Lemma~\ref{lem:top}(1) their total is at most
$4(N+2)\max_{x\ge U/2-1}x^le^{-x}$. Third, for $j \le J$ write
$g_j = G(j)$ with $G(t) = (t/L)^le^{-\psi(t)}$, $\psi(t) = N^\alpha -
(N-t)^\alpha$, on $[0, J+2] \subseteq [0, 0.6N]$. Each second difference is
at most $\int_j^{j+2}|G''|$, so these terms total at most $2\int_0^{J+2}|G''|$.
In the variable $u = t/L$ let $\Psi(u) = \psi(Lu)$ and $h(u) =
u^le^{-\Psi(u)}$. Then $\Psi'(u) = (1 - u/U)^{\alpha-1} \in [1, 2.5]$ and
$0 \le \Psi''(u) = (\beta/U)(1-u/U)^{\alpha-2} \le 6.25/U$ for $u \le 0.6U$,
and $e^{-\Psi(u)} \le e^{-u}$. From
$h'' = (l(l-1)u^{l-2} - 2lu^{l-1}\Psi' + u^l(\Psi'^2 - \Psi''))e^{-\Psi}$,
\begin{align*}
&\int_0^{J+2}|G''(t)|\,dt = \frac1L\int|h''(u)|\,du \\
&\quad\le \frac1L\int_0^\infty\bigl(l(l-1)u^{l-2} + 5lu^{l-1} + 12.5u^l\bigr)
e^{-u}du \\
&\quad\le \frac{18.5\,l!}{L}.
\end{align*}
Collecting the three parts gives $4|T_l - \delta_{l0}/2| \le 2/L +
37\,l!/L + 4(N+2)\max_{x\ge U/2-1}x^le^{-x}$.
\end{proof}

\begin{lemma}[Laguerre entries]\label{lem:laguerre}
Let $G = ((i+l)!)_{i,l=0}^s$ and $G^+ = ((i+l+2)!)_{i,l=0}^s$, the moment
matrices of $e^{-x}dx$ and $x^2e^{-x}dx$ on $[0,\infty)$. Then
\begin{gather*}
(G^{-1})_{0s} = \frac{(-1)^s}{s!},\\
(G^{-1})_{0,s-1} = \frac{(-1)^{s-1}(s+1)}{(s-1)!}\ (s\ge1),\\
(G^{-1}G^+G^{-1})_{0s} = \frac{(-1)^s(s+1)(3s+2)}{s!}.
\end{gather*}
For $s = 2$, $G^{-1} = \bigl(\begin{smallmatrix}3&-3&1/2\\-3&5&-1\\
1/2&-1&1/4\end{smallmatrix}\bigr)$ and $(G^{-1}G^+G^{-1})_{02} = 12$.
\end{lemma}

\begin{proof}
The polynomial $P_0(x) = \sum_i(G^{-1})_{i0}x^i$ satisfies
$\int_0^\infty x^kP_0e^{-x}dx = \delta_{k0}$ for $k \le s$, so it is the
reproducing kernel at $0$ for polynomials of degree at most $s$ in
$L^2(e^{-x}dx)$. With the Laguerre polynomials $L_k$, which are orthonormal
there and satisfy $L_k(0) = 1$, this kernel is
$\sum_{k\le s}L_k(x) = L_s^{(1)}(x) = \sum_{i\le s}\binom{s+1}{s-i}
(-x)^i/i!$. Its coefficients of $x^s$ and $x^{s-1}$ give the first two
entries, since $G$ is symmetric. Next, $p(x) = \sum_i(G^{-1})_{is}x^i$
satisfies $\int x^kpe^{-x} = \delta_{ks}$ for $k \le s$, so
$p = (-1)^sL_s/s!$. Rodrigues' formula and $s$ integrations by parts give
$\mu_i = \int x^ipe^{-x} = (i!)^2/((s!)^2(i-s)!)$ for $i \ge s$, so
$\mu_s = 1$, $\mu_{s+1} = (s+1)^2$ and $\mu_{s+2} = (s+1)^2(s+2)^2/2$. The
sandwich entry is $\int x^2P_0\,p\,e^{-x}$; writing $x^2P_0 = \sum_i a_ix^i$,
only $i \ge s$ contributes, and $(-1)^s s!\,(a_s\mu_s + a_{s+1}\mu_{s+1} +
a_{s+2}\mu_{s+2}) = (s+1)s^2(s-1)/2 - s(s+1)^3 + (s+1)^2(s+2)^2/2 =
(s+1)(3s+2)$. The case $s = 2$ is direct rational arithmetic
(Section~\ref{sec:computation} checks all $s \le \val{laguerreMax}$).
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:general}]
Let $\epsilon_N = U^{-2} + L^{-1}$. By Lemma~\ref{lem:moments},
$A = G - (\beta/(2U))G^+ + E'$ with entries of $E'$ of size $O(\epsilon_N)$.
Write $A = G(I - Y)$ with $Y = G^{-1}((\beta/(2U))G^+ - E')$, so
$\nrm{Y} = O(U^{-1} + L^{-1}) \to 0$; the Neumann series gives
$A^{-1} = G^{-1} + (\beta/(2U))G^{-1}G^+G^{-1} + O(\epsilon_N)$. Since
$\kappa_l = \sum_i(A^{-1})_{li}U^i$, every $\kappa_l$ is $O(U^s)$, and
\begin{align*}
\kappa_0 = U^s\Bigl[&(G^{-1})_{0s} + U^{-1}\bigl((G^{-1})_{0,s-1} \\
&+ \tfrac{\beta}{2}(G^{-1}G^+G^{-1})_{0s}\bigr) + O(\epsilon_N)\Bigr],
\end{align*}
with $(G^{-1})_{0,-1} = 0$. By Lemma~\ref{lem:alt}, $T_0 = 1/2 + O(L^{-1})$
and $T_l = O(L^{-1})$ for $l \ge 1$. By \eqref{eq:endpoint},
$L(-1)^Nr_n(-1) = \kappa_0T_0 + \sum_{l\ge1}\kappa_lT_l =
(\kappa_0/2)(1 + O(L^{-1})) + O(U^s/L)$. Lemma~\ref{lem:laguerre} turns the
bracket into $((-1)^s/s!)(1 + c_1/U + O(\epsilon_N))$ with
$c_1 = -s(s+1) + (\beta/2)(s+1)(3s+2)$, which is the stated $c_1$. Finally
$U^s/L = \alpha^mN^{m\alpha-1}$.
\end{proof}

\begin{proof}[Proof of Corollary~\ref{cor:threshold}]
If $m\alpha \ge 1$, take $K = \{-1\}$ and apply Theorem~\ref{thm:general}.
If $m\alpha < 1$, let $c_k = [z^k]r_n$, extended by $c_{-1} = c_{N+1} = 0$.
By \eqref{eq:abel} with $w = z$, $|1 - z|\,|r_n(z)|$ is at most the total
variation of $(c_k)$ for $|z| \le 1$. By Section~\ref{sec:setup},
$c_{N-j} = \sum_l(\kappa_l/L)\,b_jx_j^l$. Each sequence $j \mapsto b_jx_j^l$
is log-concave, since $\psi$ is convex and $j^l$ is log-concave, hence
unimodal; extended by zeros its variation is twice its maximum, at most
$2l^le^{-l}$ by Lemma~\ref{lem:top}(1). So the variation of $(c_k)$ is
$O(U^s/L) = O(N^{m\alpha-1}) \to 0$, and $\sup_K|r_n| \le
O(N^{m\alpha-1})/\operatorname{dist}(K, 1)$.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:cubic} and Corollaries~\ref{cor:cubic-second}--\ref{cor:cubic-nodoubling}]
Specializing Theorem~\ref{thm:general} to $m = 3$, $\alpha = 2/5$ gives
Corollary~\ref{cor:cubic-second} and in particular
$(-1)^N r_n(-1)/N^{1/5} \to \val{leadConst} > 0$, hence $|r_n(-1)| \to \infty$.
The weight $\omega_k = \exp(-k^{2/5})$ is positive and decreasing with
$\omega_0 = 1$, and $\sum e^{k^{2/5}} = \infty$. For $n \ge 8$ and real
$t \in [n - \sqrt n - 1, n]$, which covers every rounding of $n - \sqrt n$,
the mean value theorem gives
$|n^{2/5} - t^{2/5}| \le \tfrac25(n/2)^{-3/5}(\sqrt n + 1) \to 0$, so
$\omega_n/\omega_t \to 1$; the same bound with $\sqrt n + 1$ replaced by $1$
gives \eqref{eq:ar}. For every $j \ge 0$,
$\omega_j/\omega_{2j} = \exp((2^{2/5}-1)j^{2/5})$, which is unbounded above
while $2j \in [j, 2j+1]$, proving Corollary~\ref{cor:cubic-nodoubling}. By
Lemma~\ref{lem:kernel} and Section~\ref{sec:setup},
$\nrm{r_n}_\omega^2 = r_n(0) = L^{-1}b_N\,v(U)^{\mathsf T}A^{-1}v(U)$ with
$b_N = e^{-N^{2/5}}$, and $v(U)^{\mathsf T}A^{-1}v(U) = O(U^4)$ because
$A^{-1} \to G^{-1}$; so $\nrm{r_n}_\omega \to 0$. Thus $1$ lies in the
closure of $fP$, where $P$ is the set of polynomials; this closure is
invariant under multiplication by $z$, which has norm at most $1$ because
$\omega$ decreases, so it contains all polynomials and $f$ is cyclic.
(Also, $f$ is outer, hence cyclic in $H^2$, and
$\nrm{\cdot}_\omega \le \nrm{\cdot}_{H^2}$.) The coefficients of $r_n$ are
real by \eqref{eq:endpoint}, giving Corollary~\ref{cor:cubic-conseq}, and
$\sum_k|[z^k]r_n| \ge |\sum_k(-1)^k[z^k]r_n| = |r_n(-1)| \to \infty$,
completing Theorem~\ref{thm:cubic}.
\end{proof}

% =============================================================================
\section{Computational Verification}\label{sec:computation}
% =============================================================================

\emph{Exact checks in \texttt{compute.py}.} Every computed number printed in
this paper comes from the script \texttt{compute.py}, which decides each of
its $\val{checkCount}$ checks in exact rational arithmetic and reads only one
receipt file stored beside it. First, it solves the minimization in
Lemma~\ref{lem:kernel} in two ways, by the normal equations in the
coefficients of $q$ and by the Gram system on $E$, for $\val{kernelCases}$
pairs of a polynomial and a rational weight: zeros at $1$, $-1$ and outside
$\cD$ with multiplicities up to three, weights that are increasing,
decreasing, oscillating, or have $\sum 1/\omega_k < \infty$. In every case
the two residuals agree exactly, $f$ divides $1 - r_n$, $\nrm{r_n}_\omega^2
= r_n(0)$, and $S_N\nrm{r_n}_\omega^2 \ge 1$ when $f$ has a zero on $\T$
(Lemma~\ref{lem:nec}). Second, it inverts $G$ and computes
$G^{-1}G^+G^{-1}$ for $s \le \val{laguerreMax}$ and checks the three
entries of Lemma~\ref{lem:laguerre} and the $s = 2$ matrix. Third, it checks
the constants of Theorems~\ref{thm:cubic} and~\ref{thm:general} ($c_1$ from
the formula against $c_1$ from the Laguerre entries for $m \le 8$ and six
values of $\alpha$), the bounds in the proofs of Lemmas~\ref{lem:top}
and~\ref{lem:alt}, and runs the box of Section~\ref{sec:intro} verbatim,
recomputing its output with the general solver. These checks cover the
algebra of Lemmas~\ref{lem:kernel} and~\ref{lem:laguerre} and the constants;
they do not replace the analytic estimates, which rest on the written proofs
in Section~\ref{sec:proofs}.

\emph{Certified numerics for Theorem~\ref{thm:cubic} (certificate, not
proof).} An adversarial falsification run, by an AI system of a model family
other than the authors', computed $r_n$ for the weight of
Theorem~\ref{thm:cubic} in pure-standard-library interval arithmetic with
outward rounding, at $\val{caPoints}$ sizes from $N = \val{caFirstN}$ to
$N = \val{caLastN}$, and cross-checked the two smallest sizes against a direct
solve of the Gram system. The enclosures are pinned in
\texttt{data/ca02-record-fixture.json}, which the verifier recomputes and
which \texttt{compute.py} reads: the signed value $(-1)^Nr_n(-1)$ is positive at every size, and the Wiener norm
increases from $\val{caWienerFirst}$ to $\val{caWienerLast}$ (both rounded
down). At $N = \val{caLastN}$ the certified enclosure of
$(-1)^Nr_n(-1)/N^{1/5}$ has lower end $\val{caScaledLo}$ (rounded down),
above $\val{leadConst}$. At this size $U = (2/5)N^{2/5}$ is about six, so
these values are pre-asymptotic, and they are not used in any proof.

\emph{Checks of the proofs.} Before this manuscript was written, the
statements and proofs of Theorems~\ref{thm:doubling}, \ref{thm:cubic}
and~\ref{thm:general} were audited line by line by an AI system of another
family with its own checker and planted errors; a second AI system of the
authors' family checked them against the sources. Those checks read the
proof files, not this manuscript. Lean~4~\cite{demoura2021} formalization
with Mathlib~\cite{mathlib2020} is in Section~\ref{sec:trust-boundary};
none replaces a human referee.

% =============================================================================
% Trust section (machine-generated by ouropen trust -g)
% =============================================================================
\tbFullTrustBoundarySection

% =============================================================================
\section{Prior Work and Scope}\label{sec:prior}
% =============================================================================

\subsection{The question and the simple-zero results}

Open Question~6 is in the survey of Bénéteau and Centner; we read the arXiv
version~\cite{bc2021}, and its standing weights are those of \eqref{eq:ar}. It follows their account of \cite[Theorem~5.5]{bc2021}
(simple zeros, Hardy and Bergman spaces) and the remark that the result
likely holds for every polynomial without zeros in $\D$. For general weights
with simple zeros, \cite[Theorem~6.1]{bms2021} assumes monotonicity, (27),
\BMS{} and zeros on $\T$ only, and \cite[Theorems~1.4 and~1.5]{as2022}
assume Definition~1.2. Theorem~\ref{thm:doubling} drops monotonicity and
simplicity and allows exterior zeros, but keeps \BMS; the weights $(k+1)^a$ satisfy \BMS{} for every real $a$, and Definition~1.2
exactly when $a \le 1$.
For a single zero of multiplicity $d$ at $1$, \cite[Theorem~7.1]{bms2021}
gives the Gram system of Lemma~\ref{lem:kernel}, and
\cite[\S8(G)]{bms2021} outlines the several-zero conditions; the estimates
of Section~\ref{sec:proof-doubling} are ours. We read the arXiv versions
of~\cite{bms2021} and~\cite{as2022}; the published versions were not read
by us [to check], and the wording of \S5 of the published~\cite{as2022}
was not compared [to check]. Acuaviva and Seco point to work of Felder and
Le on multiple zeros ``in a very similar context''~\cite[\S5]{as2022}; we have not
compared it [to check].

\subsection{Søvik's note}

Søvik~\cite{sovik2026}, dated 13 October 2026 and posted in a public GitHub
repository, studies the zeros of $q_n$. For the block weight
\cite[(2)]{sovik2026}, which satisfies \eqref{eq:ar}, and $f = (1-z)^2$, he
writes the residual of degree $M = M_m = 4^m$ ($n = M-2$) as $R(z) =
z^MP(1/z)$ and proves, for each fixed $\zeta \in \T\smallsetminus\{1\}$, that
$P(x)/P_0 \to 1$ with $P_0 = -M\varepsilon^2/(1-\zeta)$, uniformly for
$x = \zeta e^{-s/M}$, $|s| < (\log M)^2$ \cite[Lemma~3]{sovik2026}. Here $\varepsilon = \varepsilon_m$, which is $M^{-1/4}$ for even $m$. The
lemma at $s = 0$, where $x = \zeta$ and $|R(\cj\zeta)| = |P(\zeta)|$, gives, by our
computation, $|R(\cj\zeta)| \sim M\varepsilon^2/|1-\zeta| =
M^{1/2}/|1-\zeta|$ along even $m$. As $\zeta$ is an arbitrary fixed point, so is
$\cj\zeta$, and $|r_n| \to \infty$ at every point of $\T\smallsetminus\{1\}$ along
the one sequence $n = M_m - 2$, $m$ even. This is our reading of his lemma:
he does not state it, his constants depend on $\zeta$, and nothing uniform in $\zeta$ is claimed. His
Theorem~2~\cite{sovik2026} uses the lemma to place zeros of $q_{M_m-2}$ in
every sector $S(\zeta;\theta_0,\delta,\rho)$ with $\cos\theta_0 \ne 0$, for
odd $m$ if $\cos\theta_0 > 0$ and even $m$ if $\cos\theta_0 < 0$. We credit the unboundedness of $1 - q_nf$ on $\T$ in the class
\eqref{eq:ar} to his Lemma~3. Theorem~\ref{thm:cubic} differs in
the weight, which satisfies Definition~1.2 of~\cite{as2022} while his fails
it ($\omega_{k-\sqrt k}/\omega_k = e^{k^{1/4}}$ at $k = M_m$ with $m$ even),
in holding along the full sequence, and in the explicit
asymptotic and its general form, Theorem~\ref{thm:general}. His weight fails
\BMS{} and is not of the form $\exp(-k^\alpha)$, so
Theorems~\ref{thm:doubling} and~\ref{thm:general} do not apply to it. The
comparison with his note rests on our reading of his weight~(2), Lemma~3 and
the proof of Theorem~2.

\subsection{Searches and scope}

Logged searches for these results ran on 30 November and 1 December 2026
(arXiv, OEIS, zbMATH, CORE, Google Scholar, Semantic Scholar forward
citations of \cite{bc2021}, \cite{bms2021} and \cite{as2022}, Stack
Exchange, alphaXiv, Zenodo, and GitHub repositories, code, pull requests and
issues). A statement of Theorem~\ref{thm:doubling}, \ref{thm:cubic}
or~\ref{thm:general} was not found in the searches logged. The first GitHub
sweep, which searched quoted arXiv identifiers, missed Søvik's
note~\cite{sovik2026}; a screen by plain identifiers and the phrase
``optimal polynomial approximants'' on 1 December 2026 found it. Not
searched: MathSciNet and zbMATH full text; the published versions of
\cite{bc2021}, \cite{bms2021} and~\cite{as2022}; the 2022 doctoral theses of
R.~Centner and C.~Felder, whose repositories refused automated access
[to check]; OpenAlex, which was rate-limited on 30 November; HAL, DataCite
and OSF; Stack Exchange comment text; and books in print. Fragments of other repositories found by
the phrase screen were not opened [to check]. The absence of a hit is not
evidence that none exists.

This paper does not treat weights outside \BMS{} other than the stretched
exponential weights $\exp(-k^\alpha)$ of Theorem~\ref{thm:general}. Søvik's
block weight~\cite[(2)]{sovik2026} is an example outside both; by our computation from \cite[Lemma~3]{sovik2026}, for $f = (1-z)^2$ its residuals tend to infinity in modulus at each point of
$\T\smallsetminus\{1\}$ along one subsequence of $n$. The paper also does not treat
the Wiener norms in Theorem~\ref{thm:doubling}, or $r_n$ at the zeros of $f$
beyond Lemma~\ref{lem:nec}.

This study has several limitations. The estimates for
Theorem~\ref{thm:general}, Corollary~\ref{cor:threshold} and
Corollary~\ref{cor:cubic-second} rest on written proofs only (not in Lean;
uncovered M1 in the deposit), checked by AI systems, not a human
mathematician. The certificate of Section~\ref{sec:computation} covers
finitely many sizes and is unused in the proofs; exact arithmetic checks
the constants of Theorems~\ref{thm:cubic} and~\ref{thm:general} ($m \le 8$),
and Section~\ref{sec:trust-boundary} gives the Lean~4 share.

% =============================================================================
\section{Data Availability, Reproducibility, and Use of AI}\label{sec:data}
% =============================================================================

\subsubsection*{Data and code} Source, \texttt{compute.py},
\texttt{numbers.json}, \texttt{data/}, figure scripts,
\texttt{references-checked.md}, \texttt{trust-boundary.json} and
\texttt{fidelity-audit.json} accompany this draft; companion page:
\url{https://mathdiscoveries.org/results/optimal-approximants-oq6-multiple-zeros}.
Run \texttt{ouropen check -p . -s -o receipt.json} to rebuild and verify.

\subsubsection*{Use of AI} Generated and checked by AI systems. No human
mathematician has yet refereed the proof. AI systems found the results,
wrote the proofs, code and text, and ran the Section~\ref{sec:computation}
checks.

\begin{thebibliography}{9}
\interlinepenalty=10000
\bibitem{as2022} A.~Acuaviva and D.~Seco, Equidistribution of zeros of some
polynomials related to cyclic functions, \emph{Anal. Math. Phys.}
\textbf{12} (2022), no.~2, Paper No.~53. doi:10.1007/s13324-022-00655-z, arXiv:2110.06788. Read in part in arXiv v1; published version not read by us [to check].
\bibitem{bc2021} C.~Bénéteau and R.~Centner, A survey of optimal polynomial
approximants, applications to digital filter design, and related open
problems, \emph{Complex Anal. Synerg.} \textbf{7} (2021), no.~2, Paper
No.~16. doi:10.1007/s40627-021-00068-x, arXiv:2102.01725. Read in part in arXiv v1; published version not read by us [to check].
\bibitem{bms2021} C.~Bénéteau, M.~Manolaki and D.~Seco, Boundary behavior of
optimal polynomial approximants, \emph{Constr. Approx.} \textbf{54} (2021),
157--183. doi:10.1007/s00365-020-09508-z, arXiv:1901.00694. Read in part in arXiv v2; published version not read by us [to check].
\bibitem{demoura2021} L.~de~Moura and S.~Ullrich, The Lean~4 theorem prover
and programming language, in \emph{Automated Deduction -- CADE 28}, LNCS
\textbf{12699}, Springer (2021), 625--635.
doi:10.1007/978-3-030-79876-5\_37. Software citation; not read by us [to check].
\bibitem{mathlib2020} The mathlib Community, The Lean mathematical library,
in \emph{Proc. 9th ACM SIGPLAN Int. Conf. Certified Programs and Proofs
(CPP '20)}, ACM (2020), 367--381. doi:10.1145/3372885.3373824, arXiv:1910.09336. Software citation; not read by us [to check].
\bibitem{sovik2026} Ø.~Søvik, Remarks on the zeros of optimal polynomial
approximants, preprint dated 13 October 2026,
\url{https://github.com/Oisov/math-preprints}, file
\texttt{papers/opa-zeros-remarks.pdf}.
\end{thebibliography}

\end{document}
<!-- END PART 2 -->

<!-- BEGIN PART 3: hughes-optimal-approximants-oq6-multiple-zeros-draft3.tex -->
% BEGIN OUROPEN GENERATED FRONTMATTER (managed from paper.toml — do not hand-edit)
\documentclass{hughes-article}

\seriesaccent{MATHDISCOVERIES}
\seriesmain{Complex Analysis Preprint}
\articletype{Research Preprint}
\draftnotice{AI-assisted preprint. No human mathematician has yet refereed the proof.}

\title{Optimal polynomial approximants with repeated boundary zeros: a criterion under the doubling condition and a cubic counterexample}
\pdftitletext{Optimal polynomial approximants with repeated boundary zeros: a criterion under the doubling condition and a cubic counterexample}

\author{Tyler B.\ Hughes}
\affiliations{Independent Researcher, United States}
\suppinfo{}

\graphicalabstract{%
  \includegraphics[width=0.8\linewidth]{figures/hero.png}%
}

\abstracttext{%
  For a polynomial $f$ zero-free in $\mathbb{D}$, let $q_n$ be the optimal polynomial approximant of $1/f$ in $H^2_\omega$, $\omega_k/\omega_{k+1}\to 1$. Bénéteau and Centner's Open Question 6 (OQ6) asks for which weights $1 - q_n f\to 0$ uniformly on compact subsets of $\overline{\mathbb{D}}\smallsetminus Z(f)$. For arbitrary zero multiplicities, we answer OQ6 under the doubling condition (BMS (28)): convergence holds exactly when $f$ has no zero on $\mathbb{T}$ or $\sum 1/\omega_k = \infty$. For $f = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$, $(-1)^N(1-q_nf)(-1) = \tfrac{2}{125}N^{1/5} + \tfrac{6}{125}N^{-1/5} + O(N^{-2/5})$ and Wiener norms diverge while $\|1-q_nf\|_\omega\to 0$, refuting Acuaviva--Seco's stated expectation (arXiv v1, p.~23). We prove the endpoint law for $(1-z)^m$ ($m \ge 1$) and $\exp(-k^\alpha)$ ($0<\alpha<1$), two-term for $\alpha<1/2$, with threshold $m\alpha = 1$. By our computation, Søvik's lemma implies unbounded $1-q_nf$ on $\mathbb{T}$ for $(1-z)^2$ and his block weight, along a subsequence. AI systems generated and checked the work. No human mathematician has yet refereed the proof. Companion page and archive: \url{https://mathdiscoveries.org/results/optimal-approximants-oq6-multiple-zeros}.%
}

\input{numbers.gen.tex}
\input{trust-boundary.gen.tex}
\verificationscope{\tbVerificationScope}

\msccodes{30H10, 41A10, 47A16}
\keywords{optimal polynomial approximant, weighted Hardy space, cyclic function, doubling condition, boundary zero, Laguerre polynomial}
\footerleft{AI-assisted preprint $\cdot$ Not yet journal-refereed}
\footerright{mathdiscoveries.org (2026)}
\titleformat{\section}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}\thesection.\hspace{4pt}}{0pt}{}
\titleformat{name=\section,numberless}[block]{\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}{{\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}}{0pt}{}
% END OUROPEN GENERATED FRONTMATTER

\newcommand{\C}{\mathbb{C}}
\newcommand{\N}{\mathbb{N}}
\newcommand{\D}{\mathbb{D}}
\newcommand{\cD}{\overline{\mathbb{D}}}
\newcommand{\T}{\mathbb{T}}
\newcommand{\nrm}[1]{\lVert #1\rVert}
\newcommand{\ip}[2]{\langle #1, #2\rangle}
\newcommand{\cj}[1]{\overline{#1}}
\newcommand{\BMS}{\textup{(28)}}
\begin{document}
\maketitle

% =============================================================================
\section{Introduction and Main Results}\label{sec:intro}
% =============================================================================

Let $\omega = (\omega_k)_{k\ge 0}$ be positive weights with $\omega_0 = 1$,
and let $H^2_\omega$ be the space of power series $g = \sum g_k z^k$ with
$\nrm{g}_\omega^2 = \sum_k \omega_k |g_k|^2 < \infty$. For a polynomial $f$
and $n \ge 0$, the optimal polynomial approximant $q_n$ of $1/f$ minimizes
$\nrm{1 - qf}_\omega$ over polynomials $q$ of degree at most $n$, and
$r_n = 1 - q_n f$ is the residual. Under the standing hypothesis
\begin{equation}\label{eq:ar}
\omega_k > 0,\qquad \omega_0 = 1,\qquad \omega_k/\omega_{k+1} \to 1,
\end{equation}
Bénéteau and Centner asked~\cite[Open Question~6, p.~24]{bc2021}:

\begin{quote}
\emph{Suppose $f$ is a polynomial with zeros $Z(f)$ in the complement of
$\D$ and let $q_n$ be the $n$-th opa of $1/f$ in $H^2_\omega$. For which
weights $\{\omega_k\}_{k\in\N}$ is it true that $1 - q_n f$ converges to
$0$ uniformly on compact subsets of $\cD \smallsetminus Z(f)$?}
\end{quote}

For simple zeros on $\T$, Bénéteau, Manolaki and Seco proved convergence
when $\omega$ is monotone, $\sum 1/\omega_k = \infty$, and
\begin{equation}
C^{-1}\omega_j \le \omega_k \le C\omega_j \qquad (0 \le j \le k \le 2j+1)
\tag{28}
\end{equation}
\cite[Theorem~6.1]{bms2021}. Acuaviva and Seco proved it for simple zeros
on or outside $\T$ under their Definition~1.2 ($\omega$ monotone,
$\omega_0 = 1$, $\omega_n/\omega_{n-\sqrt{n}} \to 1$,
$\sum 1/\omega_k = \infty$)~\cite[Theorem~1.5]{as2022}, with bounded Wiener
norms $\sum_k |[z^k] r_n|$~\cite[Theorem~1.4]{as2022}; of removing the
requirement that the zeros be simple they wrote ``we believe this to be
possible''~\cite[\S5, p.~23]{as2022}.

Throughout, $f$ is a nonzero complex polynomial with no zero in $\D$,
of any zero multiplicities. We write
$d = \deg f$, $N = n + d$, $W_k = 1/\omega_k$ and
$S_N = \sum_{k=0}^N W_k$. ``Compact convergence for $f$'' means that
$\sup_K |r_n| \to 0$ for every nonempty compact set
$K \subseteq \{z : |z| \le 1,\ f(z) \ne 0\}$.

\begin{highlightbox}
\begin{theorem}[Criterion under the doubling condition]\label{thm:doubling}
Let $\omega$ satisfy \eqref{eq:ar} and \BMS. Then compact convergence for
$f$ holds if and only if $f$ has no zero on $\T$ or
$\sum_{k\ge 0} 1/\omega_k = \infty$.
\end{theorem}
\begin{theorem}[A cyclic cubic]\label{thm:cubic}
Let $f(z) = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$. Then
$\omega$ is positive and nonincreasing with $\omega_0 = 1$,
$\omega_n/\omega_{n-\sqrt{n}} \to 1$ and $\sum_{k\ge 0} 1/\omega_k = \infty$;
$f$ is cyclic in $H^2_\omega$; and
\[
\lim_{n\to\infty}\frac{(-1)^N r_n(-1)}{N^{1/5}} = \val{leadConst},
\qquad
\sum_{k=0}^N |[z^k] r_n| \to \infty.
\]
\end{theorem}
\end{highlightbox}

Theorem~\ref{thm:doubling} answers OQ6 under \BMS{} for zeros of every
multiplicity, without monotonicity. The weight properties in
Theorem~\ref{thm:cubic} are the clauses of Definition~1.2
of~\cite{as2022}, so for a cyclic $f$ with a triple zero both conclusions
of their Theorems~1.4 and~1.5 fail, refuting their stated expectation
(arXiv v1); their theorems assume simple zeros and stand. This
identification is outside the Lean~4 count.

By our computation, Søvik's earlier Lemma~3~\cite{sovik2026} gives
residuals unbounded on $\T \smallsetminus Z(f)$ under \eqref{eq:ar} for
$(1-z)^2$, a block weight outside Definition~1.2, and a subsequence
(Section~\ref{sec:prior}). Theorem~\ref{thm:general} and
Corollary~\ref{cor:threshold}, the other main results, give the law for
every $(1-z)^m$ and $\exp(-k^\alpha)$, threshold $m\alpha = 1$.

\begin{corollary}[All polynomials at once]\label{cor:all}
Let $\omega$ satisfy \eqref{eq:ar} and \BMS. Compact convergence holds for
every nonzero polynomial $f$ without zeros in $\D$ if and only if
$\sum_k 1/\omega_k = \infty$; for the converse it suffices to test
$f(z) = 1 - z$.
\end{corollary}

\begin{corollary}[Power weights]\label{cor:power}
Let $\omega_k = (k+1)^a$ with $a \in \mathbb{R}$. If $f$ has a zero on $\T$,
compact convergence for $f$ holds if and only if $a \le 1$. If $f$ has no
zero on $\T$, it holds for every $a$.
\end{corollary}

\begin{table}[!htbp]
\centering
\caption{Compact convergence of $r_n$ on $\cD \smallsetminus Z(f)$.}
\label{tab:compare}
\footnotesize
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.17\linewidth}>{\raggedright\arraybackslash}p{0.28\linewidth}>{\raggedright\arraybackslash}p{0.45\linewidth}@{}}
\toprule
Source & Weights & Zeros; conclusion \\
\midrule
\cite[Thm~6.1]{bms2021} & monotone, $\sum 1/\omega_k = \infty$, \BMS & simple, on $\T$; convergence \\
\cite[Thm~1.5]{as2022} & Definition~1.2 & simple; convergence \\
Theorem~\ref{thm:doubling} & \eqref{eq:ar}, \BMS & any; convergence $\Leftrightarrow$ no zero on $\T$ or $\sum 1/\omega_k = \infty$ \\
Theorem~\ref{thm:cubic} & $\exp(-k^{2/5})$, Definition~1.2 & $(1-z)^3$; $|r_n(-1)| \to \infty$ \\
Thm~\ref{thm:general}, Cor.~\ref{cor:threshold} & $\exp(-k^\alpha)$, $0<\alpha<1$ & $(1-z)^m$; convergence $\Leftrightarrow$ $m\alpha < 1$ \\
\cite[Lem~3]{sovik2026} & block weight~(2) & $(1-z)^2$; $|r_n| \to \infty$ on $\T\smallsetminus\{1\}$, subsequence (our computation) \\
\bottomrule
\end{tabular}
\end{table}

\begin{figure*}[!tp]
\centering
\includegraphics[width=0.6\textwidth]{figures/discovery_architecture.png}
\caption{Discovery and proof architecture: what was found, how AI systems
found it (the criterion under \BMS{} first, then the cubic as a test
of~\cite[p.~23]{as2022}, then Theorem~\ref{thm:general}), and how each part
is proved (Sections~\ref{sec:proofs} and~\ref{sec:trust-boundary}). Script:
\texttt{figures/make\_discovery\_architecture.py}.}
\label{fig:arch}
\end{figure*}

Table~\ref{tab:compare} and Figure~\ref{fig:arch} place the results; the
box solves the Gram system of Lemma~\ref{lem:kernel} for $(1-z)^3$ and
$\omega_k = 1/(k+1)$.

\begin{pythonbox}{Concept in Action (run verbatim by \texttt{compute.py})}
\begin{Verbatim}
from fractions import Fraction as F
for N in (10, 20, 40):  # f = (1 - z)^3, W_k = k + 1
    m = [sum(k**i * (k + 1) for k in range(N + 1))
         for i in range(5)]
    x = [m[2] * m[4] - m[3]**2, m[2] * m[3] - m[1] * m[4],
         m[1] * m[3] - m[2]**2]  # first column of adj(A)
    d = m[0] * x[0] + m[1] * x[1] + m[2] * x[2]
    c = [F((k + 1) * (x[0] + x[1] * k + x[2] * k * k), d)
         for k in range(N + 1)]
    print(N, c[0], sum((-1)**k * y for k, y in enumerate(c)))
\end{Verbatim}
\end{pythonbox}

Rounded down, $r_n(0) = \nrm{r_n}_\omega^2$ is $\val{boxRzero10}$,
$\val{boxRzero20}$, $\val{boxRzero40}$ and $r_n(-1)$ is
$\val{boxRminus10}$, $\val{boxRminus20}$, $\val{boxRminus40}$, decaying
as Theorem~\ref{thm:doubling} predicts. First, Section~\ref{sec:setup} sets
up; second, Section~\ref{sec:proofs} proves; third,
Sections~\ref{sec:trust-boundary}--\ref{sec:prior} give the rest.

% =============================================================================
\section{Definitions and Setup}\label{sec:setup}
% =============================================================================

Weights are positive with $\omega_0 = 1$; \BMS{} is the doubling
condition of~\cite[\S6]{bms2021}, with constant $C \ge 1$. We write
$[z^k]g$ for the $k$-th coefficient of $g$ and $P_n$ for the polynomials
of degree at most $n$ (with $0$); $\nrm{\cdot}_\omega$ is a Hilbert norm
on $P_N$.

\begin{proposition}[Existence, uniqueness, and injectivity]\label{prop:exists-unique}
For every nonzero complex polynomial $f$, multiplication $p \mapsto pf$ is
injective; for every positive weight $\omega$ with $\omega_0 = 1$ and every
$n \ge 0$, there is a unique polynomial $q_n \in P_n$ minimizing
$\nrm{1 - qf}_\omega$.
\end{proposition}

\begin{proof}
$\C[z]$ is an integral domain, so $p \mapsto pf$ is injective, and $q_nf$
is the orthogonal projection of $1$ onto the finite-dimensional subspace
$fP_n$ of $(P_N, \nrm{\cdot}_\omega)$.
\end{proof}

\begin{lemma}[Zero admissibility and empty compact sets]\label{lem:zero-empty}
For every $n \ge 0$, the zero polynomial has degree at most $n$ (so
$0 \in P_n$); for every polynomial $f$ and sequence $(q_n)$, the residuals
$r_n = 1 - q_n f$ converge uniformly to $0$ on the empty set $\emptyset$.
\end{lemma}

\begin{proof}
Both hold by definition of $P_n$ and vacuity over $\emptyset$.
\end{proof}

If $f$ is constant, $r_n = 0$; otherwise $f(0) \ne 0$, so $\{0\}$ is
admissible.

\begin{lemma}[Gram representation]\label{lem:kernel}
Let $f$ have distinct zeros $\lambda$ with multiplicities $m_\lambda$, and
let $E$ be the space of functions on $\{0,\dots,N\}$ spanned by
$k \mapsto \cj{\lambda}^k k^h$ with $0 \le h < m_\lambda$. Give $E$ the
inner product $\ip{a}{b}_W = \sum_{k=0}^N W_k\, a(k)\cj{b(k)}$, and let
$p \in E$ be the vector with $\ip{p}{a}_W = \cj{a(0)}$ for every $a \in E$.
Then
\begin{gather*}
[z^k] r_n = W_k\, p(k) \quad (0 \le k \le N),\\
\nrm{r_n}_\omega^2 = r_n(0) = p(0) = \sup_{a\in E,\ \nrm{a}_W \le 1}
|a(0)|^2 .
\end{gather*}
\end{lemma}

\begin{proof}
Let $r$ have degree at most $N$ and coefficients $c_k$. Then
$1 - r \in fP_n$ if and only if $f \mid 1 - r$, that is, $r(\lambda) = 1$
and $r^{(h)}(\lambda) = 0$ for $1 \le h < m_\lambda$ at every zero. Since
$\lambda^h r^{(h)}(\lambda) = \sum_k c_k\, k(k-1)\cdots(k-h+1)\,\lambda^k$,
$\lambda \ne 0$, and these falling factorials span the polynomials of
degree below $m_\lambda$, the conditions read
\begin{equation}\label{eq:moments}
\sum_{k=0}^N c_k\, \lambda^k P(k) = P(0) \qquad (\deg P < m_\lambda),
\end{equation}
that is, $\sum_k c_k \cj{a(k)} = \cj{a(0)}$ for all $a \in E$ (replace $P$
by $\cj{P}$). The choice $c_k = W_k p(k)$ satisfies this. If $c + \delta$
does too, then $\sum_k \delta_k \cj{a(k)} = 0$ on $E$, and $a = p$ gives
$\sum_k \omega_k \delta_k \cj{c_k} = 0$, so
$\nrm{c + \delta}_\omega^2 = \nrm{c}_\omega^2 + \nrm{\delta}_\omega^2$:
$c$ is the unique minimizer. Finally $\nrm{r_n}_\omega^2 = \ip{p}{p}_W =
\cj{p(0)}$, so $p(0) \ge 0$, $r_n(0) = W_0p(0) = p(0)$, and $\nrm{p}_W^2 =
p(0)$ is the squared norm of evaluation at $0$ on $E$.
\end{proof}

For $f = (z-1)^d$ this is \cite[Theorem~7.1]{bms2021};
\cite[\S8(G)]{bms2021} outlines the case of several zeros.

\emph{Reversed coordinates.} For $\omega_k = \exp(-k^\alpha)$
($0 < \alpha < 1$) and $f = (1-z)^m$ ($m \ge 1$) put $j = N - k$,
$L = N^{1-\alpha}/\alpha$, $U = \alpha N^\alpha = N/L$,
\[
b_j = \frac{W_{N-j}}{W_N} = e^{-\psi(j)},\quad
\psi(j) = N^\alpha - (N-j)^\alpha,\quad x_j = \frac{j}{L},
\]
so $k = 0$ is $j = N$, where $x_N = U$. With $\tilde p(j) = W_N\,p(N-j)$,
Lemma~\ref{lem:kernel} becomes
\begin{equation}\label{eq:reversed}
[z^{N-j}] r_n = b_j\,\tilde p(j), \qquad
\sum_{j=0}^N b_j\, \tilde p(j)\cj{a(j)} = \cj{a(N)} \text{ for all } a.
\end{equation}
Put $s = m - 1$, $M_q = L^{-1}\sum_{j=0}^N b_j x_j^q$,
$A = (M_{i+l})_{i,l=0}^{s}$, a positive definite Gram matrix, and
$v(u) = (1, u, \dots, u^s)^{\mathsf T}$. Writing
$\tilde p(j) = L^{-1}\sum_l \kappa_l x_j^l$, \eqref{eq:reversed} with
$a(j) = x_j^i$ reads $A\kappa = v(U)$, so
\begin{equation}\label{eq:endpoint}
\begin{gathered}
(-1)^N r_n(-1) = \frac{1}{L}\sum_{l=0}^{s}\kappa_l T_l,\\
T_l = \sum_{j=0}^N (-1)^j b_j x_j^l,\qquad \kappa = A^{-1}v(U),
\end{gathered}
\end{equation}
and $[z^{N-j}] r_n = L^{-1} b_j \sum_l \kappa_l x_j^l$, all real.

% =============================================================================
\section{Proof of the Main Results}\label{sec:proofs}
% =============================================================================

\subsection{Two elementary cases}

\begin{lemma}[Necessity at a circle zero]\label{lem:nec}
Let $\omega$ be any weight. If $f(\zeta) = 0$ for some $\zeta \in \T$, then
$r_n(0) \ge 1/S_N$ for every $n$. If moreover $\sum_k 1/\omega_k <
\infty$, compact convergence for $f$ fails on $K = \{0\}$.
\end{lemma}

\begin{proof}
As $r_n(\zeta) = 1$, the Cauchy--Schwarz inequality gives
$1 \le \nrm{r_n}_\omega S_N^{1/2}$; apply Lemma~\ref{lem:kernel} and
$S_N \le \sum_k W_k$.
\end{proof}

\begin{lemma}[Polynomial growth under (28)]\label{lem:growth}
Under \BMS{} with constant $C$, $C^{-1}\omega_{\lfloor k/2\rfloor} \le
\omega_k \le C\omega_{\lfloor k/2\rfloor}$ for every $k$, and both
$W_k/W_N$ and $W_N/W_k$ are at most $C^{2}(N+1)^{2\log_2 C}$ for
$0 \le k \le N$. On the terminal block $\lfloor N/2\rfloor < k \le N$,
$C^{-2} \le W_k/W_N \le C^2$.
\end{lemma}

\begin{proof}
Take $j = \lfloor k/2\rfloor$ in \BMS. Halving reaches $0$ in at most
$1 + \log_2\max(k,1)$ steps, so $W_k/W_0$ and $W_0/W_k$ are at most
$C(N+1)^{\log_2 C}$ for $k \le N$; combine $k$ and $N$. On the terminal
block, $k, N \in [j, 2j+1]$ with $j = \lfloor N/2\rfloor$.
\end{proof}

\begin{lemma}[No zero on the circle]\label{lem:exterior-only}
Let $\omega$ satisfy \BMS. If $f$ is nonconstant and has no zero on $\T$,
then $\sup_{|z|\le 1}|r_n(z)| \to 0$ exponentially fast.
\end{lemma}

\begin{proof}
Fix $1 < R < \min\{|\lambda| : f(\lambda) = 0\}$. The Taylor coefficients
of $1/f$ are $O(R^{-k})$, so for its Taylor polynomial $t_n$ of degree $n$,
$1 - t_nf = f\cdot\sum_{k>n}[z^k](1/f)\,z^k$ has degree at most $N$ and at
most $d$ nonzero coefficients, each $O(R^{-n})$. By
Lemma~\ref{lem:growth}, $\max_{k\le N}\omega_k$ and $S_N$ grow
polynomially, so $\sup_{|z|\le1}|r_n| \le S_N^{1/2}\nrm{r_n}_\omega \le
S_N^{1/2}\nrm{1 - t_nf}_\omega$ decays exponentially.
\end{proof}

\subsection{The doubling condition: proof of Theorem~\ref{thm:doubling}}
\label{sec:proof-doubling}

Here \eqref{eq:ar} and \BMS{} hold, $f$ has a zero on $\T$, $S_N \to
\infty$, and $C, c > 0$ depend only on $f$ and $\omega$. Let
$\zeta_1, \dots, \zeta_P$ be the zeros on $\T$, of multiplicities $\mu_j$,
and $B \subseteq E$ their part: $u(k) = \sum_j \cj{\zeta_j}^k p_j(k)$,
$\deg p_j < \mu_j$.

\begin{lemma}[Gram bound on a block]\label{lem:block}
For an interval $I = [a, a+L-1]$ of integers write
$p_j(a + Lx) = \sum_h \beta_{jh} x^h$. There are $L_0 \ge 2$ and $c > 0$
such that for all $L \ge L_0$, all $a \ge 0$ and all $u \in B$,
\[
\frac{1}{L}\sum_{k\in I}|u(k)|^2 \ge c\sum_{j,h}|\beta_{jh}|^2 .
\]
If moreover $a \le 2L$, then $|p_j(0)|$, $\sup_{k\in I}|p_j(k)|$, and
$L\sup_{k\in I}|p_j(k+1) - p_j(k)|$ are each bounded by $C\,\sigma(u,I)$,
where $\sigma(u,I) = \bigl(L^{-1}\sum_{k\in I}|u(k)|^2\bigr)^{1/2}$.
\end{lemma}

\begin{proof}
The left side is a Hermitian form in the $\beta_{jh}$ with entries
$L^{-1}\sum_{i<L} w^{a+i}g_i$, $g_i = (i/L)^{h+h'}$,
$w = \zeta_j\cj{\zeta_{j'}}$. For $w = 1$ this is a Riemann sum of
$\int_0^1 x^{h+h'}dx$ with monotone integrand in $[0,1]$, within $1/L$ of
it for every $a$, and the limit is a positive definite Hilbert matrix. For
$w \ne 1$ the partial sums $\sigma_i$ of $w^{a+i}$ are at most $2/|1-w|$,
and Abel summation, $\sum_i g_iw^{a+i} = g_{L-1}\sigma_{L-1} -
\sum_{i<L-1}(g_{i+1} - g_i)\sigma_i$ with $g$ nondecreasing in $[0,1]$,
bounds the entry by $4/(L|1-w|)$. Entry errors at most $\eta$ move the form
by at most $\eta D\sum|\beta_{jh}|^2$, $D = \sum_j \mu_j$; choose $L_0$ so
that this is below half the least limiting eigenvalue. For the second
claim, $p_j(0) = \sum_h \beta_{jh}(-a/L)^h$ with $|a/L| \le 2$,
$x = (k-a)/L \in [0,1)$ for $k \in I$, and $p_j(k+1) - p_j(k)$ is the change
of $\sum_h\beta_{jh}x^h$ from $x$ to $x + 1/L \le 1$ (also at the last
index of $I$), at most $L^{-1}\sum_h h|\beta_{jh}|$; apply the first claim.
\end{proof}

\begin{lemma}[Dyadic blocks]\label{lem:dyadic}
Let $N \ge L_0$. Starting from $M = N$, while $M \ge 2L_0$ remove the block
$[\lfloor M/2\rfloor + 1, M]$ and replace $M$ by $\lfloor M/2\rfloor$; keep
the rest $[0, M]$ as a last block. Put $\mu(I) = \sum_{k\in I} W_k$. Then
for every $u \in B$,
\[
S_N|u(0)|^2 \le C\nrm{u}_W^2,\qquad
\sum_I \mu(I)\, H_j(I) \le C S_N^{1/2}\nrm{u}_W ,
\]
where $H_j(I)$ is $\sup_I |p_j|$ or $L(I)\sup_I|p_j(k+1)-p_j(k)|$, $L(I)$ is
the length of $I$, and the sums run over the blocks.
\end{lemma}

\begin{proof}
A removed block has length $L = \lceil M/2\rceil \ge L_0$, starts at
$a = \lfloor M/2\rfloor + 1 \le 2L$, and lies in $[j, 2j+1]$ with
$j = \lfloor M/2\rfloor$, so its weights agree within $C^2$; the last block
lies in the fixed prefix $[0, 2L_0]$. So $\mu(I) \le CL\,W_k$ for
$k \in I$, and Lemma~\ref{lem:block} gives $\mu(I)\,Q(I)^2 \le
C\sum_{k\in I}W_k|u(k)|^2$ for its three quantities $Q(I)$. Summing with
$Q = |p_j(0)|$ gives $S_N|p_j(0)|^2 \le C\nrm{u}_W^2$, and
$u(0) = \sum_j p_j(0)$; for the others, the Cauchy--Schwarz inequality over
the blocks gives $\sum_I \mu(I)H_j(I) \le (\sum_I\mu(I))^{1/2}(\sum_I
\mu(I)H_j(I)^2)^{1/2}$.
\end{proof}

\begin{lemma}[Exterior zeros]\label{lem:exterior}
Let $e$ lie in the part of $E$ spanned by the zeros with $|\lambda| > 1$,
written as $e(N - t) = \sum_{\lambda,h} \gamma_{\lambda h} t^h
\cj{\lambda}^{-t}$ (so $e = 0$ if $f$ has no zero outside $\cD$), and when there are such zeros let $\rho = \max |\lambda|^{-1} < 1$ and $H$ the
largest multiplicity. For large $N$:
\begin{enumerate}
\item $c\,W_N^{1/2}|\gamma| \le \nrm{e}_W \le C W_N^{1/2}|\gamma|$ and
$\sum_k W_k|e(k)| \le C W_N|\gamma|$;
\item $|\ip{u}{e}_W| \le C N^{-1/2}\nrm{u}_W\nrm{e}_W$ for $u \in B$;
\item $\nrm{u}_W, \nrm{e}_W \le 2\nrm{u + e}_W$, and the norm of
evaluation at $0$ on $E$ is at most $C S_N^{-1/2}$.
\end{enumerate}
\end{lemma}

\begin{proof}
In $t = N - k$ the exterior part of $E$ is spanned by
$t^h\cj{\lambda}^{-t}$, and $|e(N-t)| \le C(1+t)^H\rho^t|\gamma|$. On the
terminal block ($t < \lceil N/2\rceil$), $W_{N-t}/W_N \in [C^{-2}, C^2]$ by
Lemma~\ref{lem:growth} and $\sum_t (1+t)^{2H}\rho^{2t} < \infty$; beyond
it $W_{N-t}/W_N$ is polynomial in $N$ and $(1+t)^H\rho^t \le
C(1+N)^H\rho^{N/2}$, so the tails are $o(W_N)$. This gives the upper
bounds in~(1). For the lower bound, with $D'$ coordinates of $\gamma$ and
$N \ge 2D'$, $\nrm{e}_W^2 \ge C^{-2} W_N \sum_{t<D'}|e(N-t)|^2$, and
$\gamma \mapsto (e(N-t))_{t<D'}$ is a fixed injective map: the sequences
$t^hv^t$ ($v = \cj{\lambda}^{-1}$) are linearly independent and
solve a recurrence of order $D'$, so a combination vanishing for $t < D'$
vanishes. For~(2), Lemma~\ref{lem:block} on the terminal block $I$, where
$\mu(I) \ge cNW_N$, gives $\sup_I |u| \le C\nrm{u}_W (NW_N)^{-1/2}$; with
(1) the part of $\ip{u}{e}_W$ over $I$ is at most
$CN^{-1/2}\nrm{u}_W\nrm{e}_W$, and the tail bound handles the rest.
For~(3), (2) gives $\nrm{u+e}_W^2 \ge (1 - CN^{-1/2})(\nrm{u}_W^2 +
\nrm{e}_W^2)$; Lemma~\ref{lem:dyadic} bounds $|u(0)|$, and
$|e(0)| \le C(1+N)^H\rho^N W_N^{-1/2}\nrm{e}_W = o(S_N^{-1/2})\nrm{e}_W$,
as $S_N/W_N$ is polynomial in $N$.
\end{proof}

\begin{lemma}[Convergence away from the circle zeros]\label{lem:conv}
Under the standing assumptions of this subsection, $\sup_K|r_n| \to 0$ for
every nonempty compact $K \subseteq \cD\smallsetminus Z(f)$.
\end{lemma}

\begin{proof}
By Lemmas~\ref{lem:kernel} and~\ref{lem:exterior},
$\nrm{u}_W, \nrm{e}_W \le CS_N^{-1/2}$, so on $\cD$ the exterior part of
$r_n$ is at most $\sum_k W_k|e(k)| \le C(W_N/S_N)^{1/2} \to 0$, as
$S_N \ge cNW_N$. Write $\Delta g(k) = g(k+1) - g(k)$.
Lemma~\ref{lem:dyadic} gives $\sum_I\mu(I)\sup_I|p_j| \le C$ and
$\sum_I\mu(I)L(I)\sup_I|\Delta p_j| \le C$, with $\Delta p_j$ bounded at
every index of $I$ by Lemma~\ref{lem:block}. On $[0, L_0-1]$ that lemma
bounds the coefficients of $p_j$ by $C(\max_{k<L_0}\omega_k)^{1/2}
\nrm{u}_W \to 0$, so $p_j, \Delta p_j \to 0$ on fixed prefixes. A block
with $L(I) \ge K'$ contributes at most
$\mu(I)L(I)\sup_I|\Delta p_j|/K'$ to $\sum_{k<N}W_k|\Delta p_j(k)|$, and
shorter blocks lie in $[0, 2K']$, so this sum tends to $0$. By
\eqref{eq:ar}, $|W_{k+1} - W_k| = \eta_kW_k$ with $\eta_k \to 0$ and
$W_{k+1} \le CW_k$; as $\sum_k W_k|p_j(k)| \le C$ and $p_j \to 0$ on fixed
prefixes, $a_k = W_kp_j(k)$ satisfies $\sum_{k<N}|\Delta a(k)| \to 0$, by
$\Delta a(k) = W_{k+1}\Delta p_j(k) + (W_{k+1} - W_k)p_j(k)$. Also
$a_0 \to 0$ and $|a_N| \le C/N$. With $a_{-1} = a_{N+1} = 0$ and
$|w| \le 1$,
\begin{equation}\label{eq:abel}
(1 - w)\sum_{k=0}^N a_k w^k = \sum_{k=0}^{N+1}(a_k - a_{k-1})w^k ,
\end{equation}
which is at most $|a_0| + \sum_{k<N}|\Delta a(k)| + |a_N| \to 0$. For
$w = \cj{\zeta_j}z$, $z \in K$, $|1 - w| \ge \operatorname{dist}(K,
\zeta_j) > 0$; sum over $j$.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:doubling} and its corollaries]
For constant $f$, $r_n = 0$; without zeros on $\T$, use
Lemma~\ref{lem:exterior-only}. With one, Lemma~\ref{lem:nec} gives failure
if $\sum_k 1/\omega_k < \infty$, and Lemma~\ref{lem:conv} convergence
otherwise; Corollary~\ref{cor:all} adds Lemma~\ref{lem:nec} for
$f = 1 - z$. For Corollary~\ref{cor:power}, $(k+1)^a$ satisfies
\eqref{eq:ar} and \BMS{} with $C = 2^{|a|}$, as $(k+1)/(j+1) \in [1, 2]$
for $j \le k \le 2j+1$, and $\sum_k (k+1)^{-a} = \infty$ exactly when
$a \le 1$. Monotonicity is never used.
\end{proof}

\subsection{Stretched exponential weights: Theorems~\ref{thm:cubic}
and~\ref{thm:general}}\label{sec:proof-cubic}

Here $f = (1-z)^m$, $m \ge 1$, $s = m - 1$, $\omega_k = \exp(-k^\alpha)$,
$0 < \alpha < 1$, $\beta = 1 - \alpha$, and $L \ge 1$ and $U$ are as in
Section~\ref{sec:setup}.

\begin{theorem}[Every multiplicity and exponent]\label{thm:general}
With $c_1 = m\bigl[\beta(3m-1)/2 - (m-1)\bigr]$,
\[
(-1)^N r_n(-1) = \frac{(-1)^{m-1}\alpha^m N^{m\alpha-1}}{2\,(m-1)!}
\Bigl(1 + \frac{c_1}{U} + O\bigl(U^{-2} + L^{-1}\bigr)\Bigr).
\]
\end{theorem}

The term $c_1/U$ is a genuine second term only when $\alpha < 1/2$, where
$U^{-2} + L^{-1} = o(U^{-1})$. For $\alpha \ge 1/2$ it lies inside
$O(L^{-1})$, and Theorem~\ref{thm:general} gives the leading term with
relative error $O(L^{-1})$.

\begin{corollary}[The threshold $m\alpha = 1$]\label{cor:threshold}
For $f = (1-z)^m$ and $\omega_k = \exp(-k^\alpha)$, compact convergence holds
if and only if $m\alpha < 1$. If $m\alpha > 1$, then $|r_n(-1)| \to \infty$
(compare~\cite[Lemma~3]{sovik2026}); if $m\alpha = 1$, then
$|r_n(-1)| \to \alpha^m/(2(m-1)!)$.
\end{corollary}

\begin{corollary}[Second term for the cubic]\label{cor:cubic-second}
For $f(z) = (1-z)^3$, $\omega_k = \exp(-k^{2/5})$ and $N = n+3$,
\begin{align*}
(-1)^N r_n(-1) &= \val{leadConst}\,N^{1/5} + \val{secondConst}\,N^{-1/5} \\
&\quad + O\bigl(N^{-2/5}\bigr) \qquad (n\to\infty).
\end{align*}
\end{corollary}

\begin{corollary}[Residual consequences for the cubic]\label{cor:cubic-conseq}
For $f(z) = (1-z)^3$ and $\omega_k = \exp(-k^{2/5})$, $r_n(-1)$ is real for
every $n$, $|r_n(-1)| \to \infty$, and $\nrm{r_n}_\omega \to 0$.
\end{corollary}

\begin{corollary}[Failure of (28) for the cubic weight]\label{cor:cubic-nodoubling}
For $\omega_k = \exp(-k^{2/5})$ and every $j \ge 0$,
$\omega_j/\omega_{2j} = \exp\bigl((2^{2/5}-1)j^{2/5}\bigr)$, which is
unbounded above; hence $\omega$ fails \BMS.
\end{corollary}

\begin{lemma}[The weight near the top]\label{lem:top}
Let $y = j/N$. Then:
\begin{enumerate}
\item $\psi(j) \ge x_j$, so $0 < b_j \le e^{-x_j}$, for $0 \le j \le N$;
\item for $0 \le j \le N/2$,
$0 \le \psi(j) - x_j - \beta x_j^2/(2U) \le \tfrac{8}{3}x_j^3/U^2$;
\item for $0 \le j \le N/2$, $|b_j - e^{-x_j}| \le 2e^{-x_j}x_j^2/U$ and
$|b_j - e^{-x_j}(1 - \beta x_j^2/(2U))| \le e^{-x_j}(\tfrac83 x_j^3 +
2x_j^4)/U^2$.
\end{enumerate}
\end{lemma}

\begin{proof}
$\psi(j) = N^\alpha\sum_{k\ge1} c_k y^k$ with
$c_k = \alpha(1-\alpha)(2-\alpha)\cdots(k-1-\alpha)/k! > 0$; the term
$k = 1$ is $x_j$, giving~(1), and $k = 2$ is $\beta x_j^2/(2U)$. For
$y \le 1/2$ the Lagrange remainder is
$N^\alpha\alpha\beta(2-\alpha)(1-\theta y)^{\alpha-3}y^3/6 \le
N^\alpha\cdot 2\alpha\cdot 8\,y^3/6 = \tfrac83 x_j^3/U^2$, giving~(2).
For~(3), $\tau = \psi(j) - x_j$ satisfies $0 \le \tau \le
(\beta/2 + 4/3)x_j^2/U \le 2x_j^2/U$ by~(2) and $x_j \le U/2$; use
$|e^{-\tau} - 1| \le \tau$ and $|e^{-\tau} - 1 + \beta x_j^2/(2U)| \le
\tau^2/2 + |\tau - \beta x_j^2/(2U)|$.
\end{proof}

\begin{lemma}[Moments]\label{lem:moments}
Let $R_q = L^{-1}\sum_{j\ge0} e^{-j/L}(j/L)^q$ and $\tau_q =
L^{-1}\sum_{x_j > U/2} e^{-x_j}x_j^q$. Then $|R_q - q!| \le 2q!/L$;
$\tau_q = O(U^qe^{-U/2})$; and
\[
M_q = q! - \frac{\beta\,(q+2)!}{2U} + O\bigl(U^{-2} + L^{-1}\bigr).
\]
\end{lemma}

\begin{proof}
$g(x) = x^qe^{-x}$ is unimodal with maximum at most $q!$, so its variation
is at most $2q!$ and a left Riemann sum with step $1/L$ is within $2q!/L$
of $\int_0^\infty g = q!$. Once $U/2 - 1 \ge q$, each term of $\tau_q$ is
at most the integral of $g$ over the preceding cell, so
$\tau_q \le \int_{U/2-1}^\infty g$. Split $M_q - R_q + \beta R_{q+2}/(2U)$
at $j = N/2$ and $j = N$: Lemma~\ref{lem:top}(3) bounds the part
$j \le N/2$ by $(\tfrac83 R_{q+3} + 2R_{q+4})/U^2$; for $j > N/2$ the term
$\beta R_{q+2}/(2U)$ contributes at most $\tau_{q+2}$ (when $U \ge 1$) and,
as $0 < b_j \le e^{-x_j}$, the rest has one sign and size at most $\tau_q$.
Finally $R_{q+2} = (q+2)! + O(1/L)$.
\end{proof}

\begin{lemma}[Alternating sums]\label{lem:alt}
For $N \ge 20$, $U \ge 1$ and every integer $l \ge 0$,
\[
\Bigl|T_l - \frac{\delta_{l0}}{2}\Bigr| \le \frac{2 + 37\, l!}{4L} +
(N+2)\max_{x\ge U/2-1}x^le^{-x}.
\]
The last term is $O(e^{-U/3})$, since $N = (U/\alpha)^{1/\alpha}$ is a power
of $U$.
\end{lemma}

\begin{proof}
Let $g_j = b_jx_j^l$ (so $g_0 = \delta_{l0}$, with $0^0 = 1$) and
$\Delta_j = g_j - g_{j+1}$. Telescoping twice,
\begin{align*}
4T_l &= 2g_0 + 2(-1)^Ng_N + \Delta_0 + (-1)^{N-1}\Delta_{N-1} \\
&\quad + \sum_{j=0}^{N-2}(-1)^j(g_j - 2g_{j+1} + g_{j+2}).
\end{align*}
First, $|\Delta_0| \le 2/L$: for $l = 0$, $1 - b_1 \le \psi(1) \le
\alpha(N-1)^{\alpha-1} \le 2/L$, and for $l \ge 1$, $g_1 \le L^{-l} \le
1/L$. Second, $g_N$, $\Delta_{N-1}$ and the second differences with
$j > J = \lfloor N/2\rfloor$ involve only $x_j > U/2$, so by
Lemma~\ref{lem:top}(1) they total at most
$4(N+2)\max_{x\ge U/2-1}x^le^{-x}$. Third, for $j \le J$, $g_j = G(j)$
with $G(t) = (t/L)^le^{-\psi(t)}$ on $[0, J+2] \subseteq [0, 0.6N]$, so
these terms total at most $2\int_0^{J+2}|G''|$. In $u = t/L$, with
$\Psi(u) = \psi(Lu)$ and $h(u) = u^le^{-\Psi(u)}$, for $u \le 0.6U$ we
have $\Psi'(u) = (1 - u/U)^{\alpha-1} \in [1, 2.5]$,
$0 \le \Psi''(u) = (\beta/U)(1-u/U)^{\alpha-2} \le 6.25/U$ and
$e^{-\Psi(u)} \le e^{-u}$. As $h'' = (l(l-1)u^{l-2} - 2lu^{l-1}\Psi' +
u^l(\Psi'^2 - \Psi''))e^{-\Psi}$,
\begin{align*}
&\int_0^{J+2}|G''(t)|\,dt = \frac1L\int|h''(u)|\,du \\
&\quad\le \frac1L\int_0^\infty\bigl(l(l-1)u^{l-2} + 5lu^{l-1} + 12.5u^l\bigr)
e^{-u}du \\
&\quad\le \frac{18.5\,l!}{L}.
\end{align*}
\end{proof}

\begin{lemma}[Laguerre entries]\label{lem:laguerre}
Let $G = ((i+l)!)_{i,l=0}^s$ and $G^+ = ((i+l+2)!)_{i,l=0}^s$, the moment
matrices of $e^{-x}dx$ and $x^2e^{-x}dx$ on $[0,\infty)$. Then
\begin{gather*}
(G^{-1})_{0s} = \frac{(-1)^s}{s!},\\
(G^{-1})_{0,s-1} = \frac{(-1)^{s-1}(s+1)}{(s-1)!}\ (s\ge1),\\
(G^{-1}G^+G^{-1})_{0s} = \frac{(-1)^s(s+1)(3s+2)}{s!}.
\end{gather*}
\end{lemma}

\begin{lemma}[The case $s = 2$]\label{lem:laguerre-two}
With $G$ and $G^+$ as in Lemma~\ref{lem:laguerre}, for $s = 2$,
$G^{-1} = \bigl(\begin{smallmatrix}3&-3&1/2\\-3&5&-1\\
1/2&-1&1/4\end{smallmatrix}\bigr)$ and $(G^{-1}G^+G^{-1})_{02} = 12$.
\end{lemma}

\begin{proof}[Proof of Lemmas~\ref{lem:laguerre} and~\ref{lem:laguerre-two}]
$P_0(x) = \sum_i(G^{-1})_{i0}x^i$ has $\int_0^\infty x^kP_0e^{-x}dx =
\delta_{k0}$ for $k \le s$, so it is the reproducing kernel at $0$ for
degree at most $s$ in $L^2(e^{-x}dx)$. The Laguerre polynomials $L_k$ are
orthonormal there with $L_k(0) = 1$, so $P_0 = \sum_{k\le s}L_k =
L_s^{(1)} = \sum_{i\le s}\binom{s+1}{s-i}(-x)^i/i!$; its coefficients of
$x^s$ and $x^{s-1}$ give the first two entries ($G$ is symmetric). Next,
$p(x) = \sum_i(G^{-1})_{is}x^i$ has $\int x^kpe^{-x} = \delta_{ks}$ for
$k \le s$, so $p = (-1)^sL_s/s!$, and by Rodrigues' formula with $s$
integrations by parts $\mu_i = \int x^ipe^{-x} = (i!)^2/((s!)^2(i-s)!)$
for $i \ge s$: $\mu_s = 1$, $\mu_{s+1} = (s+1)^2$,
$\mu_{s+2} = (s+1)^2(s+2)^2/2$. The sandwich entry is
$\int x^2P_0\,p\,e^{-x}$; with $x^2P_0 = \sum_i a_ix^i$ only $i \ge s$
contributes, and $(-1)^s s!\,(a_s\mu_s + a_{s+1}\mu_{s+1} +
a_{s+2}\mu_{s+2}) = (s+1)s^2(s-1)/2 - s(s+1)^3 + (s+1)^2(s+2)^2/2 =
(s+1)(3s+2)$. Lemma~\ref{lem:laguerre-two} is rational arithmetic.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:general}]
Let $\epsilon_N = U^{-2} + L^{-1}$. By Lemma~\ref{lem:moments},
$A = G - (\beta/(2U))G^+ + E'$ with entries of $E'$ of size $O(\epsilon_N)$,
so $A = G(I - Y)$ with $\nrm{Y} = O(U^{-1} + L^{-1})$, and the Neumann
series gives $A^{-1} = G^{-1} + (\beta/(2U))G^{-1}G^+G^{-1} +
O(\epsilon_N)$. As $\kappa_l = \sum_i(A^{-1})_{li}U^i$, every $\kappa_l$
is $O(U^s)$, and
\begin{align*}
\kappa_0 = U^s\Bigl[&(G^{-1})_{0s} + U^{-1}\bigl((G^{-1})_{0,s-1} \\
&+ \tfrac{\beta}{2}(G^{-1}G^+G^{-1})_{0s}\bigr) + O(\epsilon_N)\Bigr],
\end{align*}
with $(G^{-1})_{0,-1} = 0$. By Lemma~\ref{lem:alt}, $T_0 = 1/2 + O(L^{-1})$
and $T_l = O(L^{-1})$ for $l \ge 1$, so by \eqref{eq:endpoint}
$L(-1)^Nr_n(-1) = (\kappa_0/2)(1 + O(L^{-1})) + O(U^s/L)$, and
Lemma~\ref{lem:laguerre} turns the bracket into
$((-1)^s/s!)(1 + c_1/U + O(\epsilon_N))$ with $c_1 = -s(s+1) +
(\beta/2)(s+1)(3s+2)$, the stated $c_1$. Finally
$U^s/L = \alpha^mN^{m\alpha-1}$.
\end{proof}

\begin{proof}[Proof of Corollary~\ref{cor:threshold}]
If $m\alpha \ge 1$, take $K = \{-1\}$ in Theorem~\ref{thm:general}. If
$m\alpha < 1$, \eqref{eq:abel} with $w = z$ and $a_k = [z^k]r_n$ bounds
$|1 - z|\,|r_n(z)|$ by the variation of $([z^k]r_n)_k$ extended by zeros,
and $[z^{N-j}]r_n = \sum_l(\kappa_l/L)\,b_jx_j^l$. Each
$j \mapsto b_jx_j^l$ is log-concave ($\psi$ convex, $j^l$ log-concave),
hence unimodal, so its variation is twice its maximum, at most
$2l^le^{-l}$ by Lemma~\ref{lem:top}(1). The variation is thus
$O(U^s/L) = O(N^{m\alpha-1}) \to 0$, and $\sup_K|r_n| \le
O(N^{m\alpha-1})/\operatorname{dist}(K, 1)$.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:cubic} and its corollaries]
At $m = 3$, $\alpha = 2/5$, Theorem~\ref{thm:general} has
$\alpha^3/(2\cdot 2!) = \val{leadConst}$, $c_1 = \val{cOne}$ and
$c_1/U = 3N^{-2/5}$; multiplying the relative error
$O(N^{-4/5} + N^{-3/5})$ by $N^{1/5}$ gives Corollary~\ref{cor:cubic-second}
and the limit $\val{leadConst} > 0$. The weight is positive and decreasing
with $\omega_0 = 1$, and $\sum e^{k^{2/5}} = \infty$. For $n \ge 8$ and real
$t \in [n - \sqrt n - 1, n]$, covering every rounding of $n - \sqrt n$, the
mean value theorem gives $|n^{2/5} - t^{2/5}| \le \tfrac25(n/2)^{-3/5}
(\sqrt n + 1) \to 0$, so $\omega_n/\omega_t \to 1$; replacing
$\sqrt n + 1$ by $1$ gives \eqref{eq:ar}. Lean~4 checks this clause with
the floor $\lfloor\sqrt n\rfloor$ only; other roundings in Definition~1.2
of~\cite{as2022} rest on this written step. Corollary~\ref{cor:cubic-nodoubling} is $\omega_j/\omega_{2j} =
\exp((2^{2/5}-1)j^{2/5})$ with $2j \in [j, 2j+1]$. By Lemma~\ref{lem:kernel} and
Section~\ref{sec:setup}, $\nrm{r_n}_\omega^2 = r_n(0) =
L^{-1}b_N\,v(U)^{\mathsf T}A^{-1}v(U)$ with $b_N = e^{-N^{2/5}}$ and
$v(U)^{\mathsf T}A^{-1}v(U) = O(U^4)$, so $\nrm{r_n}_\omega \to 0$. Thus
$1 \in \overline{f\C[z]}$, which is invariant under the contraction
$g \mapsto zg$ ($\omega$ decreases), so it contains $\C[z]$ and $f$ is cyclic. The coefficients of $r_n$ are real by
\eqref{eq:endpoint}, giving Corollary~\ref{cor:cubic-conseq}, and
$\sum_k|[z^k]r_n| \ge |r_n(-1)| \to \infty$.
\end{proof}

% =============================================================================
% Trust section (machine-generated by ouropen trust -g)
% =============================================================================
\tbFullTrustBoundarySection

% =============================================================================
\section{Computational Verification}\label{sec:computation}
% =============================================================================

\emph{Exact checks.} Every computed number here comes from
\texttt{compute.py}, which decides $\val{checkCount}$ checks in exact
rational arithmetic: Lemma~\ref{lem:kernel} against the normal equations
for $\val{kernelCases}$ pairs of a polynomial and a weight (zeros at
$\pm 1$ and outside $\cD$ of multiplicity up to three; increasing,
decreasing, oscillating and summable-reciprocal weights), with the bound of
Lemma~\ref{lem:nec}; Lemma~\ref{lem:laguerre} for
$s \le \val{laguerreMax}$ and Lemma~\ref{lem:laguerre-two}; $c_1$ and the
leading factor of Theorem~\ref{thm:general} for $m \le 8$ and six values of
$\alpha$; the constants of Lemmas~\ref{lem:top} and~\ref{lem:alt} and of
Corollaries~\ref{cor:power} and~\ref{cor:cubic-nodoubling}; and the
box of Section~\ref{sec:intro}. They cover algebra and constants, not
the analytic estimates.

\emph{Certified numerics (not used in any proof).} An AI system of another
model family enclosed $r_n$ for the weight of Theorem~\ref{thm:cubic} in
outward-rounded interval arithmetic at $\val{caPoints}$ sizes from
$N = \val{caFirstN}$ to $N = \val{caLastN}$
(fixture in \texttt{data/}): $(-1)^Nr_n(-1) > 0$, the Wiener
norm rises from $\val{caWienerFirst}$ to $\val{caWienerLast}$, and at
$N = \val{caLastN}$, where $U$ is about six, $(-1)^Nr_n(-1)/N^{1/5} \ge
\val{caScaledLo}$, above $\val{leadConst}$ (values rounded down).

\emph{Checks of the proofs.} AI systems of two model families audited the
proofs line by line, one with planted errors. Of the Lean~4~\cite{demoura2021}
and Mathlib~\cite{mathlib2020} witnesses of Section~\ref{sec:trust-boundary},
the Dossier tabulates the ten closed sanity equalities; the other ten show
only that each theorem's hypotheses can hold together.

% =============================================================================
\section{Prior Work and Scope}\label{sec:prior}
% =============================================================================

\subsection{Earlier results}

Open Question~6 follows \cite[Theorem~5.5]{bc2021} (simple zeros in Hardy
and Bergman spaces). Theorem~\ref{thm:doubling} drops the monotonicity and
simplicity of \cite[Theorem~6.1]{bms2021}; the estimates of
Section~\ref{sec:proof-doubling} are ours. Acuaviva and
Seco~\cite[\S5]{as2022} also cite Felder and Le on repeated zeros ``in a
very similar context''; Felder and Le~\cite[Prop.~4.1, Thm.~4.5]{fl2022}
describe
$[f] = \overline{f\C[z]}$ as the orthogonal complement of the kernels and their
derivatives at reproducible zeros, and show that inner combinations of
kernels, their analogues of finite Blaschke products, are constant
multiples of projections of $k_0^{(d)}$ ($k_0 = 1$) onto $[f]$. We study
the residuals $r_n$ instead.

\subsection{Søvik's note}

Søvik~\cite{sovik2026} studies the zeros of $q_n$. For his block weight~\cite[(2)]{sovik2026}, which
satisfies \eqref{eq:ar}, and $f = (1-z)^2$, he writes the residual of degree
$M = M_m = 4^m$ as $z^MP(1/z)$ and proves $P(x)/P_0 \to 1$,
$P_0 = -M\varepsilon^2/(1-\cj\zeta)$, uniformly for
$x = \cj\zeta e^{-s/M}$, $|s| < (\log M)^2$, at each fixed
$\zeta \in \T\smallsetminus\{1\}$~\cite[Lemma~3]{sovik2026}, with
$\varepsilon = M^{-1/4}$ for even $m$. At $s = 0$ this gives, by our
computation, $|r_n(\zeta)| \sim M^{1/2}/|1-\zeta| \to \infty$ along
$n = M_m - 2$, $m$ even; he does not state this, and uses Lemma~3 to locate
zeros of $q_{M_m-2}$ (his Theorem~2). We credit unboundedness on $\T$ under
\eqref{eq:ar} to his Lemma~3. His weight fails Definition~1.2
($\omega_{k-\sqrt k}/\omega_k = e^{k^{1/4}}$ at $k = M_m$, $m$ even) and
\BMS; Theorem~\ref{thm:cubic} also holds for all $n$ with explicit
asymptotics. This comparison is our reading of his note.

\subsection{Searches and scope}

Logged searches on 30 November and 1 December 2026 (arXiv, OEIS, zbMATH,
CORE, Google Scholar, Semantic Scholar forward citations of~\cite{bc2021},
\cite{bms2021} and~\cite{as2022}, Stack Exchange, alphaXiv, Zenodo, Hexagon,
GitHub) found no statement of Theorem~\ref{thm:doubling}, \ref{thm:cubic}
or~\ref{thm:general}; a plain-ID GitHub screen found \cite{sovik2026},
which a quoted-ID sweep had missed. Not searched: MathSciNet, zbMATH full
text, published versions, the 2022 theses of R.~Centner and C.~Felder
(access refused), OpenAlex, HAL, DataCite, OSF and books. GitHub
phrase-screen hits in other repositories were not opened. Absence of a hit
is not evidence that none exists. Untreated: weights outside \BMS{} other
than $\exp(-k^\alpha)$, Wiener norms under \BMS, and $r_n$ on $Z(f)$.

\emph{Limitations.} Lemmas~\ref{lem:kernel}--\ref{lem:conv} are written
proofs outside the Lean~4 count: the Lean~4 proof of
Theorem~\ref{thm:doubling} bounds the Wiener norm of the conjugate reverse
of $f$ times $r_n$, and its helper declarations implying
Lemma~\ref{lem:conv} and weaker forms of Lemmas~\ref{lem:nec}
and~\ref{lem:exterior-only} are not compared or counted. Identifying the
weight of Theorem~\ref{thm:cubic} with Definition~1.2 is a citation outside
Lean~4. No human mathematician has refereed the proofs.

% =============================================================================
\section{Data Availability, Reproducibility, and Use of AI}\label{sec:data}
% =============================================================================

{\raggedright
\emph{Data and code.} Manuscript, \texttt{compute.py}, \texttt{data/},
figures, \texttt{references-checked.md}, and trust manifests accompany this
draft (\url{https://mathdiscoveries.org/results/optimal-approximants-oq6-multiple-zeros});
rebuild via \texttt{ouropen check -p . -s -o receipt.json}.\par}
\noindent\emph{Use of AI.} Generated and checked by AI systems; no human mathematician
has yet refereed the proof. AI systems found the results, wrote the proofs,
code and text, and ran the Section~\ref{sec:computation} checks.

\begin{thebibliography}{9}
\interlinepenalty=10000
\bibitem{as2022} A.~Acuaviva and D.~Seco, Equidistribution of zeros of some
polynomials related to cyclic functions, arXiv:2110.06788v1 (published in
\emph{Anal. Math. Phys.} \textbf{12} (2022), no.~2, Paper No.~53,
doi:10.1007/s13324-022-00655-z).
\bibitem{bc2021} C.~Bénéteau and R.~Centner, A survey of optimal polynomial
approximants, applications to digital filter design, and related open
problems, arXiv:2102.01725v1 (published in \emph{Complex Anal. Synerg.}
\textbf{7} (2021), no.~2, Paper No.~16, doi:10.1007/s40627-021-00068-x).
\bibitem{bms2021} C.~Bénéteau, M.~Manolaki and D.~Seco, Boundary behavior of
optimal polynomial approximants, arXiv:1901.00694v2 (published in
\emph{Constr. Approx.} \textbf{54} (2021), 157--183,
doi:10.1007/s00365-020-09508-z).
\bibitem{demoura2021} L.~de~Moura and S.~Ullrich, The Lean~4 theorem prover
and programming language, in \emph{Automated Deduction -- CADE 28}, LNCS
\textbf{12699}, Springer (2021), 625--635,
doi:10.1007/978-3-030-79876-5\_37; author copy at
\url{https://lean-lang.org/papers/lean4.pdf}.
\bibitem{fl2022} C.~Felder and T.~Le, Analogues of finite Blaschke products
as inner functions, arXiv:2105.01766v2 (published in \emph{Bull. London Math.
Soc.} \textbf{54} (2022), no.~4, 1197--1219, doi:10.1112/blms.12620).
\bibitem{mathlib2020} The mathlib Community, The Lean mathematical library,
arXiv:1910.09336v2 (published in \emph{Proc. 9th ACM SIGPLAN Int. Conf.
Certified Programs and Proofs (CPP '20)}, ACM (2020), 367--381,
doi:10.1145/3372885.3373824).
\bibitem{sovik2026} Ø.~Søvik, Remarks on the zeros of optimal polynomial
approximants, preprint dated 13 October 2026,
\url{https://github.com/Oisov/math-preprints}, file
\texttt{papers/opa-zeros-remarks.pdf}.
\end{thebibliography}

\end{document}
<!-- END PART 3 -->
