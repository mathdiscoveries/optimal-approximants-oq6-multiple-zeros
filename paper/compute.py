"""Hermetic exact checks for the optimal-approximants manuscript.

Every computed number printed in the manuscript comes from here. Groups:

1. the Gram lemma (the kernel formula) on exact rational weights: the minimizer
   from the normal equations in q equals the kernel residual, f divides
   1 - r, ||r||^2 = r(0), and 1 <= S_N ||r||^2 at a circle root.
2. The Laguerre lemma: the entries of G^{-1} and G^{-1} G+ G^{-1}, s <= 9.
3. The constants of Theorems 2 and 15, the numerical bounds of the weight
   and alternating-sum lemmas, and the doubling claims of Corollaries 4
   and 19.
4. The Section 1 Python box, run verbatim: the Gram system for (1 - z)^3
   and the weight 1/(k + 1) at N = 10, 20, 40.
5. The data file in data/, certified intervals for Theorem 2 that were
   computed elsewhere: its SHA-256 hash and three comparisons of its
   interval ends.

There are 34 checks. The 30 of groups 1 to 4 are decided in exact rational
arithmetic. The four of group 5 test the data file: one compares its
SHA-256 hash, and three compare decimal strings from it as exact rationals.
They do not recompute the intervals. Every recorded check tests a
statement that could fail; aggregates of other checks are not recorded.
Run standalone with `python -I compute.py`; without `ouropen_emit` beside
it, the fallback Emitter below writes the same numbers.json schema.
"""

# Standard Library
from contextlib import redirect_stdout
from fractions import Fraction as Q
import hashlib
import io
import json
from math import factorial

try:
    # First Party
    from ouropen_emit import Emitter
except ImportError:
    _ONES = (
        'zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight',
        'nine', 'ten', 'eleven', 'twelve', 'thirteen', 'fourteen', 'fifteen',
        'sixteen', 'seventeen', 'eighteen', 'nineteen',
    )
    _TENS = (
        '', '', 'twenty', 'thirty', 'forty', 'fifty', 'sixty', 'seventy',
        'eighty', 'ninety',
    )

    def _int_to_english(n):
        if n < 0:
            return 'minus ' + _int_to_english(-n)
        if n < 20:
            return _ONES[n]
        if n < 100:
            tens, rem = divmod(n, 10)
            return _TENS[tens] if rem == 0 else f'{_TENS[tens]}-{_ONES[rem]}'
        if n < 1000:
            hundreds, rem = divmod(n, 100)
            head = f'{_ONES[hundreds]} hundred'
            return head if rem == 0 else f'{head} {_int_to_english(rem)}'
        if n < 1_000_000:
            thousands, rem = divmod(n, 1000)
            head = f'{_int_to_english(thousands)} thousand'
            return head if rem == 0 else f'{head} {_int_to_english(rem)}'
        raise ValueError(f'int_to_english out of range: {n}')

    def _format_tex_int(n):
        sign = '-' if n < 0 else ''
        digits = str(abs(n))
        if len(digits) <= 4:
            return sign + digits
        groups = []
        while digits:
            groups.append(digits[-3:])
            digits = digits[:-3]
        return sign + '{,}'.join(reversed(groups))

    class Emitter:
        """Minimal stand-in for ouropen_emit.Emitter (same output schema)."""

        def __init__(self, out_path='numbers.json'):
            self.out_path = out_path
            self.values = {}
            self.tables = {}
            self.checks = []

        def check(self, name, condition, detail=''):
            ok = bool(condition)
            self.checks.append({'name': name, 'ok': ok, 'detail': detail})
            if not ok:
                raise AssertionError(f'compute check failed ({name}): '
                                     f'{detail}')

        def emit(self, key, value, *, tex=None, note='', word=None):
            if key in self.values:
                raise ValueError(f'duplicate value key: {key!r}')
            if tex is None:
                if isinstance(value, int) and not isinstance(value, bool):
                    tex = _format_tex_int(value)
                elif isinstance(value, Q) and value.denominator != 1:
                    tex = (f'{_format_tex_int(value.numerator)}/'
                           f'{_format_tex_int(value.denominator)}')
                elif isinstance(value, Q):
                    tex = _format_tex_int(value.numerator)
                else:
                    tex = str(value)
            if (word is None and isinstance(value, int)
                    and not isinstance(value, bool)
                    and -999_999 <= value <= 999_999):
                word = _int_to_english(value)
            self.values[key] = {'key': key, 'raw': str(value), 'tex': tex,
                                'word': word, 'ratio': None, 'note': note,
                                'auxiliary': False}
            return value

        def save(self):
            payload = {'schema': 'paper-numbers-v1',
                       'values': dict(sorted(self.values.items())),
                       'tables': dict(sorted(self.tables.items())),
                       'checks': self.checks,
                       'input_params': []}
            with open(self.out_path, 'w', encoding='utf-8') as fh:
                fh.write(json.dumps(payload, indent=2, sort_keys=True,
                                    allow_nan=False) + '\n')
            return self.out_path


CA02_FIXTURE = 'data/ca02-record-fixture.json'
CA02_FIXTURE_SHA = (
    '168715821f4893d9c0663afce32b2274a2a9b934ed7377c55ce9ece39cad9761')


# ---------------------------------------------------------------- algebra
def solve(a, b):
    """Solve a x = b over the rationals by Gaussian elimination."""
    n = len(a)
    m = [list(map(Q, row)) + [Q(v)] for row, v in zip(a, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c] / m[c][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [m[i][n] / m[i][i] for i in range(n)]


def inverse(a):
    n = len(a)
    cols = [solve(a, [Q(int(i == j)) for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def poly_mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def poly_eval(p, x):
    out = Q(0)
    for c in reversed(p):
        out = out * x + c
    return out


def poly_divmod(num, den):
    num = list(num)
    out = [Q(0)] * max(1, len(num) - len(den) + 1)
    for i in range(len(num) - len(den), -1, -1):
        c = num[i + len(den) - 1] / den[-1]
        out[i] = c
        for j, d in enumerate(den):
            num[i + j] -= c * d
    return out, num[:len(den) - 1]


def from_roots(roots):
    """Coefficients (constant first) of prod (1 - z / lam)^mult."""
    f = [Q(1)]
    for lam, mult in roots:
        for _ in range(mult):
            f = poly_mul(f, [Q(1), -1 / Q(lam)])
    return f


# ------------------------------------------------- the Gram lemma, two ways
def residual_direct(f, omega, n):
    """Minimize sum omega_k |[z^k](1 - q f)|^2 over deg q <= n."""
    big = n + len(f) - 1
    basis = [[Q(0)] * i + f + [Q(0)] * (n - i) for i in range(n + 1)]
    gram = [[sum(omega[k] * u[k] * v[k] for k in range(big + 1))
             for v in basis] for u in basis]
    rhs = [omega[0] * u[0] for u in basis]
    q = solve(gram, rhs)
    qf = [sum(q[i] * basis[i][k] for i in range(n + 1))
          for k in range(big + 1)]
    return [int(k == 0) - qf[k] for k in range(big + 1)]


def residual_kernel(roots, omega, n):
    """The Gram lemma: c_k = W_k p(k), p in E represents evaluation at 0."""
    d = sum(m for _, m in roots)
    big = n + d
    w = [1 / x for x in omega[:big + 1]]
    seqs = [[Q(lam)**k * Q(k)**h for k in range(big + 1)]
            for lam, mult in roots for h in range(mult)]
    gram = [[sum(w[k] * a[k] * b[k] for k in range(big + 1)) for b in seqs]
            for a in seqs]
    coef = solve(gram, [a[0] for a in seqs])
    p = [sum(c * a[k] for c, a in zip(coef, seqs)) for k in range(big + 1)]
    return [w[k] * p[k] for k in range(big + 1)], sum(w)


def check_kernel(e, label, roots, omega, n):
    f = from_roots(roots)
    direct = residual_direct(f, omega, n)
    kern, s_n = residual_kernel(roots, omega, n)
    one_minus = [int(k == 0) - c for k, c in enumerate(kern)]
    _, rem = poly_divmod(one_minus, f)
    norm_sq = sum(omega[k] * kern[k]**2 for k in range(len(kern)))
    ok = (direct == kern and all(x == 0 for x in rem)
          and norm_sq == kern[0])
    if any(abs(Q(lam)) == 1 for lam, _ in roots):
        ok = ok and norm_sq * s_n >= 1
    e.check(f'kernel_{label}', ok, f'n={n}')
    return ok


# ------------------------------------------------------- the Laguerre lemma
def laguerre_rows(s_max):
    rows = []
    for s in range(s_max + 1):
        g = [[Q(factorial(i + l)) for l in range(s + 1)]
             for i in range(s + 1)]
        gp = [[Q(factorial(i + l + 2)) for l in range(s + 1)]
              for i in range(s + 1)]
        gi = inverse(g)
        sandwich = matmul(matmul(gi, gp), gi)
        sign = (-1)**s
        ok = gi[0][s] == Q(sign, factorial(s))
        if s >= 1:
            ok = ok and gi[0][s - 1] == Q(-sign * (s + 1), factorial(s - 1))
        ok = ok and sandwich[0][s] == Q(sign * (s + 1) * (3 * s + 2),
                                        factorial(s))
        rows.append((s, gi, sandwich, ok))
    return rows


def c_one(m, alpha):
    beta = 1 - alpha
    return m * (beta * (3 * m - 1) / 2 - (m - 1))


def c_one_from_g(m, alpha, gi, sandwich):
    s = m - 1
    beta = 1 - alpha
    lower = gi[0][s - 1] if s >= 1 else Q(0)
    return (lower + beta / 2 * sandwich[0][s]) / gi[0][s]


# ------------------------------------------------------------- the box
def box():
    """The Section 1 Python box, verbatim (indented one level)."""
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


def decimal(x, places):
    """Round a nonnegative rational down to the given number of places."""
    scaled = (x.numerator * 10**places) // x.denominator
    whole, frac = divmod(scaled, 10**places)
    return f'{whole}.{frac:0{places}d}'


def frac_tex(x):
    return '\\tfrac{%d}{%d}' % (x.numerator, x.denominator)


def sha256(path):
    with open(path, 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def main():
    e = Emitter()

    # 1. The Gram lemma on exact weights. The weights are rational and positive;
    #    several are not monotone, and one has a summable reciprocal series.
    hardy = [Q(1)] * 60
    bergman = [Q(1, k + 1) for k in range(60)]
    dirichlet = [Q(k + 1) for k in range(60)]
    square = [Q((k + 1)**2) for k in range(60)]
    wobble = [Q(3, 2) if k % 2 else Q(1) for k in range(60)]
    wobble[0] = Q(1)
    cases = [
        ('hardy_double', [(1, 2)], hardy, 6),
        ('bergman_triple', [(1, 3)], bergman, 7),
        ('dirichlet_mixed', [(1, 2), (-1, 1), (2, 1)], dirichlet, 6),
        ('square_summable', [(1, 2), (-1, 2)], square, 5),
        ('wobble_exterior', [(1, 1), (-1, 2), (Q(-3, 2), 2)], wobble, 6),
        ('exterior_only', [(2, 2), (-3, 1)], bergman, 6),
    ]
    for c in cases:
        check_kernel(e, *c)

    # 2. The Laguerre lemma for s = 0..9 and the explicit s = 2 inverse.
    rows = laguerre_rows(9)
    e.check('laguerre_all', all(ok for *_, ok in rows))
    s2 = rows[2]
    e.check('ginv_s2', s2[1] == [[3, -3, Q(1, 2)], [-3, 5, -1],
                                 [Q(1, 2), -1, Q(1, 4)]])
    e.check('sandwich_s2', s2[2][0][2] == 12)
    e.check('det_g_s2', solve([[1, 1, 2], [1, 2, 6], [2, 6, 24]],
                              [1, 0, 0]) == [3, -3, Q(1, 2)])

    # 3. Constants of Theorems 2 and 15.
    alphas = [Q(1, 5), Q(1, 3), Q(2, 5), Q(1, 2), Q(3, 5), Q(4, 5)]
    e.check('c1_matches_laguerre', all(
        c_one(m, a) == c_one_from_g(m, a, rows[m - 1][1], rows[m - 1][2])
        for m in range(1, 9) for a in alphas))
    alpha, m = Q(2, 5), 3
    lead = alpha**m / (2 * factorial(m - 1))
    c1 = c_one(m, alpha)
    e.check('lead_2_125', lead == Q(2, 125))
    e.check('c1_6_5', c1 == Q(6, 5))
    e.check('second_term', lead * c1 / alpha == Q(6, 125))
    e.check('growth_exponent', m * alpha - 1 == Q(1, 5))
    e.check('error_exponent', m * alpha - 1 - (1 - alpha) == Q(-2, 5))
    e.check('c1_over_u', c1 / alpha == 3)
    # Leading factor of Theorem 15 from the computed inverse: L(-1)^N r_n(-1)
    # ~ kappa_0 / 2 with kappa_0 ~ U^s (G^{-1})_{0s} and U^s / L = alpha^m
    # N^(m alpha - 1), so the factor is alpha^m (G^{-1})_{0s} / 2.
    e.check('lead_matches_laguerre', all(
        a**mm * rows[mm - 1][1][0][mm - 1] / 2
        == (-1)**(mm - 1) * a**mm / (2 * factorial(mm - 1))
        for mm in range(1, 9) for a in alphas))
    e.check('critical_m2', Q(1, 2)**2 / 2 * (-1) == Q(-1, 8))
    # Weight lemma (2): alpha(1-alpha)(2-alpha)/6 * 8 <= (8/3) alpha.
    e.check('lemma41_remainder', all(
        a * (1 - a) * (2 - a) * 8 / 6 <= Q(8, 3) * a for a in alphas))
    e.check('lemma41_t_bound', all((1 - a) / 2 + Q(4, 3) <= 2
                                   for a in alphas))
    # Alternating-sum lemma: int_0^inf (l(l-1)u^(l-2) + 5 l u^(l-1) + 12.5 u^l) e^(-u)
    # equals l! (1 + 5 + 12.5) for l >= 2 and is at most 18.5 l! always.
    def h2_integral(l):
        out = Q(25, 2) * factorial(l)
        if l >= 1:
            out += 5 * l * factorial(l - 1)
        if l >= 2:
            out += l * (l - 1) * factorial(l - 2)
        return out
    e.check('lemma43_integral', all(h2_integral(l) <= Q(37, 2) * factorial(l)
                                    for l in range(12)))
    # Alternating-sum lemma: the window [0, J + 2], J = floor(N/2), lies in
    # [0, 0.6 N] for every N >= 20 (checked to N < 4000), and fails at
    # N = 18, so the hypothesis N >= 20 is not idle.
    e.check('lemma43_window',
            all(n // 2 + 2 <= Q(3, 5) * n for n in range(20, 4000))
            and 18 // 2 + 2 > Q(3, 5) * 18)

    # Remark on Definition 1.2: the exponent of the window bound.
    e.check('window_exponent', Q(1, 2) - Q(3, 5) == Q(-1, 10))
    # (28) fails: omega_j / omega_2j = exp((2^(2/5) - 1) j^(2/5)), and
    # 2^(2/5) - 1 > 3/10 because (13/10)^5 < 4 = (2^(2/5))^5.
    e.check('doubling_gap_lower', Q(13, 10)**5 < 4)
    # Power weights (k+1)^a: (28) holds with C = 2^|a|; checked exactly for
    # integer a in [-3, 3] and every pair j <= k <= 2j+1 with j < 40.
    e.check('power_doubling', all(
        Q(1, 2**abs(a)) * Q(j + 1)**a <= Q(k + 1)**a
        <= 2**abs(a) * Q(j + 1)**a
        for a in range(-3, 4) for j in range(40)
        for k in range(j, 2 * j + 2)))

    # 4. The Section 1 box; its printed values are recomputed here.
    buf = io.StringIO()
    with redirect_stdout(buf):
        box()
    lines = [ln.split() for ln in buf.getvalue().splitlines()]
    box_vals = {}
    for big, c0, rm1 in lines:
        kern, _ = residual_kernel([(1, 3)], bergman, int(big) - 3)
        box_vals[int(big)] = (Q(c0), Q(rm1))
        e.check(f'box_{big}', kern[0] == Q(c0)
                and sum((-1)**k * x for k, x in enumerate(kern)) == Q(rm1))
    e.check('box_decreasing', box_vals[10][1] > box_vals[20][1]
            > box_vals[40][1] > 0)

    # 5. Record fixture for Theorem 2: certified intervals at N <= 1000.
    exact = len(e.checks)  # groups 1 to 4: exact rational arithmetic only
    e.check('ca02_fixture_sha', sha256(CA02_FIXTURE) == CA02_FIXTURE_SHA)
    with open(CA02_FIXTURE) as fh:
        fix = json.load(fh)
    pts = fix['track_a6_ca02_intervals']['checkpoints']
    last = pts[-1]
    first = pts[0]
    lo = Q(last['scaled_by_N_1_5']['lo'])
    hi = Q(last['scaled_by_N_1_5']['hi'])
    wien_lo = [Q(p['wiener_norm']['lo']) for p in pts]
    e.check('ca02_positive', all(Q(p['signed_residual']['lo']) > 0
                                 for p in pts))
    e.check('ca02_wiener_increasing', all(
        Q(a['wiener_norm']['hi']) < Q(b['wiener_norm']['lo'])
        for a, b in zip(pts, pts[1:])))
    e.check('ca02_above_lead', lo > Q(2, 125))

    # Emitted values.
    e.emit('kernelCases', len(cases), note='exact cases of the Gram lemma')
    e.emit('laguerreMax', len(rows) - 1, note='largest s checked in the Laguerre lemma')
    e.emit('leadConst', lead, tex=frac_tex(lead))
    e.emit('secondConst', lead * c1 / alpha, tex=frac_tex(lead * c1 / alpha))
    e.emit('cOne', c1, tex=frac_tex(c1))
    for big, (c0, rm1) in box_vals.items():
        e.emit(f'boxRzero{big}', c0, tex=decimal(c0, 6),
               note='r_n(0), rounded down')
        e.emit(f'boxRminus{big}', rm1, tex=decimal(rm1, 6),
               note='r_n(-1), rounded down')
    e.emit('caFirstN', first['N'])
    e.emit('caLastN', last['N'])
    e.emit('caScaledLo', lo, tex=decimal(lo, 6),
           note='lower end of the certified interval, rounded down')
    e.emit('caWienerFirst', wien_lo[0], tex=decimal(wien_lo[0], 2))
    e.emit('caWienerLast', wien_lo[-1], tex=decimal(wien_lo[-1], 2))
    e.emit('caPoints', len(pts))
    e.emit('checkCount', len(e.checks),
           note='all checks in compute.py')
    e.emit('exactCheckCount', exact,
           note='checks of groups 1 to 4, exact rational arithmetic')
    e.emit('dataCheckCount', len(e.checks) - exact,
           note='checks of the data file: one hash, three comparisons')
    e.save()


if __name__ == '__main__':
    main()
