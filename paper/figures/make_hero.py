#!/usr/bin/env python3
"""Generate the page-1 hero: threshold, cubic growth, doubling decay."""

# Standard Library
from decimal import Decimal
import hashlib
import json
import pathlib
from fractions import Fraction

# Third Party
import matplotlib

matplotlib.use('Agg')

# Third Party
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parent
SIZE = (6.51, 1.6)
DPI = 300
MIN_PT = 8.0
INK, MUTED = '#1E293B', '#475569'
BLUE, ORANGE = '#2a78d6', '#c2410c'


def style(ax, title):
    """Recessive axes with a plain title."""
    ax.set_title(title, fontsize=8.5, color=INK, loc='left', pad=4)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        ax.spines[side].set_color(MUTED)
    ax.tick_params(labelsize=MIN_PT, colors=MUTED, length=2, pad=2)


def threshold(ax):
    """The curve m alpha = 1 with the cubic's point."""
    x = np.linspace(0.06, 0.99, 600)
    ax.fill_between(x, np.minimum(1 / x, 6.4), 6.4, color=ORANGE, alpha=0.14,
                    lw=0)
    ax.fill_between(x, 0.5, np.minimum(1 / x, 6.4), color=BLUE, alpha=0.12,
                    lw=0)
    ax.plot(x, 1 / x, color=INK, lw=1.2)
    for m in range(1, 7):
        for a in (Fraction(k, 10) for k in range(1, 10)):
            ok = m * a < 1
            ax.plot([float(a)], [m], 'o', ms=2.6,
                    color=BLUE if ok else ORANGE, zorder=3)
    ax.plot([0.4], [3], 's', ms=6, color=ORANGE, mec=INK, mew=0.9, zorder=5)
    ax.set_xlim(0.06, 0.99)
    ax.set_ylim(0.5, 6.4)
    ax.set_xticks([0.2, 0.4, 0.6, 0.8], ['0.2', '2/5', '0.6', '0.8'])
    ax.set_yticks([1, 3, 5])
    ax.set_xlabel(r'$\alpha$ in $\exp(-k^\alpha)$', fontsize=MIN_PT,
                  color=INK, labelpad=1)
    ax.set_ylabel('multiplicity $m$', fontsize=MIN_PT, color=INK, labelpad=1)
    style(ax, r'$(1-z)^m$: converges $\Leftrightarrow$ $m\alpha<1$')


def cubic(ax):
    """Certified values for the cubic at five sizes (data file)."""
    rows = json.loads((PAPER / 'data' / 'ca02-record-fixture.json')
                      .read_text())['track_a6_ca02_intervals']['checkpoints']
    big = [r['N'] for r in rows]
    wien_str = [
        str(r['wiener_norm']['lo'] if isinstance(r['wiener_norm'], dict)
            else r['wiener_norm'][0])
        for r in rows
    ]
    wien_plot = [float(s) for s in wien_str]
    for r, s in zip(rows, wien_str):
        src_lo = Decimal(
            str(r['wiener_norm']['lo'] if isinstance(r['wiener_norm'], dict)
                else r['wiener_norm'][0]))
        if Decimal(s) > src_lo:
            raise AssertionError(
                f'serialized lower bound {s} exceeds source {src_lo} '
                f'at N={r["N"]}')
    ax.plot(big, wien_plot, '-o', color=ORANGE, lw=1.4, ms=4)
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_yticks([2, 5, 10, 20], ['2', '5', '10', '20'])
    ax.set_yticks([], minor=True)
    ax.set_xticks([10, 100, 1000], ['$10$', '$10^2$', '$10^3$'])
    ax.set_xlabel('$N$', fontsize=MIN_PT, color=INK, labelpad=1)
    style(ax, r'$(1-z)^3$, $e^{-k^{2/5}}$: Wiener norm')
    return {str(n): s for n, s in zip(big, wien_str)}


def decay(ax):
    """Residual at -1 under doubling, from the box (numbers.json)."""
    vals = json.loads((PAPER / 'numbers.json').read_text())['values']
    big = [10, 20, 40]
    out = []
    for n in big:
        v = vals[f'boxRminus{n}']
        out.append(float(Fraction(v['raw'])))
    ax.plot(big, out, '-o', color=BLUE, lw=1.4, ms=4)
    ax.set_xticks(big)
    ax.set_xlim(6, 44)
    ax.set_ylim(0, 0.5)
    ax.set_yticks([0, 0.25, 0.5], ['0', '1/4', '1/2'])
    ax.set_xlabel('$N$', fontsize=MIN_PT, color=INK, labelpad=1)
    style(ax, r'$(1-z)^3$, $1/(k+1)$: $r_n(-1)$')
    return dict(zip(big, out))


def main():
    """Draw the three panels and write the receipt."""
    plt.rcParams.update({'font.size': MIN_PT, 'mathtext.fontset': 'dejavusans'})
    fig, axes = plt.subplots(1, 3, figsize=SIZE, dpi=DPI,
                             gridspec_kw={'width_ratios': [1.2, 1, 1]})
    threshold(axes[0])
    wien = cubic(axes[1])
    box = decay(axes[2])
    fig.subplots_adjust(left=0.06, right=0.995, top=0.85, bottom=0.255,
                        wspace=0.28)
    out = HERE / 'hero.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name, 'dpi': DPI, 'size_in': list(SIZE),
        'aspect': round(SIZE[0] / SIZE[1], 3), 'min_font_pt': MIN_PT,
        'wiener_lower_bounds': wien, 'box_residuals': box,
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'hero.out').write_text(
        json.dumps(rec, indent=2, sort_keys=True) + '\n')
    # Re-parse serialized receipt and verify every exported lower bound <= source.
    saved = json.loads((HERE / 'hero.out').read_text())
    src_rows = json.loads((PAPER / 'data' / 'ca02-record-fixture.json')
                          .read_text())['track_a6_ca02_intervals']['checkpoints']
    src_by_n = {
        str(r['N']): Decimal(
            str(r['wiener_norm']['lo'] if isinstance(r['wiener_norm'], dict)
                else r['wiener_norm'][0]))
        for r in src_rows
    }
    for n_key, val_str in saved['wiener_lower_bounds'].items():
        if not isinstance(val_str, str):
            raise AssertionError(
                f'wiener_lower_bounds[{n_key!r}] must be an exact decimal string')
        if Decimal(val_str) > src_by_n[n_key]:
            raise AssertionError(
                f'exported lower bound {val_str} > source {src_by_n[n_key]} '
                f'at N={n_key}')


if __name__ == '__main__':
    main()
