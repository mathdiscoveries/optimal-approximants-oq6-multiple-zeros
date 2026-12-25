#!/usr/bin/env python3
"""Generate the discovery and proof architecture figure (300 DPI)."""

# Standard Library
import hashlib
import json
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')

# Third Party
import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
WIDTH, HEIGHT = 6.5, 3.56
DPI = 300
BODY, HEAD = 7.5, 8.5
INK, MUTED = '#1E293B', '#475569'
EDGE, FILL, BAND = '#475569', '#F8FAFC', '#E2E8F0'

ROWS = [
    ('(i) What was found', [
        ('Doubling condition (28)', [r'compact convergence $\Leftrightarrow$ no zero',
                                     r'on $\mathbb{T}$ or $\sum 1/\omega_k'
                                     r'=\infty$']),
        ('Cyclic cubic', [r'$(1-z)^3$, $\omega_k=\exp(-k^{2/5})$:',
                          r'$|r_n(-1)|\sim\frac{2}{125}N^{1/5}$']),
        ('Stretched exponentials', [r'$(1-z)^m$, $\exp(-k^\alpha)$:',
                                    r'converges $\Leftrightarrow$ $m\alpha<1$']),
    ]),
    ('(ii) How AI systems found it', [
        ('Finite Gram system', ['coefficients $W_k\\,p(k)$, with',
                                r'$p$ in the span of $\bar\lambda^k k^h$']),
        ('Test of the expectation', ['Acuaviva–Seco Definition 1.2',
                                     'and $(1-z)^3$: Laguerre limit']),
        ('General law', [r'$(1-z)^m$, $\exp(-k^\alpha)$: second',
                                   r'term and threshold $m\alpha=1$']),
    ]),
    ('(iii) Written proof methods (all 24/24 statements checked in Lean 4)', [
        ('Doubling criterion', ['Gram blocks, dyadic sums,',
                                'exterior reversal, Abel sum']),
        ('Cubic counterexample', ['moments, alternating sums,',
                                  'Laguerre inverse entries']),
        ('General threshold law', ['Laguerre matrix expansion,',
                                   'log-concavity and variation']),
    ]),
]


def main():
    """Draw three bands of three cards and write the receipt."""
    plt.rcParams.update({'mathtext.fontset': 'dejavusans'})
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')
    left, gap, pad = 0.04, 0.2, 0.08
    card_w = (WIDTH - 2 * left - 2 * gap) / 3
    card_h, band_h, step = 0.66, 0.25, 1.12
    y = HEIGHT - 0.04
    texts, worst = [], 0.0
    for title, cards in ROWS:
        ax.add_patch(patches.Rectangle((left, y - band_h), WIDTH - 2 * left,
                                       band_h, fc=BAND, ec='none'))
        ax.text(left + pad, y - band_h / 2, title, fontsize=HEAD,
                weight='bold', color=INK, va='center')
        top = y - band_h - 0.07
        for k, (head, lines) in enumerate(cards):
            x = left + k * (card_w + gap)
            ax.add_patch(patches.Rectangle((x, top - card_h), card_w, card_h,
                                           fc=FILL, ec=EDGE, lw=0.8))
            ax.text(x + pad, top - 0.07, head, fontsize=HEAD - 0.5,
                    weight='bold', color=INK, va='top')
            for j, line in enumerate(lines):
                item = ax.text(x + pad, top - 0.28 - 0.2 * j, line,
                               fontsize=BODY, color=INK, va='top')
                texts.append((item, x + card_w))
            if k:
                ax.annotate('', xy=(x - 0.03, top - card_h / 2),
                            xytext=(x - gap + 0.03, top - card_h / 2),
                            arrowprops={'arrowstyle': '-|>', 'lw': 1,
                                        'color': MUTED})
        y -= step
    ax.text(left, 0.1, 'No human mathematician has yet refereed the proof. '
            'Lean share: see Section 4.', fontsize=BODY, color=MUTED,
            va='center')
    fig.canvas.draw()
    for item, right in texts:
        box = item.get_window_extent().transformed(ax.transData.inverted())
        worst = max(worst, box.x1 - right)
    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name, 'dpi': DPI, 'size_in': [WIDTH, HEIGHT],
        'min_font_pt': BODY, 'max_card_overflow_in': round(max(worst, 0), 4),
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'discovery_architecture.out').write_text(
        json.dumps(rec, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
