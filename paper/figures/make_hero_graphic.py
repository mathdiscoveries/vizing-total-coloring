#!/usr/bin/env python3
"""Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.72 in, 300 DPI).

Four panels: the fractional total chromatic number of the Moebius ladders
(exact fractions from the closed form of the paper), the dense bipartite
results, the forced class sizes of G_3^*, and the boundary that is not
claimed. Every label is at least 8 pt at print size. Writes hero_graphic.png
and hero_graphic.out (size and the plotted values).
"""
# Standard Library
from fractions import Fraction as F
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 6.42, 1.53
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER, PANEL = '#4A5568', '#EDF3F7', '#FDF6E7', '#F2F4F6'
FS = 8.0  # minimum label size, points at print scale


def chif_moebius(k):
    """chi_f''(M_2k) by the closed form of the paper (k = 3t + s)."""
    t, s = (k - 1) // 3, (k - 1) % 3 + 1
    return F(4) if s <= t else F(5 * k, 4 * t + s)


def panel(ax, x0, w, title, fill):
    ax.add_patch(FancyBboxPatch(
        (x0, 0.04), w, 0.92, boxstyle='round,pad=0,rounding_size=0.025',
        linewidth=0.8, edgecolor=NAVY, facecolor=fill, transform=ax.transAxes))
    ax.text(x0 + 0.010, 0.875, title, transform=ax.transAxes,
            fontsize=FS + 0.5, fontweight='bold', color=DARK, va='center',
            ha='left')


def axes_style(sub):
    sub.tick_params(labelsize=FS, length=2, pad=1.5, colors=INK)
    sub.minorticks_off()
    for side in ('top', 'right'):
        sub.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        sub.spines[side].set_linewidth(0.6)


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    gap = 0.008
    widths = [0.300, 0.235, 0.255, 0.170]
    xs, x = [], gap
    for w in widths:
        xs.append(x)
        x += w + gap
    t = ax.transAxes

    # Panel 1: chi_f''(M_2k)
    panel(ax, xs[0], widths[0], r'1  $\chi_f^{\prime\prime}$ of Möbius ladders', TINT)
    ks = list(range(2, 17))
    vals = [chif_moebius(k) for k in ks]
    sub = fig.add_axes([xs[0] + 0.040, 0.245, widths[0] - 0.052, 0.500])
    sub.set_facecolor(TINT)
    sub.axhline(4, color=MUTED, linewidth=0.6, linestyle=(0, (2, 2)))
    for k, v in zip(ks, vals):
        sub.plot([k], [float(v)], marker='o', markersize=3.2,
                 color=GOLD if v > 4 else NAVY, linestyle='none')
    sub.set_ylim(3.8, 5.25)
    sub.set_xlim(1.3, 16.7)
    sub.set_yticks([4, 4.5, 5])
    sub.set_yticklabels(['4', '4.5', '5'])
    sub.set_xticks([2, 5, 9, 12, 16])
    axes_style(sub)
    sub.text(4.3, 4.98, r'above 4: $k=2,3,5,6,9$',
             fontsize=FS, color=GOLD, va='center')
    ax.text(xs[0] + widths[0] / 2 + 0.02, 0.105, r'$k$;  $\chi^{\prime\prime}=5$'
            ' for every $k$', transform=t, fontsize=FS, color=INK,
            va='center', ha='center')

    # Panel 2: dense bipartite graphs
    panel(ax, xs[1], widths[1], '2  Exact families', TINT)
    rows = [(r'$K_{n,n}-F$, 2-factor $F$, no $C_4$:', NAVY),
            (r'   Type 2, $\chi^{\prime\prime}=n$', INK),
            (r'$K_{n,n}-F$, $F$ Hamiltonian:', NAVY),
            (r'   $\chi_f^{\prime\prime}=n^2/(n+1)$, $n\geq 4$', INK),
            (r'prisms $Y_n$, $n\geq 3$:', NAVY),
            (r'   $\chi^{\prime\prime}=4$ unless $n=5$', INK)]
    for i, (s, c) in enumerate(rows):
        ax.text(xs[1] + 0.010, 0.735 - 0.122 * i, s, transform=t, fontsize=FS,
                color=c, va='center')

    # Panel 3: forced class sizes of G_3^*
    panel(ax, xs[2], widths[2], r'3  Forced classes, $G_3^*$', AMBER)
    sizes = [14, 12, 12, 12]
    sub = fig.add_axes([xs[2] + 0.040, 0.245, widths[2] - 0.055, 0.500])
    sub.set_facecolor(AMBER)
    sub.bar(range(4), sizes, color=[GOLD, NAVY, NAVY, NAVY], width=0.6)
    for i, v in enumerate(sizes):
        sub.text(i, v + 0.3, str(v), ha='center', va='bottom', fontsize=FS,
                 color=INK)
    sub.set_ylim(0, 17.5)
    sub.set_yticks([0, 6, 12])
    sub.set_xticks(range(4))
    sub.set_xticklabels([r'$c^*$', '', '', ''])
    axes_style(sub)
    ax.text(xs[2] + widths[2] / 2, 0.105,
            'any proper 4-total coloring', transform=t, fontsize=FS,
            color=INK, va='center', ha='center')

    # Panel 4: the boundary
    panel(ax, xs[3], widths[3], '4  Not claimed', PANEL)
    rows = [(r'$\chi^{\prime\prime}\leq\Delta+2$', INK), ('for all graphs;', INK),
            (r'$D+1$ colors for', INK), (r'$|M|\geq 2$, $D\geq 6$', INK),
            ('Unsettled', MUTED)]
    for i, (s, c) in enumerate(rows):
        ax.text(xs[3] + 0.010, 0.715 - 0.142 * i, s, transform=t, fontsize=FS,
                color=c, va='center',
                fontstyle='italic' if s == 'Unsettled' else 'normal')

    fig.savefig(HERE / 'hero_graphic.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero_graphic.png %.3f in x %.3f in at 300 DPI (aspect %.3f)'
        % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % FS,
        'chi_f(M_2k), k = 2..16: %s'
        % ' '.join('%d:%s' % (k, v) for k, v in zip(ks, vals)),
        'G_3^* forced class sizes: %s' % sizes,
    ]
    (HERE / 'hero_graphic.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
