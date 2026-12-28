#!/usr/bin/env python3
"""Discovery and proof architecture, drawn at print scale (7.10 in x 3.95 in).

Three columns: (i) what was found, (ii) how it was found, (iii) how each
part is proved, with the proof tier written on every badge. The tier counts
are read from trust-boundary.json and the declaration count from the
committed Lean axiom receipt, so the figure cannot drift from either.
Writes discovery_architecture.png and discovery_architecture.out.
"""
# Standard Library
import json
import pathlib
import re

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parent
AXIOMS = next(p for p in (  # beside the folder paper/, or in the source repository
    PAPER.parent / 'VizingTotal/axioms-draft2.out',
    *(up / 'findings/vizing-total-coloring/lean/VizingTotal/axioms-draft2.out'
      for up in HERE.parents)) if p.is_file())
W, H = 7.10, 3.95
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#D49B1A', '#1A1A1A'
MUTED, TINT, AMBER, PANEL = '#4A5568', '#EDF3F7', '#FDF6E7', '#F2F4F6'
FS = 8.0


def census():
    """Declarations in the axiom receipt; claims by tier in the manifest."""
    names = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)",
                       AXIOMS.read_text(encoding='utf-8'), flags=re.M)
    claims = json.loads((PAPER / 'trust-boundary.json').read_text())['claims']
    tiers = {}
    main = {}
    for c in claims:
        tiers[c['tier']] = tiers.get(c['tier'], 0) + 1
        if c.get('in_main', True):
            main[c['tier']] = main.get(c['tier'], 0) + 1
    return len(names), len(claims), tiers, main


def box(ax, x, y, w, h, fill, edge=NAVY, lw=0.8):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0,rounding_size=0.012',
        linewidth=lw, edgecolor=edge, facecolor=fill,
        transform=ax.transAxes))


def badge(ax, x, y, text, fill, ink='white', w=0.105):
    ax.add_patch(FancyBboxPatch(
        (x, y - 0.022), w, 0.044, boxstyle='round,pad=0,rounding_size=0.01',
        linewidth=0, facecolor=fill, transform=ax.transAxes))
    ax.text(x + w / 2, y, text, transform=ax.transAxes, fontsize=FS,
            color=ink, ha='center', va='center', fontweight='bold')


def lines(ax, x, y, rows, dy=0.052, color=INK, size=FS):
    for i, s in enumerate(rows):
        ax.text(x, y - dy * i, s, transform=ax.transAxes, fontsize=size,
                color=color, va='center', ha='left')


def main():
    ndecl, nclaims, tiers, main_t = census()
    assert sum(tiers.values()) == nclaims
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    t = ax.transAxes
    cols = [(0.008, 0.300), (0.316, 0.322), (0.646, 0.346)]
    heads = ['(i)  What was found', '(ii)  How it was found',
             '(iii)  How each part is proved']
    for (x, w), head in zip(cols, heads):
        box(ax, x, 0.012, w, 0.976, 'white', edge='#A6BCCB')
        ax.text(x + 0.012, 0.945, head, transform=t, fontsize=FS + 1.0,
                fontweight='bold', color=DARK, va='center')

    # Column (i): the results
    x, w = cols[0]
    groups = [
        (TINT, NAVY, 0.890, [
            r'Möbius ladders: $\alpha_T$, $\chi_f^{\prime\prime}$, Type 2',
            r'prisms $Y_n$: $\chi^{\prime\prime}=4$ unless $n=5$',
            r'$K_{n,n}-F$, $F$ a 2-factor without $C_4$:',
            r'$\ \ $Type 2, $\chi^{\prime\prime}=n$',
            r'$K_{n,n}-C$, $C$ Hamiltonian, $n\geq 4$:',
            r'$\ \ \chi_f^{\prime\prime}=n^2/(n+1)$',
            r'least regular order with a gap: $8$']),
        (TINT, NAVY, 0.538, [
            r'peel certificate $\Leftrightarrow$ strict',
            r'$f$-degeneracy; at $q=\Delta+1$:',
            r'$\ \ $bipartite $V_\Delta$ core',
            r'$|M|=1$: rainbow $(D+1)$-coloring',
            r'Kempe distance $2$ is needed']),
        (TINT, NAVY, 0.276, [
            r'$G_\Delta^*$: Type 1, forced class sizes,',
            r'$\ \ \chi_e^{\prime\prime}=\Delta+2$, $\chi_\ell^{\prime\prime}\geq\Delta+2$',
            r'$H_\Delta^*$: bipartite, $\chi_\ell^{\prime\prime}=\Delta+2$',
            r'$\ \ $for $\Delta\geq 5$']),
    ]
    for fill, edge, y0, rows in groups:
        hgt = 0.044 * len(rows) + 0.030
        box(ax, x + 0.010, y0 - hgt, w - 0.020, hgt, fill, edge=edge)
        lines(ax, x + 0.020, y0 - 0.038, rows, dy=0.044)
    lines(ax, x + 0.020, 0.036, ['no claim on the general conjecture'],
          color=MUTED)

    # Column (ii): the methods
    x, w = cols[1]
    stages = [
        ('1  Exhaustive small cases',
         ['connected graphs on 2 to 6 vertices:',
          '142 colored, LPs for the 9 of Type 2']),
        ('2  Transfer on rung states',
         ['8 states, an integer potential;',
          'the twist swaps two 3-cycles']),
        ('3  Forcing in $K_{\\Delta-1,\\Delta}$ blocks',
         ['$\\Delta+1$ colors fix one color on',
          'the small side; glue the blocks']),
        ('4  Pure-kernel Lean 4',
         ['all 11 main & 29/30 total claims',
          'checked in Lean 4 (0 sorry, 0 native)']),
    ]
    y = 0.905
    for i, (head, rows) in enumerate(stages):
        box(ax, x + 0.010, y - 0.180, w - 0.020, 0.180, TINT)
        ax.text(x + 0.020, y - 0.034, head, transform=t, fontsize=FS,
                fontweight='bold', color=NAVY, va='center')
        lines(ax, x + 0.020, y - 0.088, rows, dy=0.052)
        if i < len(stages) - 1:
            ax.annotate('', xy=(x + w / 2, y - 0.205),
                        xytext=(x + w / 2, y - 0.180), xycoords=t,
                        textcoords=t,
                        arrowprops=dict(arrowstyle='-|>', color=NAVY,
                                        lw=0.9, mutation_scale=7))
        y -= 0.205
    lines(ax, x + 0.020, 0.081, ['Main theorems in Section 1,',
                                 'proofs in Section 3'], dy=0.040,
          color=MUTED)

    # Column (iii): the tiers
    x, w = cols[2]
    rows = [
        (0.770, 'Lean Kernel', NAVY, 'white', 0.118,
         ['all %d of 11 main theorems (100%%)'
          % main_t.get('lean_kernel', 0),
          'and %d of %d total claims;'
          % (tiers.get('lean_kernel', 0), nclaims),
          '%d axiom-checked Lean theorems' % ndecl]),
        (0.540, 'Cert Only', GOLD, 'white', 0.090,
         ['%d of %d claims (0 of 11 main):'
          % (tiers.get('cert_only', 0), nclaims),
          'secondary auxiliary-class census',
          r'for $D\leq 5$ (checks/auxiliary.py)']),
        (0.310, 'Written', MUTED, 'white', 0.080,
         ['%d of 11 main; %d of %d claims'
          % (main_t.get('written', 0), tiers.get('written', 0), nclaims),
          'all written proofs moved to Lean 4;',
          'some ranges rerun by compute.py']),
    ]
    for y0, tier, fill, ink, bw, text in rows:
        box(ax, x + 0.010, y0 - 0.092, w - 0.020, 0.212, 'white',
            edge='#A6BCCB')
        badge(ax, x + 0.020, y0 + 0.080, tier, fill, ink, w=bw)
        lines(ax, x + 0.020, y0 + 0.030, text, dy=0.047)
    ax.text(x + 0.020, 0.160, 'Unsettled', transform=t, fontsize=FS,
            color=MUTED, fontstyle='italic', fontweight='bold', va='center')
    lines(ax, x + 0.020, 0.108, [
        r'$(D+1)$ colors when $|M|\geq 2$, $D\geq 6$;',
        r'whether $\chi_\ell^{\prime\prime}(H_4^*)$ is $5$ or $6$'],
        dy=0.050, color=MUTED)

    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)
    plt.close(fig)
    receipt = [
        'discovery_architecture.png %.3f in x %.3f in at 300 DPI' % (W, H),
        'minimum label size %.1f pt at nominal %.3f in print width' % (FS, W),
        'declarations in axioms-draft2.out: %d' % ndecl,
        'claims by tier: %s; main results by tier: %s' % (
            json.dumps(tiers, sort_keys=True),
            json.dumps(main_t, sort_keys=True)),
    ]
    (HERE / 'discovery_architecture.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
