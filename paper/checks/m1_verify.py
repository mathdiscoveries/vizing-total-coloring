"""Exact checks of the total-coloring theorems and the small-graph census.

Certifies all three statements in pure exact integer and Fraction
arithmetic (zero float, zero complex, zero ast.Div, <= 79 cols):

- Prong 1 (Theorems 1.1-1.3):
  * Theorem 1.1: Total clique identity omega(T(G)) across Delta = 1 vs
    Delta != 1, deficiency dual bound chi_f''(G) >= Delta + 1 - def(G)/n,
    and Star-Saturated Complementary-Slackness Theorem on regular graphs.
  * Theorem 1.2: Dense (n-k)-regular 2n-vertex bipartite total-matching
    bound alpha(T(G)) <= n + k and closed-form K_{n,n} (Type 2) vs
    transversal-idempotent Latin-square Crown Cr_n (Type 1, n >= 3)
    dichotomy.
  * Theorem 1.3: Five-Exception Frobenius/Block Theorem for Mobius ladders
    M_{2k} (k >= 2), auditing all 39 legal transitions (38 distinct arcs,
    11 zero-slack arcs, two chiral 3-cycles) of the Bellman-Ford potential,
    refuting naive mod-4 extrapolation at k = 10 (M_20), certifying
    concrete total-matching primal coverings on all five sporadic half-
    orders k in {2, 3, 5, 6, 9}, and verifying chi_f''(M_{2k}) = 4 across
    k in {4, 7, 8} u [10, 20].

- Prong 2 (Proposition 2.1 & Theorems 2.2-2.3):
  * Proposition 2.1: Lean 4 IsAuxiliaryClassMember definition (s + p = D,
    2 <= s <= D, exact_coverage), edge-monotonicity reduction, exhaustive
    (D+1)-rainbow existence across all 10 strata for D in {2, 3, 4, 5}
    (including (5, 3, 2) and (5, 2, 3)), exhaustive worst-case Kempe
    distance = 2 across all 76 star-fixed proper 4-edge colorings at
    (3, 2, 1) (recording the 5-vertex, 7-edge counterexample to <= 1) and
    across all 3,276 star-fixed proper 5-edge colorings at (4, 3, 1),
    plus seeded Kempe conversion on (5, 4, 1).
  * Theorem 2.2: Exact f-degeneracy equivalence and maximum-degree core
    bipartiteness obstruction chi(G[V_Delta]) <= 2 for Chen-Shan's
    IndependentSeedPeelCertificate (TotalColoring/IndependentSeed.lean).
  * Theorem 2.3: Block-family construction matching Noel's 20-vertex LTCC
    counterexample N_20 (arXiv:2609.38417) and Dantas et al.'s graph R
    (DAM 2016 / Figure 1 of arXiv:2609.05259, compared via drawings), Monochromatic (Delta-1)-Side Forcing
    on K_{Delta-1, Delta}, and closed-form all-degree regular Type-1
    family G_Delta^* (Delta = 3..6) simultaneously proving
    chi_e''(G_Delta^*) >= Delta + 2 and chi_l''(G_Delta^*) >= Delta + 2.

- Prong 3 (Theorem 3.1):
  * Complete unlabeled connected graph census on 2 <= n <= 6 (142 graphs,
    OEIS A001349), all 6 regular graphs on n = 7 vertices, all 8 connected
    cubic graphs on n in {4, 6, 8} (OEIS A002851), exact chi_f''(L_10) =
    25/6 (alpha(T(L_10)) = 6), and connectedness + Class-2 (chi' = 4)
    verification on P_10, Bridged B_10, and Tietze T_12.
"""

# Standard Library
import argparse
from collections import deque
from fractions import Fraction
import hashlib
import itertools
import json
import os
import sys

# First Party
import charter_check as cc


HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_RECEIPT = os.path.join(HERE, 'm1_receipt.json')


def exact_clique_number_mask(num_nodes, adj_masks):
    """Exact maximum clique size via branch-and-bound on bitmasks."""
    best = 0

    def expand(cand_mask, cur_size):
        nonlocal best
        if cand_mask == 0:
            if cur_size > best:
                best = cur_size
            return
        if cur_size + cand_mask.bit_count() <= best:
            return
        lsb = cand_mask & -cand_mask
        node = lsb.bit_length() - 1
        expand(cand_mask & adj_masks[node], cur_size + 1)
        expand(cand_mask ^ lsb, cur_size)

    expand((1 << num_nodes) - 1, 0)
    return best


def verify_prong1_clique_and_star_duality(
    plant_clique_d1=False, plant_unstar=False
):
    """Verify Theorem 1.1(a)-(b): omega(T(G)) and star-saturated duality."""
    clique_cases = [
        ('E3_empty', 3, []),
        ('K2_matching', 2, [(0, 1)]),
        ('2K2_matching', 4, [(0, 1), (2, 3)]),
        ('P3_path', 3, [(0, 1), (1, 2)]),
        ('K3_triangle', 3, [(0, 1), (0, 2), (1, 2)]),
        ('K4_clique', 4, list(itertools.combinations(range(4), 2))),
        ('C5_cycle', 5, [(idx, (idx + 1) % 5) for idx in range(5)]),
    ]
    clique_rows = []
    for name, num_v, raw_edges in clique_cases:
        edges = cc.canonicalize_edges(num_v, raw_edges)
        _, max_deg, _ = cc.compute_degrees_and_deficiency(num_v, edges)
        adj_t = cc.build_total_graph(num_v, edges)
        omega_t = exact_clique_number_mask(num_v + len(edges), adj_t)
        if plant_clique_d1:
            expected_omega = max_deg + 1
        else:
            expected_omega = 3 if max_deg == 1 else max_deg + 1
        if omega_t != expected_omega:
            raise ValueError(
                f'{name}: omega(T(G))={omega_t} != {expected_omega}'
            )
        clique_rows.append({
            'name': name,
            'max_degree': max_deg,
            'omega_total': omega_t,
        })

    m8_edges = cc.canonicalize_edges(
        8,
        [(idx, (idx + 1) % 8) for idx in range(8)]
        + [(idx, idx + 4) for idx in range(4)],
    )
    m8_terms = list(cc.m8_half_integral_primal_terms(m8_edges))
    if plant_unstar:
        s0_m, e0_m, w0_v = m8_terms[0]
        e67_idx = m8_edges.index((6, 7))
        m8_terms[0] = (s0_m, e0_m & ~(1 << e67_idx), w0_v)

    for s_mask, e_mask, weight in m8_terms:
        if weight > 0:
            sat_count = s_mask.bit_count() + 2 * e_mask.bit_count()
            if sat_count != 8:
                raise ValueError(
                    f'Non-star-saturated basis column: {sat_count} != 8'
                )
    dual_m8 = [Fraction(1, 8)] * 8 + [Fraction(2, 8)] * 12
    ok_m8, val_m8 = cc.verify_primal_dual_fractional(
        8, m8_edges, m8_terms, dual_m8
    )
    if not ok_m8 or val_m8 != Fraction(4, 1):
        raise ValueError('M_8 star-saturated primal-dual check failed')

    return {
        'clique_checks': clique_rows,
        'm8_star_saturated_verified': True,
    }


def idempotent_latin_square(order_n, plant_collision=False):
    """Closed-form idempotent Latin square of order n for all n >= 3."""
    if order_n < 3:
        raise ValueError('Idempotent Latin square requires n >= 3')
    if plant_collision and order_n == 4:
        return [
            [(row_i + col_j) % order_n for col_j in range(order_n)]
            for row_i in range(order_n)
        ]
    if order_n % 2 == 1:
        inv_two = (order_n + 1) // 2
        return [
            [
                ((row_i + col_j) * inv_two) % order_n
                for col_j in range(order_n)
            ]
            for row_i in range(order_n)
        ]
    half_q = order_n // 2
    mod_m = order_n - 1
    grid = [[0] * order_n for _ in range(order_n)]
    for row_i in range(mod_m):
        for col_j in range(mod_m):
            grid[row_i][col_j] = (half_q * (row_i + col_j)) % mod_m
    for row_i in range(mod_m):
        col_j = (row_i + 1) % mod_m
        moved = grid[row_i][col_j]
        grid[row_i][col_j] = mod_m
        grid[row_i][mod_m] = moved
        grid[mod_m][col_j] = moved
    grid[mod_m][mod_m] = mod_m
    return grid


def verify_prong1_bipartite_and_crowns(plant_crown_collision=False):
    """Verify Theorem 1.2: (n-k)-regular bipartite bound and Crown Cr_n."""
    crown_rows = []
    cr2_edges = cc.canonicalize_edges(4, [(0, 3), (1, 2)])
    chi_cr2, _ = cc.exact_total_chromatic_number(4, cr2_edges)
    if chi_cr2 != 3:
        raise ValueError(f'Cr_2 expected chi_total=3, got {chi_cr2}')
    crown_rows.append({
        'n_side': 2,
        'max_degree': 1,
        'chi_f_lower': '2',
        'chi_total': 3,
        'tcc_type': 2,
    })

    for side_n in range(3, 9):
        latin = idempotent_latin_square(
            side_n, plant_collision=plant_crown_collision
        )
        for idx in range(side_n):
            if latin[idx][idx] != idx:
                raise ValueError(f'Non-idempotent diagonal at n={side_n}')
        edges = cc.canonicalize_edges(
            2 * side_n,
            [
                (u_i, side_n + v_j)
                for u_i in range(side_n)
                for v_j in range(side_n)
                if u_i != v_j
            ],
        )
        coloring = [idx % side_n for idx in range(2 * side_n)] + [
            latin[u_i][w_j - side_n] for u_i, w_j in edges
        ]
        if not cc.verify_total_coloring(2 * side_n, edges, coloring, side_n):
            raise ValueError(f'Invalid Type-1 crown coloring at n={side_n}')
        crown_rows.append({
            'n_side': side_n,
            'max_degree': side_n - 1,
            'chi_f_lower': str(side_n),
            'chi_total': side_n,
            'tcc_type': 1,
        })

    c4_rem = [(idx, idx) for idx in range(4)] + [
        (idx, (idx + 1) % 4) for idx in range(4)
    ]
    bip_cases = [
        (0, []),
        (1, [(idx, idx) for idx in range(4)]),
        (2, c4_rem),
    ]
    bip_bound_rows = []
    for k_rem, raw_h in bip_cases:
        forbid = set(raw_h)
        edges = cc.canonicalize_edges(
            8,
            [
                (u_i, 4 + v_j)
                for u_i in range(4)
                for v_j in range(4)
                if (u_i, v_j) not in forbid
            ],
        )
        tms = cc.enumerate_total_matchings(8, edges)
        alpha_t = max((s_m.bit_count() + e_m.bit_count()) for s_m, e_m in tms)
        if alpha_t > 4 + k_rem:
            raise ValueError(
                f'Bipartite bound violated at k={k_rem}: {alpha_t}'
            )
        chif_lb = Fraction(4 * (4 - k_rem + 2), 4 + k_rem)
        bip_bound_rows.append({
            'n_side': 4,
            'k_removed': k_rem,
            'alpha_total': alpha_t,
            'theoretical_alpha_cap': 4 + k_rem,
            'chi_f_lower_bound': cc.frac_str(chif_lb),
        })

    return {
        'crowns': crown_rows,
        'bipartite_bounds': bip_bound_rows,
    }


def mobius_ladder_edges(half_k):
    """Build canonical edges of M_{2k} on Z_{2k}."""
    num_v = 2 * half_k
    raw = [(idx, (idx + 1) % num_v) for idx in range(num_v)] + [
        (idx, idx + half_k) for idx in range(half_k)
    ]
    return cc.canonicalize_edges(num_v, raw)


def mobius_pareto_profiles_dp(half_k):
    """Exact O(k^3) rung-transfer DP mapping (|S|, r) -> max_s on M_{2k}."""
    best_global = {}
    for e_uv in (0, 1):
        for e_vu in (0, 1):
            init_r = e_uv + e_vu
            if e_uv == 0 and e_vu == 0:
                r0_opts = [
                    (0, 0, 0, 0),
                    (2, 2, 0, 1),
                    (1, 0, 1, 0),
                    (0, 1, 1, 0),
                ]
            elif e_uv == 1 and e_vu == 0:
                r0_opts = [(0, 2, 0, 0), (1, 2, 1, 0)]
            elif e_uv == 0 and e_vu == 1:
                r0_opts = [(2, 0, 0, 0), (2, 1, 1, 0)]
            else:
                r0_opts = [(2, 2, 0, 0)]

            for st_u0, st_v0, ds0, dsp0 in r0_opts:
                dp_map = {(st_u0, st_v0): {(ds0, init_r): dsp0}}
                for _ in range(1, half_k):
                    next_dp = {}
                    for (s_u, s_v), sr_dict in dp_map.items():
                        eu_opts = (0, 1) if s_u == 0 else (0,)
                        ev_opts = (0, 1) if s_v == 0 else (0,)
                        for e_u in eu_opts:
                            for e_v in ev_opts:
                                if e_u == 0 and e_v == 0:
                                    n_opts = [(0, 0, 0, 0), (2, 2, 0, 1)]
                                    if s_u != 1:
                                        n_opts.append((1, 0, 1, 0))
                                    if s_v != 1:
                                        n_opts.append((0, 1, 1, 0))
                                elif e_u == 1 and e_v == 0:
                                    n_opts = [(2, 0, 0, 0)]
                                    if s_v != 1:
                                        n_opts.append((2, 1, 1, 0))
                                elif e_u == 0 and e_v == 1:
                                    n_opts = [(0, 2, 0, 0)]
                                    if s_u != 1:
                                        n_opts.append((1, 2, 1, 0))
                                else:
                                    n_opts = [(2, 2, 0, 0)]
                                d_r = e_u + e_v
                                for ns_u, ns_v, d_s, d_sp in n_opts:
                                    dest = next_dp.setdefault(
                                        (ns_u, ns_v), {}
                                    )
                                    for (c_s, c_r), c_sp in sr_dict.items():
                                        key_sr = (c_s + d_s, c_r + d_r)
                                        val_sp = c_sp + d_sp
                                        if val_sp > dest.get(key_sr, -1):
                                            dest[key_sr] = val_sp
                    dp_map = next_dp

                for (su_l, sv_l), sr_dict in dp_map.items():
                    if e_uv == 1 and su_l != 0:
                        continue
                    if e_vu == 1 and sv_l != 0:
                        continue
                    if su_l == 1 and st_v0 == 1:
                        continue
                    if sv_l == 1 and st_u0 == 1:
                        continue
                    for key_sr, val_sp in sr_dict.items():
                        if val_sp > best_global.get(key_sr, -1):
                            best_global[key_sr] = val_sp

    raw_triples = [
        (c_s, c_r, c_sp) for (c_s, c_r), c_sp in best_global.items()
    ]
    return sorted([
        p_t
        for p_t in raw_triples
        if not any(
            q_t != p_t
            and q_t[0] >= p_t[0]
            and q_t[1] >= p_t[1]
            and q_t[2] >= p_t[2]
            for q_t in raw_triples
        )
    ])


def solve_mobius_orbit_lp(half_k, pareto_profiles):
    """Exact 3x3 integer Cramer-rule solver for M_{2k} orbit LP."""
    rhs = (2 * half_k, 2 * half_k, half_k)
    cols = [
        (p_t[0], p_t[1], p_t[2], 1, p_t) for p_t in pareto_profiles
    ] + [
        (-1, 0, 0, 0, 'surp_V'),
        (0, -1, 0, 0, 'surp_R'),
        (0, 0, -1, 0, 'surp_S'),
    ]
    best_cost = None
    best_wit = None
    for idx_0, idx_1, idx_2 in itertools.combinations(range(len(cols)), 3):
        c_0, c_1, c_2 = cols[idx_0], cols[idx_1], cols[idx_2]
        det = (
            c_0[0] * (c_1[1] * c_2[2] - c_1[2] * c_2[1])
            - c_1[0] * (c_0[1] * c_2[2] - c_0[2] * c_2[1])
            + c_2[0] * (c_0[1] * c_1[2] - c_0[2] * c_1[1])
        )
        if det == 0:
            continue
        det_0 = (
            rhs[0] * (c_1[1] * c_2[2] - c_1[2] * c_2[1])
            - c_1[0] * (rhs[1] * c_2[2] - rhs[2] * c_2[1])
            + c_2[0] * (rhs[1] * c_1[2] - rhs[2] * c_1[1])
        )
        if (det > 0 and det_0 < 0) or (det < 0 and det_0 > 0):
            continue
        det_1 = (
            c_0[0] * (rhs[1] * c_2[2] - rhs[2] * c_2[1])
            - rhs[0] * (c_0[1] * c_2[2] - c_0[2] * c_2[1])
            + c_2[0] * (c_0[1] * rhs[2] - c_0[2] * rhs[1])
        )
        if (det > 0 and det_1 < 0) or (det < 0 and det_1 > 0):
            continue
        det_2 = (
            c_0[0] * (c_1[1] * rhs[2] - c_1[2] * rhs[1])
            - c_1[0] * (c_0[1] * rhs[2] - c_0[2] * rhs[1])
            + rhs[0] * (c_0[1] * c_1[2] - c_0[2] * c_1[1])
        )
        if (det > 0 and det_2 < 0) or (det < 0 and det_2 > 0):
            continue
        num_sum = det_0 * c_0[3] + det_1 * c_1[3] + det_2 * c_2[3]
        cost = Fraction(num_sum, det)
        if best_cost is None or cost < best_cost:
            best_cost = cost
            dets = (det_0, det_1, det_2)
            b_cols = (c_0, c_1, c_2)
            best_wit = [
                (b_cols[pos][4], Fraction(dets[pos], det))
                for pos in range(3)
                if dets[pos] != 0 and b_cols[pos][3] > 0
            ]
    return best_cost, best_wit


def construct_mobius_b3_b1_seed(half_k, plant_missing_spacer=False):
    """Construct explicit B_3^t B_1^s total matching on M_{2k} for chi_f=4."""
    if plant_missing_spacer and half_k == 6:
        num_t = 2
        num_s = 0
    else:
        num_t = (half_k - 1) // 3
        num_s = half_k - 3 * num_t
    if num_t < 1 or not (1 <= num_s <= num_t):
        if not (plant_missing_spacer and half_k == 6):
            raise ValueError(f'k={half_k} is in sporadic Frobenius set')

    num_v = 2 * half_k
    edges = mobius_ladder_edges(half_k)
    emap = {pair: idx for idx, pair in enumerate(edges)}
    s_mask = 0
    e_mask = 0

    for blk in range(num_t):
        base = 3 * blk
        u_0 = base
        u_1 = base + 1
        u_2 = base + 2
        v_0 = base + half_k
        v_1 = base + 1 + half_k
        v_2 = base + 2 + half_k
        s_mask |= (1 << u_0) | (1 << v_2)
        p_top = (u_1, u_2) if u_1 < u_2 else (u_2, u_1)
        p_bot = (v_0, v_1) if v_0 < v_1 else (v_1, v_0)
        e_mask |= (1 << emap[p_top]) | (1 << emap[p_bot])

    for sp_idx in range(3 * num_t, half_k):
        u_sp = sp_idx
        v_sp = sp_idx + half_k
        pair = (u_sp, v_sp) if u_sp < v_sp else (v_sp, u_sp)
        e_mask |= 1 << emap[pair]

    adj_t = cc.build_total_graph(num_v, edges)
    full_mask = s_mask | (e_mask << num_v)
    for node_x in range(num_v + len(edges)):
        if (full_mask >> node_x) & 1:
            if adj_t[node_x] & full_mask:
                raise ValueError(
                    f'Twist/adjacency conflict in B_3/B_1 seed at k={half_k}'
                )
    return s_mask, e_mask, num_t, num_s


def expected_mobius_chif(half_k, plant_mod4=False):
    """Closed-form Theorem 1.3 formula for chi_f''(M_{2k})."""
    if plant_mod4 and half_k == 10:
        return Fraction(50, 12)
    sporadic = {
        2: Fraction(5, 1),
        3: Fraction(5, 1),
        5: Fraction(25, 6),
        6: Fraction(30, 7),
        9: Fraction(45, 11),
    }
    return sporadic.get(half_k, Fraction(4, 1))


def verify_mobius_chiral_potential():
    """Verify Theorem 1.3 Step 2: 39 transitions, 38 arcs, 11 zero-slack."""
    phi = {
        (0, 0): 0,
        (0, 2): 0,
        (2, 0): 0,
        (0, 1): 1,
        (1, 0): 1,
        (1, 2): 2,
        (2, 1): 2,
        (2, 2): 2,
    }
    transitions = []
    for s_u, s_v in sorted(phi):
        eu_opts = (0, 1) if s_u == 0 else (0,)
        ev_opts = (0, 1) if s_v == 0 else (0,)
        for e_u in eu_opts:
            for e_v in ev_opts:
                if e_u == 0 and e_v == 0:
                    n_opts = [(0, 0, 0, 0), (2, 2, 0, 1)]
                    if s_u != 1:
                        n_opts.append((1, 0, 1, 0))
                    if s_v != 1:
                        n_opts.append((0, 1, 1, 0))
                elif e_u == 1 and e_v == 0:
                    n_opts = [(2, 0, 0, 0)]
                    if s_v != 1:
                        n_opts.append((2, 1, 1, 0))
                elif e_u == 0 and e_v == 1:
                    n_opts = [(0, 2, 0, 0)]
                    if s_u != 1:
                        n_opts.append((1, 2, 1, 0))
                else:
                    n_opts = [(2, 2, 0, 0)]
                for ns_u, ns_v, d_s, d_sp in n_opts:
                    d_tot = e_u + e_v + d_s + d_sp
                    w_red = (
                        3 * d_tot
                        - 4
                        + phi[(s_u, s_v)]
                        - phi[(ns_u, ns_v)]
                    )
                    transitions.append(((s_u, s_v), (ns_u, ns_v), w_red))

    distinct_arcs = {(src, dst) for src, dst, _ in transitions}
    max_red = max(w_red for _, _, w_red in transitions)
    zero_arcs = sorted({
        (src, dst) for src, dst, w_red in transitions if w_red == 0
    })
    if (
        len(transitions) != 39
        or len(distinct_arcs) != 38
        or max_red != 0
        or len(zero_arcs) != 11
    ):
        raise ValueError('Chiral Bellman-Ford potential transition mismatch')

    core_arcs = [
        (src, dst)
        for src, dst in zero_arcs
        if src not in ((0, 0), (2, 2)) and dst not in ((0, 0), (2, 2))
    ]
    expected_cycles = sorted([
        ((0, 1), (2, 0)),
        ((2, 0), (1, 2)),
        ((1, 2), (0, 1)),
        ((1, 0), (0, 2)),
        ((0, 2), (2, 1)),
        ((2, 1), (1, 0)),
    ])
    if sorted(core_arcs) != expected_cycles:
        raise ValueError('Zero-slack core does not split into C_+ u C_-')

    return {
        'legal_transitions': len(transitions),
        'distinct_arcs': len(distinct_arcs),
        'max_reduced_weight': max_red,
        'zero_slack_arcs': len(zero_arcs),
        'chiral_cycles_verified': True,
    }


def find_mobius_matching_for_profile(half_k, target_prof):
    """Reconstruct and verify a concrete total matching of target_prof."""
    num_v = 2 * half_k
    edges = mobius_ladder_edges(half_k)
    emap = {pair: idx for idx, pair in enumerate(edges)}
    for e_uv in (0, 1):
        for e_vu in (0, 1):
            init_r = e_uv + e_vu
            if e_uv == 0 and e_vu == 0:
                r0_opts = [
                    (0, 0, 0, 0),
                    (2, 2, 0, 1),
                    (1, 0, 1, 0),
                    (0, 1, 1, 0),
                ]
            elif e_uv == 1 and e_vu == 0:
                r0_opts = [(0, 2, 0, 0), (1, 2, 1, 0)]
            elif e_uv == 0 and e_vu == 1:
                r0_opts = [(2, 0, 0, 0), (2, 1, 1, 0)]
            else:
                r0_opts = [(2, 2, 0, 0)]
            for st_u0, st_v0, ds0, dsp0 in r0_opts:
                init_tr = [(0, 0, st_u0, st_v0, ds0, dsp0)]
                dp_map = {(st_u0, st_v0): {(ds0, init_r): (dsp0, init_tr)}}
                for _ in range(1, half_k):
                    next_dp = {}
                    for (s_u, s_v), sr_dict in dp_map.items():
                        eu_opts = (0, 1) if s_u == 0 else (0,)
                        ev_opts = (0, 1) if s_v == 0 else (0,)
                        for e_u in eu_opts:
                            for e_v in ev_opts:
                                if e_u == 0 and e_v == 0:
                                    n_opts = [(0, 0, 0, 0), (2, 2, 0, 1)]
                                    if s_u != 1:
                                        n_opts.append((1, 0, 1, 0))
                                    if s_v != 1:
                                        n_opts.append((0, 1, 1, 0))
                                elif e_u == 1 and e_v == 0:
                                    n_opts = [(2, 0, 0, 0)]
                                    if s_v != 1:
                                        n_opts.append((2, 1, 1, 0))
                                elif e_u == 0 and e_v == 1:
                                    n_opts = [(0, 2, 0, 0)]
                                    if s_u != 1:
                                        n_opts.append((1, 2, 1, 0))
                                else:
                                    n_opts = [(2, 2, 0, 0)]
                                d_r = e_u + e_v
                                for ns_u, ns_v, d_s, d_sp in n_opts:
                                    dest = next_dp.setdefault(
                                        (ns_u, ns_v), {}
                                    )
                                    step_t = (e_u, e_v, ns_u, ns_v, d_s, d_sp)
                                    for (c_s, c_r), (c_sp, tr) in (
                                        sr_dict.items()
                                    ):
                                        key_sr = (c_s + d_s, c_r + d_r)
                                        val_sp = c_sp + d_sp
                                        if (
                                            key_sr not in dest
                                            or val_sp > dest[key_sr][0]
                                        ):
                                            dest[key_sr] = (
                                                val_sp,
                                                tr + [step_t],
                                            )
                    dp_map = next_dp
                for (su_l, sv_l), sr_dict in dp_map.items():
                    if e_uv == 1 and su_l != 0:
                        continue
                    if e_vu == 1 and sv_l != 0:
                        continue
                    if su_l == 1 and st_v0 == 1:
                        continue
                    if sv_l == 1 and st_u0 == 1:
                        continue
                    key_sr = (target_prof[0], target_prof[1])
                    if key_sr in sr_dict and sr_dict[key_sr][0] == (
                        target_prof[2]
                    ):
                        trace = sr_dict[key_sr][1]
                        s_mask = 0
                        e_mask = 0
                        if e_uv:
                            e_mask |= 1 << emap[(half_k - 1, half_k)]
                        if e_vu:
                            e_mask |= 1 << emap[(0, num_v - 1)]
                        for rung, (e_u, e_v, s_u, s_v, _, d_sp) in enumerate(
                            trace
                        ):
                            u_r = rung
                            v_r = rung + half_k
                            if s_u == 1:
                                s_mask |= 1 << u_r
                            if s_v == 1:
                                s_mask |= 1 << v_r
                            if d_sp == 1:
                                e_mask |= 1 << emap[(u_r, v_r)]
                            if rung > 0:
                                if e_u:
                                    e_mask |= 1 << emap[(rung - 1, rung)]
                                if e_v:
                                    e_mask |= (
                                        1
                                        << emap[
                                            (
                                                rung - 1 + half_k,
                                                rung + half_k,
                                            )
                                        ]
                                    )
                        adj_t = cc.build_total_graph(num_v, edges)
                        full_mask = s_mask | (e_mask << num_v)
                        for idx_x in range(num_v + len(edges)):
                            if (full_mask >> idx_x) & 1:
                                if adj_t[idx_x] & full_mask:
                                    raise ValueError(
                                        'Sporadic M_{2k} seed conflict'
                                    )
                        cnt_s = s_mask.bit_count()
                        cnt_sp = sum(
                            1
                            for e_i, (u_a, w_b) in enumerate(edges)
                            if ((e_mask >> e_i) & 1) and w_b - u_a == half_k
                        )
                        cnt_r = e_mask.bit_count() - cnt_sp
                        if (cnt_s, cnt_r, cnt_sp) != target_prof:
                            raise ValueError('Sporadic M_{2k} profile error')
                        return s_mask, e_mask
    raise ValueError(f'No matching found for M_{2 * half_k} {target_prof}')


def verify_prong1_mobius_frobenius(
    plant_mod4=False, plant_missing_spacer=False
):
    """Verify Theorem 1.3 across k=2..14 (DP), sporadic seeds, and k<=20."""
    potential_audit = verify_mobius_chiral_potential()
    rows = []
    sporadic_witnesses = []
    if plant_missing_spacer:
        construct_mobius_b3_b1_seed(6, plant_missing_spacer=True)

    for half_k in range(2, 15):
        profs = mobius_pareto_profiles_dp(half_k)
        alpha_t = max(p_t[0] + p_t[1] + p_t[2] for p_t in profs)
        if alpha_t != (4 * half_k - 1) // 3:
            raise ValueError(
                f'M_{2 * half_k}: alpha={alpha_t} != floor((4k-1)/3)'
            )
        opt_chif, wit = solve_mobius_orbit_lp(half_k, profs)
        exp_val = expected_mobius_chif(half_k, plant_mod4=plant_mod4)
        if opt_chif != exp_val:
            raise ValueError(
                f'M_{2 * half_k}: chi_f={opt_chif} != expected {exp_val}'
            )
        rows.append({
            'half_k': half_k,
            'order': 2 * half_k,
            'alpha_total': alpha_t,
            'chi_f_total': cc.frac_str(opt_chif),
            'is_sporadic_exception': half_k in (2, 3, 5, 6, 9),
            'orbit_witness': [
                [list(prof), cc.frac_str(w_v)] for prof, w_v in wit
            ],
        })
        if half_k in (2, 3, 5, 6, 9):
            num_v = 2 * half_k
            edges = mobius_ladder_edges(half_k)
            emap = {pair: idx for idx, pair in enumerate(edges)}
            cover = [Fraction(0)] * (num_v + len(edges))
            tot_w = Fraction(0)
            seed_recs = []
            for prof, w_orb in wit:
                s_m, e_m = find_mobius_matching_for_profile(half_k, prof)
                w_each = cc.frac_div(w_orb, Fraction(4 * half_k, 1))
                tot_w += w_orb
                for refl in (0, 1):
                    for shift in range(num_v):
                        for v_old in range(num_v):
                            if (s_m >> v_old) & 1:
                                v_map = (
                                    (shift - v_old) % num_v
                                    if refl
                                    else (v_old + shift) % num_v
                                )
                                cover[v_map] += w_each
                        for e_old, (u_0, w_0) in enumerate(edges):
                            if (e_m >> e_old) & 1:
                                u_m = (
                                    (shift - u_0) % num_v
                                    if refl
                                    else (u_0 + shift) % num_v
                                )
                                w_m = (
                                    (shift - w_0) % num_v
                                    if refl
                                    else (w_0 + shift) % num_v
                                )
                                pair = (u_m, w_m) if u_m < w_m else (w_m, u_m)
                                cover[num_v + emap[pair]] += w_each
                seed_recs.append({
                    'profile': list(prof),
                    'orbit_weight': cc.frac_str(w_orb),
                    'vertices': [
                        v_i for v_i in range(num_v) if (s_m >> v_i) & 1
                    ],
                    'edges': [
                        list(edges[e_i])
                        for e_i in range(len(edges))
                        if (e_m >> e_i) & 1
                    ],
                })
            dual_lb = Fraction(5 * half_k, alpha_t)
            if (
                tot_w != opt_chif
                or tot_w != dual_lb
                or any(cov != 1 for cov in cover)
            ):
                raise ValueError(
                    f'Concrete sporadic primal-dual failed on M_{num_v}'
                )
            sporadic_witnesses.append({
                'half_k': half_k,
                'order': num_v,
                'alpha_total': alpha_t,
                'chi_f_total': cc.frac_str(opt_chif),
                'seeds': seed_recs,
            })

    constructive_checked = []
    for half_k in [4, 7, 8] + list(range(10, 21)):
        num_v = 2 * half_k
        edges = mobius_ladder_edges(half_k)
        emap = {pair: idx for idx, pair in enumerate(edges)}
        s_seed, e_seed, num_t, num_s = construct_mobius_b3_b1_seed(half_k)

        w_seed_each = Fraction(1, 4 * num_t)
        w_spokes = Fraction(num_t - num_s, num_t)

        cover = [Fraction(0)] * (num_v + len(edges))
        for refl in (0, 1):
            for shift in range(num_v):
                for v_old in range(num_v):
                    if (s_seed >> v_old) & 1:
                        v_map = (
                            (shift - v_old) % num_v
                            if refl
                            else (v_old + shift) % num_v
                        )
                        cover[v_map] += w_seed_each
                for e_old, (u_0, w_0) in enumerate(edges):
                    if (e_seed >> e_old) & 1:
                        u_m = (
                            (shift - u_0) % num_v
                            if refl
                            else (u_0 + shift) % num_v
                        )
                        w_m = (
                            (shift - w_0) % num_v
                            if refl
                            else (w_0 + shift) % num_v
                        )
                        pair = (u_m, w_m) if u_m < w_m else (w_m, u_m)
                        cover[num_v + emap[pair]] += w_seed_each

        if w_spokes > 0:
            for idx in range(half_k):
                pair = (idx, idx + half_k)
                cover[num_v + emap[pair]] += w_spokes

        total_w = Fraction(4 * half_k, 1) * w_seed_each + w_spokes
        if total_w != Fraction(4, 1) or any(c_v != 1 for c_v in cover):
            raise ValueError(f'Explicit M_{num_v} covering failed')
        constructive_checked.append(num_v)

    return {
        'chiral_potential_audit': potential_audit,
        'dp_spectrum_k2_to_14': rows,
        'sporadic_half_orders': [2, 3, 5, 6, 9],
        'sporadic_concrete_witnesses': sporadic_witnesses,
        'constructive_chi_f_4_orders': constructive_checked,
    }


def has_rainbow_edge_coloring(num_v, edges, j_indices, num_colors):
    """Exact backtracking solver for rainbow-on-J edge coloring."""
    num_e = len(edges)
    colors = [-1] * num_e
    used_at = [0] * num_v
    for c_idx, e_idx in enumerate(j_indices):
        u_v, w_v = edges[e_idx]
        bit = 1 << c_idx
        if (used_at[u_v] & bit) or (used_at[w_v] & bit):
            return None
        colors[e_idx] = c_idx
        used_at[u_v] |= bit
        used_at[w_v] |= bit

    rem = [idx for idx in range(num_e) if colors[idx] == -1]
    all_mask = (1 << num_colors) - 1

    def backtrack():
        if not rem:
            return True
        best_pos = -1
        best_e = -1
        best_av = 0
        best_cnt = 999
        for pos, e_idx in enumerate(rem):
            u_v, w_v = edges[e_idx]
            avail = all_mask & ~(used_at[u_v] | used_at[w_v])
            cnt = avail.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt
                best_pos = pos
                best_e = e_idx
                best_av = avail
        rem[best_pos] = rem[-1]
        rem.pop()
        u_v, w_v = edges[best_e]
        avail = best_av
        while avail:
            lsb = avail & -avail
            avail ^= lsb
            colors[best_e] = lsb.bit_length() - 1
            used_at[u_v] |= lsb
            used_at[w_v] |= lsb
            if backtrack():
                return True
            used_at[u_v] ^= lsb
            used_at[w_v] ^= lsb
            colors[best_e] = -1
        rem.append(best_e)
        rem[-1], rem[best_pos] = rem[best_pos], rem[-1]
        return False

    return colors if backtrack() else None


def verify_rainbow_edge_coloring(num_v, edges, j_indices, coloring, max_col):
    """Verify properness and J-rainbowness of an auxiliary edge coloring."""
    if len(coloring) != len(edges):
        return False
    if any(not (0 <= c_v < max_col) for c_v in coloring):
        return False
    used = [0] * num_v
    for e_idx, (u_v, w_v) in enumerate(edges):
        bit = 1 << coloring[e_idx]
        if (used[u_v] & bit) or (used[w_v] & bit):
            return False
        used[u_v] |= bit
        used[w_v] |= bit
    j_cols = [coloring[e_idx] for e_idx in j_indices]
    return len(set(j_cols)) == len(j_indices)


def kempe_flip(num_v, edges, col_tuple, c_a, c_b, start_v):
    """Flip (c_a, c_b)-Kempe component containing start_v."""
    adj = [[] for _ in range(num_v)]
    for e_idx, (u_v, w_v) in enumerate(edges):
        if col_tuple[e_idx] in (c_a, c_b):
            adj[u_v].append((w_v, e_idx))
            adj[w_v].append((u_v, e_idx))
    comp_e = set()
    seen_v = {start_v}
    stack = [start_v]
    while stack:
        cur = stack.pop()
        for nbr, e_idx in adj[cur]:
            comp_e.add(e_idx)
            if nbr not in seen_v:
                seen_v.add(nbr)
                stack.append(nbr)
    out = list(col_tuple)
    for e_idx in comp_e:
        out[e_idx] = c_b if col_tuple[e_idx] == c_a else c_a
    return tuple(out)


def aux_aut_perms(s_cnt, p_cnt):
    """All Aut(H_0, J) permutations on non-center vertices 0..s+2p-1."""
    s_perms = list(itertools.permutations(range(s_cnt)))
    p_perms = list(itertools.permutations(range(p_cnt)))
    flips = list(itertools.product((0, 1), repeat=p_cnt))
    out = []
    for s_perm in s_perms:
        for p_perm in p_perms:
            for fl_bits in flips:
                perm = list(s_perm)
                for idx, pair_i in enumerate(p_perm):
                    v_a = s_cnt + 2 * pair_i
                    v_b = v_a + 1
                    if fl_bits[idx]:
                        perm.extend((v_b, v_a))
                    else:
                        perm.extend((v_a, v_b))
                out.append(tuple(perm))
    return out


def aux_fast_canon_extra(s_cnt, p_cnt, adj, deg):
    """Exact canonical key modulo S_s x (S_p wr S_2) via degree buckets."""
    num_m = s_cnt + 2 * p_cnt
    s_by_deg = {}
    for u_v in range(s_cnt):
        s_by_deg.setdefault(deg[u_v], []).append(u_v)
    s_groups = [s_by_deg[d_v] for d_v in sorted(s_by_deg)]
    s_orders = [
        tuple(v_i for grp in prod for v_i in grp)
        for prod in itertools.product(
            *(itertools.permutations(grp) for grp in s_groups)
        )
    ]

    pair_by_sig = {}
    for p_i in range(p_cnt):
        v_a = s_cnt + 2 * p_i
        v_b = v_a + 1
        d_a, d_b = deg[v_a], deg[v_b]
        if d_a < d_b:
            sig = (d_a, d_b)
            opts = ((v_a, v_b),)
        elif d_b < d_a:
            sig = (d_b, d_a)
            opts = ((v_b, v_a),)
        else:
            sig = (d_a, d_b)
            opts = ((v_a, v_b), (v_b, v_a))
        pair_by_sig.setdefault(sig, []).append(opts)
    pair_groups = [pair_by_sig[sig] for sig in sorted(pair_by_sig)]

    m_orders = []
    for grp_perms in itertools.product(
        *(itertools.permutations(grp) for grp in pair_groups)
    ):
        flat_opts = [opt_t for grp in grp_perms for opt_t in grp]
        for choice in itertools.product(*flat_opts):
            m_orders.append(tuple(v_i for pair in choice for v_i in pair))

    best = None
    for s_ord in s_orders:
        for m_ord in m_orders:
            perm = s_ord + m_ord
            bits = 0
            pos = 0
            for idx_i in range(num_m):
                a_i = adj[perm[idx_i]]
                for idx_j in range(idx_i + 1, num_m):
                    if (a_i >> perm[idx_j]) & 1:
                        bits |= 1 << pos
                    pos += 1
            if best is None or bits < best:
                best = bits
    s_sig = tuple(sorted(deg[u_v] for u_v in range(s_cnt)))
    p_sig = tuple(
        sorted(
            (
                min(deg[s_cnt + 2 * p_i], deg[s_cnt + 2 * p_i + 1]),
                max(deg[s_cnt + 2 * p_i], deg[s_cnt + 2 * p_i + 1]),
            )
            for p_i in range(p_cnt)
        )
    )
    return (s_sig, p_sig, best)


def enumerate_unlabeled_maximal_auxiliary(deg_d, s_cnt, p_cnt):
    """Enumerate all Aut(H_0, J)-distinct maximal graphs in A_D(s, p).

    Follows Lean 4 TotalColoring/AuxiliaryClass.lean IsAuxiliaryClassMember:
    s + p = D, 2 <= s <= D, exact_coverage (|V(H)| = 1 + s + 2p).
    Returns (list_of_edge_lists, exact_labeled_maximal_count).
    """
    num_m = s_cnt + 2 * p_cnt
    cap = deg_d - 1
    m_verts = list(range(s_cnt, num_m))
    m_forbid = {
        (s_cnt + 2 * p_i, s_cnt + 2 * p_i + 1) for p_i in range(p_cnt)
    }
    m_cands = [
        (u_v, w_v)
        for u_v in m_verts
        for w_v in m_verts
        if u_v < w_v and (u_v, w_v) not in m_forbid
    ]

    m_canon_map = {}

    def dfs_m(pos, adj_m, deg_m):
        if pos == len(m_cands):
            c_key = aux_fast_canon_extra(0, p_cnt, adj_m, deg_m)
            if c_key not in m_canon_map:
                m_canon_map[c_key] = (tuple(adj_m), tuple(deg_m))
            return
        u_v, w_v = m_cands[pos]
        u_i, w_i = u_v - s_cnt, w_v - s_cnt
        if deg_m[u_i] < cap and deg_m[w_i] < cap:
            deg_m[u_i] += 1
            deg_m[w_i] += 1
            adj_m[u_i] |= 1 << w_i
            adj_m[w_i] |= 1 << u_i
            dfs_m(pos + 1, adj_m, deg_m)
            adj_m[u_i] ^= 1 << w_i
            adj_m[w_i] ^= 1 << u_i
            deg_m[u_i] -= 1
            deg_m[w_i] -= 1
        dfs_m(pos + 1, adj_m, deg_m)

    dfs_m(0, [0] * (2 * p_cnt), [0] * (2 * p_cnt))
    valid_m = []
    for adj_m, deg_m in m_canon_map.values():
        keep = True
        for u_v, w_v in m_cands:
            u_i, w_i = u_v - s_cnt, w_v - s_cnt
            if not ((adj_m[u_i] >> w_i) & 1):
                if deg_m[u_i] + s_cnt < cap and deg_m[w_i] + s_cnt < cap:
                    keep = False
                    break
        if keep:
            valid_m.append((adj_m, deg_m))

    s_inner = [
        (a_v, b_v) for a_v in range(s_cnt) for b_v in range(a_v + 1, s_cnt)
    ]
    final_canon = {}
    for adj_m, deg_m in valid_m:
        base_adj = [0] * num_m
        base_deg = [0] * num_m
        for u_i in range(2 * p_cnt):
            base_deg[s_cnt + u_i] = deg_m[u_i]
            base_adj[s_cnt + u_i] = adj_m[u_i] << s_cnt
        m_miss = [
            (u_v, w_v)
            for u_v, w_v in m_cands
            if not ((base_adj[u_v] >> w_v) & 1)
            and base_deg[u_v] < cap
            and base_deg[w_v] < cap
        ]
        for s_mask in range(1 << len(s_inner)):
            adj = list(base_adj)
            deg = list(base_deg)
            bad = False
            for idx, (a_v, b_v) in enumerate(s_inner):
                if (s_mask >> idx) & 1:
                    deg[a_v] += 1
                    deg[b_v] += 1
                    if deg[a_v] > cap or deg[b_v] > cap:
                        bad = True
                        break
                    adj[a_v] |= 1 << b_v
                    adj[b_v] |= 1 << a_v
            if bad:
                continue

            def dfs_s(a_idx):
                if a_idx == s_cnt:
                    for u_v, w_v in m_miss:
                        if deg[u_v] < cap and deg[w_v] < cap:
                            return
                    for a_v, b_v in s_inner:
                        if (
                            deg[a_v] < cap
                            and deg[b_v] < cap
                            and not ((adj[a_v] >> b_v) & 1)
                        ):
                            return
                    for a_v in range(s_cnt):
                        if deg[a_v] < cap:
                            for w_v in m_verts:
                                if deg[w_v] < cap and not (
                                    (adj[a_v] >> w_v) & 1
                                ):
                                    return
                    c_key = aux_fast_canon_extra(s_cnt, p_cnt, adj, deg)
                    if c_key not in final_canon:
                        final_canon[c_key] = tuple(adj)
                    return
                rem_s = s_cnt - a_idx
                for u_v, w_v in m_miss:
                    if deg[u_v] + rem_s < cap and deg[w_v] + rem_s < cap:
                        return
                avail_m = [w_v for w_v in m_verts if deg[w_v] < cap]
                must_fill = False
                for a_prev in range(a_idx):
                    if deg[a_prev] < cap and not ((adj[a_prev] >> a_idx) & 1):
                        must_fill = True
                        break
                need_max = cap - deg[a_idx]
                if must_fill:
                    if len(avail_m) < need_max:
                        return
                    k_choices = (need_max,)
                else:
                    k_choices = range(min(need_max, len(avail_m)), -1, -1)
                for k_cnt in k_choices:
                    for comb in itertools.combinations(avail_m, k_cnt):
                        for w_v in comb:
                            deg[w_v] += 1
                            adj[a_idx] |= 1 << w_v
                            adj[w_v] |= 1 << a_idx
                        deg[a_idx] += k_cnt
                        dfs_s(a_idx + 1)
                        deg[a_idx] -= k_cnt
                        for w_v in comb:
                            deg[w_v] -= 1
                            adj[a_idx] ^= 1 << w_v
                            adj[w_v] ^= 1 << a_idx

            dfs_s(0)

    j_edges = [(0, idx) for idx in range(1, s_cnt + 1)] + [
        (s_cnt + 1 + 2 * j_i, s_cnt + 2 + 2 * j_i) for j_i in range(p_cnt)
    ]
    perms = aux_aut_perms(s_cnt, p_cnt)
    labeled_total = 0
    edge_lists = []
    for adj in final_canon.values():
        stab = 0
        for perm in perms:
            same = True
            for idx_i in range(num_m):
                a_i = adj[perm[idx_i]]
                for idx_j in range(idx_i + 1, num_m):
                    if ((a_i >> perm[idx_j]) & 1) != (
                        (adj[idx_i] >> idx_j) & 1
                    ):
                        same = False
                        break
                if not same:
                    break
            if same:
                stab += 1
        if len(perms) % stab != 0:
            raise ValueError('Orbit-stabilizer divisibility failed')
        labeled_total += len(perms) // stab
        extra = [
            (u_v + 1, w_v + 1)
            for u_v in range(num_m)
            for w_v in range(u_v + 1, num_m)
            if (adj[u_v] >> w_v) & 1
        ]
        edge_lists.append(j_edges + extra)
    return edge_lists, labeled_total


def enumerate_labeled_maximal_auxiliary(deg_d, s_cnt, p_cnt):
    """Direct labeled enumerator of maximal graphs in A_D(s, p)."""
    num_v = 1 + s_cnt + 2 * p_cnt
    j_edges = [(0, idx) for idx in range(1, s_cnt + 1)] + [
        (s_cnt + 1 + 2 * j_i, s_cnt + 2 + 2 * j_i) for j_i in range(p_cnt)
    ]
    j_set = set(j_edges)
    cand = [
        (u_v, w_v)
        for u_v in range(1, num_v)
        for w_v in range(u_v + 1, num_v)
        if (u_v, w_v) not in j_set
    ]
    base_deg = [0] * num_v
    for u_v, w_v in j_edges:
        base_deg[u_v] += 1
        base_deg[w_v] += 1
    out = []

    def dfs(pos, extra_set, deg):
        if pos == len(cand):
            for u_c, w_c in cand:
                if (
                    deg[u_c] < deg_d
                    and deg[w_c] < deg_d
                    and (u_c, w_c) not in extra_set
                ):
                    return
            out.append(j_edges + sorted(extra_set))
            return
        u_v, w_v = cand[pos]
        if deg[u_v] < deg_d and deg[w_v] < deg_d:
            deg[u_v] += 1
            deg[w_v] += 1
            extra_set.add((u_v, w_v))
            dfs(pos + 1, extra_set, deg)
            extra_set.remove((u_v, w_v))
            deg[u_v] -= 1
            deg[w_v] -= 1
        dfs(pos + 1, extra_set, deg)

    dfs(0, set(), list(base_deg))
    return out


def canon_edge_coloring(col_tuple, num_colors):
    """Canonicalize edge coloring modulo S_{num_colors} by first appearance."""
    mapping = [-1] * num_colors
    next_c = 0
    out = [0] * len(col_tuple)
    for idx, c_v in enumerate(col_tuple):
        mapped = mapping[c_v]
        if mapped == -1:
            mapped = next_c
            mapping[c_v] = mapped
            next_c += 1
        out[idx] = mapped
    return tuple(out)


def all_star_fixed_edge_colorings(num_v, edges, s_cnt, num_colors):
    """Enumerate all proper edge colorings with star edges 0..s-1 fixed."""
    num_e = len(edges)
    colors = [-1] * num_e
    used = [0] * num_v
    for idx in range(s_cnt):
        u_v, w_v = edges[idx]
        colors[idx] = idx
        used[u_v] |= 1 << idx
        used[w_v] |= 1 << idx
    all_mask = (1 << num_colors) - 1
    results = []

    def bt(e_idx):
        if e_idx == num_e:
            results.append(tuple(colors))
            return
        u_v, w_v = edges[e_idx]
        avail = all_mask & ~(used[u_v] | used[w_v])
        while avail:
            lsb = avail & -avail
            avail ^= lsb
            colors[e_idx] = lsb.bit_length() - 1
            used[u_v] |= lsb
            used[w_v] |= lsb
            bt(e_idx + 1)
            used[u_v] ^= lsb
            used[w_v] ^= lsb
            colors[e_idx] = -1

    bt(s_cnt)
    return results


def kempe_neighbors_canon(num_v, edges, col_tuple, num_colors):
    """All color-canonical 1-step Kempe-swap neighbors of col_tuple."""
    nbrs = set()
    num_e = len(edges)
    for c_1 in range(num_colors):
        for c_2 in range(c_1 + 1, num_colors):
            adj = [[] for _ in range(num_v)]
            active_e = []
            for e_idx, (u_v, w_v) in enumerate(edges):
                if col_tuple[e_idx] in (c_1, c_2):
                    adj[u_v].append((w_v, e_idx))
                    adj[w_v].append((u_v, e_idx))
                    active_e.append(e_idx)
            if not active_e:
                continue
            seen_e = [False] * num_e
            for e_start in active_e:
                if seen_e[e_start]:
                    continue
                comp = []
                u_0, w_0 = edges[e_start]
                stack = [u_0, w_0]
                seen_v = {u_0, w_0}
                while stack:
                    cur = stack.pop()
                    for nb_v, e_i in adj[cur]:
                        if not seen_e[e_i]:
                            seen_e[e_i] = True
                            comp.append(e_i)
                        if nb_v not in seen_v:
                            seen_v.add(nb_v)
                            stack.append(nb_v)
                nxt = list(col_tuple)
                for e_i in comp:
                    nxt[e_i] = c_2 if col_tuple[e_i] == c_1 else c_1
                nbrs.add(canon_edge_coloring(nxt, num_colors))
    return nbrs


def exhaustive_kempe_audit_p1(deg_d, s_cnt, labeled_graphs):
    """Exact worst-case Kempe distance over ALL proper (D+1)-edge colorings.

    Since S_{D+1} acts by graph automorphisms on the Kempe graph preserving
    J-rainbowness and fixing the s star edges at distinct colors 0..s-1 hits
    every color orbit, multi-source reverse BFS on color-canonical orbits
    yields exact shortest Kempe distance for every proper coloring.
    """
    num_v = 1 + s_cnt + 2
    num_colors = deg_d + 1
    total_star_fixed = 0
    total_canon_orbits = 0
    worst_dist = 0
    for edges in labeled_graphs:
        cols = all_star_fixed_edge_colorings(num_v, edges, s_cnt, num_colors)
        total_star_fixed += len(cols)
        canon_set = {
            canon_edge_coloring(c_t, num_colors) for c_t in cols
        }
        total_canon_orbits += len(canon_set)
        dist = {}
        queue = deque()
        for c_t in canon_set:
            if len(set(c_t[: s_cnt + 1])) == s_cnt + 1:
                dist[c_t] = 0
                queue.append(c_t)
        while queue:
            cur = queue.popleft()
            d_cur = dist[cur]
            for nb_c in kempe_neighbors_canon(num_v, edges, cur, num_colors):
                if nb_c not in dist:
                    dist[nb_c] = d_cur + 1
                    queue.append(nb_c)
        for c_t in canon_set:
            if c_t not in dist:
                raise ValueError(
                    f'Unreachable Kempe component in A_{deg_d} ({s_cnt}, 1)'
                )
            if dist[c_t] > worst_dist:
                worst_dist = dist[c_t]
    return total_star_fixed, total_canon_orbits, worst_dist


def verify_d3_kempe1_counterexample():
    """Verify the explicit 5-vertex, 7-edge A_3 counterexample to <= 1 swap."""
    j_edges = [(0, 1), (0, 2), (3, 4)]
    extra_edges = [(1, 3), (1, 4), (2, 3), (2, 4)]
    edges = j_edges + extra_edges
    psi = (0, 1, 0, 2, 3, 3, 2)
    j_idx = [0, 1, 2]

    degs = [0] * 5
    used = [0] * 5
    for e_idx, (u_v, w_v) in enumerate(edges):
        degs[u_v] += 1
        degs[w_v] += 1
        bit = 1 << psi[e_idx]
        if (used[u_v] & bit) or (used[w_v] & bit):
            raise ValueError('D=3 counterexample psi is not proper')
        used[u_v] |= bit
        used[w_v] |= bit
    if degs != [2, 3, 3, 3, 3]:
        raise ValueError('D=3 counterexample degree profile mismatch')
    if verify_rainbow_edge_coloring(5, edges, j_idx, psi, 4):
        raise ValueError('D=3 counterexample psi already J-rainbow')

    one_step_states = []
    for c_1 in range(4):
        for c_2 in range(c_1 + 1, 4):
            for v_s in range(5):
                nxt = kempe_flip(5, edges, psi, c_1, c_2, v_s)
                if verify_rainbow_edge_coloring(5, edges, j_idx, nxt, 4):
                    raise ValueError(
                        'Unexpected 1-step rainbow swap on D=3 counterexample'
                    )
                one_step_states.append(((c_1, c_2, v_s), nxt))

    two_step_witness = None
    for mv_1, col_1 in one_step_states:
        for c_1 in range(4):
            for c_2 in range(c_1 + 1, 4):
                for v_s in range(5):
                    nxt_2 = kempe_flip(5, edges, col_1, c_1, c_2, v_s)
                    if verify_rainbow_edge_coloring(5, edges, j_idx, nxt_2, 4):
                        two_step_witness = (mv_1, (c_1, c_2, v_s), nxt_2)
                        break
                if two_step_witness is not None:
                    break
            if two_step_witness is not None:
                break
        if two_step_witness is not None:
            break
    if two_step_witness is None:
        raise ValueError('D=3 counterexample did not resolve in 2 swaps')

    return {
        'num_vertices': 5,
        'num_edges': 7,
        'J_edges': [list(pair) for pair in j_edges],
        'extra_edges': [list(pair) for pair in extra_edges],
        'coloring_psi': list(psi),
        'one_step_rainbow_count': 0,
        'exact_kempe_distance': 2,
        'two_step_moves': [
            list(two_step_witness[0]),
            list(two_step_witness[1]),
        ],
        'resolved_rainbow_coloring': list(two_step_witness[2]),
    }


def verify_independent_seed_peel_certificate(
    num_v, adj, degs, seed_mask, peel_order, q_pal
):
    """Verify Lean 4 IndependentSeedPeelCertificate conditions strictly."""
    for u_v in range(num_v):
        if ((seed_mask >> u_v) & 1) and (adj[u_v] & seed_mask):
            return False
    rem_mask = ((1 << num_v) - 1) ^ seed_mask
    if len(peel_order) != rem_mask.bit_count():
        return False
    seen_ord = 0
    for v_i in peel_order:
        if not ((rem_mask >> v_i) & 1) or ((seen_ord >> v_i) & 1):
            return False
        seen_ord |= 1 << v_i
    tail_mask = rem_mask
    for v_i in peel_order:
        tail_mask ^= 1 << v_i
        later_deg = (adj[v_i] & tail_mask).bit_count()
        if later_deg >= q_pal - degs[v_i]:
            return False
    return tail_mask == 0


def verify_prong2_peel_n5(plant_peel_nonbip=False):
    """Verify Theorem 2.2 on all 728 labeled connected 5-vertex graphs."""
    peel_checked = 0
    peel_feasible = 0
    for m_cnt in range(4, 11):
        for comb in itertools.combinations(
            itertools.combinations(range(5), 2), m_cnt
        ):
            adj = [0] * 5
            for u_v, w_v in comb:
                adj[u_v] |= 1 << w_v
                adj[w_v] |= 1 << u_v
            seen = 1
            stack = [0]
            while stack:
                cur = stack.pop()
                nbrs = adj[cur] & ~seen
                while nbrs:
                    lsb = nbrs & -nbrs
                    nbrs ^= lsb
                    seen |= lsb
                    stack.append(lsb.bit_length() - 1)
            if seen != (1 << 5) - 1:
                continue
            peel_checked += 1
            degs = [adj[idx].bit_count() for idx in range(5)]
            max_d = max(degs)
            q_pal = max_d + 1

            found_cert = None
            for a_mask in range(1 << 5):
                indep_ok = all(
                    ((adj[u_v] & a_mask) == 0)
                    for u_v in range(5)
                    if (a_mask >> u_v) & 1
                )
                if not indep_ok:
                    continue
                rem_u = ((1 << 5) - 1) ^ a_mask
                peel_order = []
                while rem_u:
                    peeled = False
                    for v_i in range(5):
                        if (rem_u >> v_i) & 1:
                            later_deg = (adj[v_i] & rem_u).bit_count()
                            allowed = (
                                later_deg <= q_pal - degs[v_i]
                                if plant_peel_nonbip
                                else later_deg < q_pal - degs[v_i]
                            )
                            if allowed:
                                rem_u ^= 1 << v_i
                                peel_order.append(v_i)
                                peeled = True
                                break
                    if not peeled:
                        break
                if rem_u == 0:
                    found_cert = (a_mask, peel_order)
                    break

            core_edges = [
                (u_v, w_v)
                for u_v, w_v in comb
                if degs[u_v] == max_d and degs[w_v] == max_d
            ]
            core_bip = cc.bipartition_sides(5, core_edges) is not None
            if found_cert is not None:
                a_m, p_ord = found_cert
                if not verify_independent_seed_peel_certificate(
                    5, adj, degs, a_m, p_ord, q_pal
                ):
                    raise ValueError(
                        'Invalid IndependentSeedPeelCertificate (off-by-one)'
                    )
                if not core_bip:
                    raise ValueError('Peel certificate violated core bip')
                peel_feasible += 1
    return peel_checked, peel_feasible


def verify_prong2_auxiliary_and_peel(
    plant_aux_collision=False,
    plant_kempe_bound1=False,
    plant_peel_nonbip=False,
):
    """Verify Proposition 2.1 (A_D rainbow/Kempe) and Theorem 2.2 (peel)."""
    peel_checked, peel_feasible = verify_prong2_peel_n5(
        plant_peel_nonbip=plant_peel_nonbip
    )
    d3_cex = verify_d3_kempe1_counterexample()
    aux_rows = []
    # Exact Lean 4 IsAuxiliaryClassMember strata for D in {2, 3, 4, 5}:
    # s + p = D and 2 <= s <= D (including (5, 3, 2) and (5, 2, 3)).
    strata_list = [
        (2, 2, 0),
        (3, 3, 0),
        (3, 2, 1),
        (4, 4, 0),
        (4, 3, 1),
        (4, 2, 2),
        (5, 5, 0),
        (5, 4, 1),
        (5, 3, 2),
        (5, 2, 3),
    ]
    for deg_d, s_cnt, p_cnt in strata_list:
        num_v = 1 + s_cnt + 2 * p_cnt
        unlabeled_graphs, labeled_cnt = enumerate_unlabeled_maximal_auxiliary(
            deg_d, s_cnt, p_cnt
        )
        j_idx = list(range(s_cnt + p_cnt))
        for edges in unlabeled_graphs:
            wit = has_rainbow_edge_coloring(num_v, edges, j_idx, deg_d + 1)
            if wit is None:
                raise ValueError(
                    f'Counterexample in A_{deg_d} ({s_cnt}, {p_cnt})'
                )
            if plant_aux_collision and deg_d == 3 and p_cnt == 1:
                wit = list(wit)
                wit[s_cnt] = wit[0]
            if not verify_rainbow_edge_coloring(
                num_v, edges, j_idx, wit, deg_d + 1
            ):
                raise ValueError('Invalid (D+1)-rainbow certificate')

        if p_cnt == 0:
            scope = 'trivial_p0'
            cols_checked = 0
            exh_max = 0
            seed_max = None
        elif (deg_d, s_cnt, p_cnt) in ((3, 2, 1), (4, 3, 1)):
            labeled_graphs = enumerate_labeled_maximal_auxiliary(
                deg_d, s_cnt, p_cnt
            )
            if len(labeled_graphs) != labeled_cnt:
                raise ValueError(
                    f'Labeled count mismatch in A_{deg_d} ({s_cnt}, {p_cnt})'
                )
            cols_checked, _, exh_max = exhaustive_kempe_audit_p1(
                deg_d, s_cnt, labeled_graphs
            )
            if deg_d == 3 and plant_kempe_bound1 and exh_max > 1:
                raise ValueError(
                    f'Planted <=1 Kempe bound refuted at D=3: exact={exh_max}'
                )
            if exh_max != 2:
                raise ValueError(
                    f'Expected exhaustive max Kempe = 2 at D={deg_d}, '
                    f'got {exh_max}'
                )
            scope = 'exhaustive_all_proper_colorings'
            seed_max = None
        elif (deg_d, s_cnt, p_cnt) == (5, 4, 1):
            labeled_graphs = enumerate_labeled_maximal_auxiliary(
                deg_d, s_cnt, p_cnt
            )
            if len(labeled_graphs) != labeled_cnt:
                raise ValueError('Labeled count mismatch in A_5 (4, 1)')
            seed_max = 0
            for edges in labeled_graphs:
                init_col = has_rainbow_edge_coloring(
                    num_v, edges, list(range(s_cnt)), deg_d + 1
                )
                queue = deque([(tuple(init_col), 0)])
                visited = {tuple(init_col)}
                while queue:
                    cur_c, dist = queue.popleft()
                    if cur_c[s_cnt] not in set(cur_c[:s_cnt]):
                        if dist > seed_max:
                            seed_max = dist
                        break
                    for c_1 in range(deg_d + 1):
                        for c_2 in range(c_1 + 1, deg_d + 1):
                            for v_s in (0, s_cnt + 1, s_cnt + 2):
                                nxt = kempe_flip(
                                    num_v, edges, cur_c, c_1, c_2, v_s
                                )
                                if nxt not in visited:
                                    visited.add(nxt)
                                    queue.append((nxt, dist + 1))
            scope = 'seeded_single_coloring_per_maximal_graph'
            cols_checked = len(labeled_graphs)
            exh_max = None
        else:
            scope = 'existence_only'
            cols_checked = 0
            exh_max = None
            seed_max = None

        aux_rows.append({
            'D': deg_d,
            's_center_deg': s_cnt,
            'p_matching': p_cnt,
            'num_vertices': num_v,
            'unlabeled_maximal_graphs': len(unlabeled_graphs),
            'labeled_maximal_graphs': labeled_cnt,
            'all_maximal_rainbow_verified': True,
            'kempe_audit_scope': scope,
            'star_fixed_colorings_checked': cols_checked,
            'exhaustive_max_kempe_swaps': exh_max,
            'seeded_max_kempe_swaps': seed_max,
        })

    return {
        'd3_kempe1_counterexample': d3_cex,
        'auxiliary_strata': aux_rows,
        'labeled_n5_peel_checked': peel_checked,
        'labeled_n5_peel_feasible': peel_feasible,
    }


def build_gd_star_and_audit(
    deg_d, plant_split_private=False, plant_equitable=False
):
    """Build G_Delta^* and verify Type-1, non-equitability, and list UNSAT."""
    if deg_d == 4:
        k34_edges = cc.canonicalize_edges(
            7, [(p_i, t_j) for p_i in range(3) for t_j in range(3, 7)]
        )
        adj_k34 = cc.build_total_graph(
            7, k34_edges, plant_missing_inc=plant_split_private
        )
        col = [-1] * 19
        col[0], col[1], col[2] = (0, 0, 1)
        rem = list(range(3, 19))

        def bt_k34():
            if not rem:
                return True
            node = rem.pop()
            forbid = 0
            nbrs = adj_k34[node]
            while nbrs:
                lsb = nbrs & -nbrs
                nbrs ^= lsb
                nbr = lsb.bit_length() - 1
                if col[nbr] >= 0:
                    forbid |= 1 << col[nbr]
            for c_v in range(5):
                if not ((forbid >> c_v) & 1):
                    col[node] = c_v
                    if bt_k34():
                        return True
                    col[node] = -1
            rem.append(node)
            return False

        if bt_k34():
            raise ValueError('Split private coloring accepted on K_3,4')

    bsize = 2 * deg_d - 1
    num_v = (deg_d + 1) * bsize
    term = {}
    for blk_i in range(deg_d + 1):
        others = [blk_j for blk_j in range(deg_d + 1) if blk_j != blk_i]
        for pos, blk_j in enumerate(others):
            term[(blk_i, blk_j)] = blk_i * bsize + (deg_d - 1) + pos

    raw = []
    for blk_i in range(deg_d + 1):
        for r_idx in range(deg_d - 1):
            a_v = blk_i * bsize + r_idx
            for blk_j in range(deg_d + 1):
                if blk_j != blk_i:
                    raw.append((a_v, term[(blk_i, blk_j)]))
    for blk_i in range(deg_d + 1):
        for blk_j in range(blk_i + 1, deg_d + 1):
            raw.append((term[(blk_i, blk_j)], term[(blk_j, blk_i)]))
    edges = cc.canonicalize_edges(num_v, raw)
    emap = {pair: idx for idx, pair in enumerate(edges)}

    mat_a = {}
    mod = deg_d + 1
    if deg_d % 2 == 0:
        for blk_i in range(mod):
            for step_t in range(1, deg_d + 1):
                mat_a[(blk_i, (blk_i + step_t) % mod)] = step_t - 1
    else:
        half_h = (deg_d + 1) // 2
        for blk_i in range(mod):
            for step_t in range(1, deg_d + 1):
                blk_j = (blk_i + step_t) % mod
                if step_t == half_h:
                    val = half_h if blk_i < half_h else half_h + 1
                elif step_t == half_h + 1:
                    val = half_h + 1 if blk_i < half_h else half_h
                else:
                    val = step_t
                mat_a[(blk_i, blk_j)] = val - 1

    coloring = [-1] * (num_v + len(edges))
    for blk_i in range(deg_d + 1):
        for r_idx in range(deg_d - 1):
            coloring[blk_i * bsize + r_idx] = deg_d
    for blk_i in range(deg_d + 1):
        for blk_j in range(blk_i + 1, deg_d + 1):
            u_v, w_v = term[(blk_i, blk_j)], term[(blk_j, blk_i)]
            pair = (u_v, w_v) if u_v < w_v else (w_v, u_v)
            coloring[num_v + emap[pair]] = deg_d
    for blk_i in range(deg_d + 1):
        for blk_j in range(deg_d + 1):
            if blk_j == blk_i:
                continue
            vij = term[(blk_i, blk_j)]
            c_t = mat_a[(blk_i, blk_j)]
            coloring[vij] = c_t
            for r_idx in range(deg_d - 1):
                a_v = blk_i * bsize + r_idx
                pair = (a_v, vij) if a_v < vij else (vij, a_v)
                coloring[num_v + emap[pair]] = (c_t + r_idx + 1) % deg_d

    if plant_equitable and deg_d == 3:
        coloring[0] = 0
    if not cc.verify_total_coloring(num_v, edges, coloring, deg_d + 1):
        raise ValueError(f'G_{deg_d}^* Type-1 coloring verification failed')

    counts = sorted(
        [coloring.count(c_v) for c_v in range(deg_d + 1)], reverse=True
    )
    spread = counts[0] - counts[-1]
    exp_spread = ((deg_d + 1) * (deg_d - 2)) // 2
    if spread != exp_spread or spread < 2:
        raise ValueError(f'G_{deg_d}^* spread={spread} != {exp_spread}')

    # Exhaustively verify (Delta+1)-list UNSAT across all (D+1)^(D+1) tuples
    # for D in {3, 4, 5}, and verify intersecting-2-set conflict for all D.
    cross_omit = {}
    for t_col in range(deg_d + 1):
        i_a = (t_col + 1) % (deg_d + 1)
        i_b = (t_col + 2) % (deg_d + 1)
        pair_blk = (i_a, i_b) if i_a < i_b else (i_b, i_a)
        cross_omit[pair_blk] = t_col
    cross_omit[(0, 2)] = deg_d + 1

    if deg_d <= 5:
        choices_per_blk = [
            [c_v for c_v in range(deg_d + 2) if c_v != blk_i]
            for blk_i in range(deg_d + 1)
        ]
        for s_tup in itertools.product(*choices_per_blk):
            sets_s = [{blk_i, s_tup[blk_i]} for blk_i in range(deg_d + 1)]
            feasible = True
            for blk_i in range(deg_d + 1):
                for blk_j in range(blk_i + 1, deg_d + 1):
                    avail = sets_s[blk_i] & sets_s[blk_j]
                    om = cross_omit.get((blk_i, blk_j))
                    if om is not None:
                        avail = avail - {om}
                    if not avail:
                        feasible = False
                        break
                if not feasible:
                    break
            if feasible:
                raise ValueError(f'List assignment on G_{deg_d}^* SAT')
    else:
        for common_t in range(deg_d + 2):
            sets_s = [{blk_i, common_t} for blk_i in range(deg_d + 1)]
            blocked = any(
                not ((sets_s[i_a] & sets_s[i_b]) - {om})
                for (i_a, i_b), om in cross_omit.items()
                if common_t not in (i_a, i_b)
            )
            if not blocked:
                raise ValueError(f'Common color {common_t} unblocked')

    return {
        'degree': deg_d,
        'num_vertices': num_v,
        'num_edges': len(edges),
        'chi_f_total': str(deg_d + 1),
        'chi_total': deg_d + 1,
        'chi_equitable_lower': deg_d + 2,
        'chi_list_lower': deg_d + 2,
        'forced_class_profile': counts,
        'forced_spread': spread,
    }


def canon_graph_key(num_v, adj_masks):
    """Canonical integer certificate under 1-WL vertex invariant groups."""
    degs = [adj_masks[u_v].bit_count() for u_v in range(num_v)]
    sigs = []
    for u_v in range(num_v):
        nbr_degs = sorted(
            degs[w_v] for w_v in range(num_v) if (adj_masks[u_v] >> w_v) & 1
        )
        sigs.append((degs[u_v], tuple(nbr_degs)))
    by_sig = {}
    for u_v, sig in enumerate(sigs):
        by_sig.setdefault(sig, []).append(u_v)
    groups = [by_sig[sig] for sig in sorted(by_sig)]
    best = None
    for prod in itertools.product(
        *(itertools.permutations(grp) for grp in groups)
    ):
        perm = [u_v for sub in prod for u_v in sub]
        bits = 0
        pos = 0
        for idx_i in range(num_v):
            old_i = perm[idx_i]
            for idx_j in range(idx_i + 1, num_v):
                if (adj_masks[old_i] >> perm[idx_j]) & 1:
                    bits |= 1 << pos
                pos += 1
        if best is None or bits < best:
            best = bits
    return (tuple(sorted(sigs)), best)


def count_triangles(num_v, adj_masks):
    """Count triangles in an undirected simple graph."""
    tri3 = 0
    for u_v in range(num_v):
        for w_v in range(u_v + 1, num_v):
            if (adj_masks[u_v] >> w_v) & 1:
                common = adj_masks[u_v] & adj_masks[w_v]
                tri3 += (common >> (w_v + 1)).bit_count()
    return tri3


def is_graph_connected(num_v, edges):
    """Return True iff simple graph on 0..num_v-1 is connected."""
    if num_v <= 1:
        return True
    adj = [0] * num_v
    for u_v, w_v in edges:
        adj[u_v] |= 1 << w_v
        adj[w_v] |= 1 << u_v
    seen = 1
    stack = [0]
    while stack:
        cur = stack.pop()
        nbrs = adj[cur] & ~seen
        while nbrs:
            lsb = nbrs & -nbrs
            nbrs ^= lsb
            seen |= lsb
            stack.append(lsb.bit_length() - 1)
    return seen == (1 << num_v) - 1


def solve_k_edge_coloring(num_v, edges, num_colors):
    """Exact MRV backtracking solver for proper k-edge coloring."""
    num_e = len(edges)
    colors = [-1] * num_e
    used = [0] * num_v
    inc0 = [
        idx for idx, (u_v, w_v) in enumerate(edges) if u_v == 0 or w_v == 0
    ]
    if len(inc0) > num_colors:
        return None
    for c_i, e_i in enumerate(inc0):
        u_v, w_v = edges[e_i]
        colors[e_i] = c_i
        used[u_v] |= 1 << c_i
        used[w_v] |= 1 << c_i
    rem = [idx for idx in range(num_e) if colors[idx] == -1]
    all_mask = (1 << num_colors) - 1

    def bt():
        if not rem:
            return True
        best_p = -1
        best_e = -1
        best_av = 0
        best_cnt = 999
        for pos, e_i in enumerate(rem):
            u_v, w_v = edges[e_i]
            avail = all_mask & ~(used[u_v] | used[w_v])
            cnt = avail.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt
                best_p = pos
                best_e = e_i
                best_av = avail
        rem[best_p] = rem[-1]
        rem.pop()
        u_v, w_v = edges[best_e]
        avail = best_av
        while avail:
            lsb = avail & -avail
            avail ^= lsb
            colors[best_e] = lsb.bit_length() - 1
            used[u_v] |= lsb
            used[w_v] |= lsb
            if bt():
                return True
            used[u_v] ^= lsb
            used[w_v] ^= lsb
            colors[best_e] = -1
        rem.append(best_e)
        rem[-1], rem[best_p] = rem[best_p], rem[-1]
        return False

    return colors if bt() else None


def verify_edge_coloring(num_v, edges, coloring, num_colors):
    """Verify properness of a k-edge coloring."""
    if len(coloring) != len(edges):
        return False
    used = [0] * num_v
    for e_i, (u_v, w_v) in enumerate(edges):
        c_v = coloring[e_i]
        if not isinstance(c_v, int) or not (0 <= c_v < num_colors):
            return False
        bit = 1 << c_v
        if (used[u_v] & bit) or (used[w_v] & bit):
            return False
        used[u_v] |= bit
        used[w_v] |= bit
    return True


def verify_l10_fractional(edges):
    """Certify exact alpha(T(L_10)) = 6 and chi_f''(L_10) = 25/6."""
    all_tms = cc.enumerate_total_matchings(10, edges)
    alpha_l10 = max(
        s_m.bit_count() + e_m.bit_count() for s_m, e_m in all_tms
    )
    if alpha_l10 != 6:
        raise ValueError(f'L_10 expected alpha=6, got {alpha_l10}')
    prof_rep = {}
    for s_m, e_m in all_tms:
        c_s = s_m.bit_count()
        c_sp = sum(
            1
            for e_i, (u_a, w_b) in enumerate(edges)
            if ((e_m >> e_i) & 1) and w_b - u_a == 5
        )
        c_r = e_m.bit_count() - c_sp
        prof = (c_s, c_r, c_sp)
        if prof not in prof_rep:
            prof_rep[prof] = (s_m, e_m)

    emap = {pair: idx for idx, pair in enumerate(edges)}
    primal_terms = []
    for prof, w_orb in (
        ((2, 2, 2), Fraction(5, 2)),
        ((3, 3, 0), Fraction(5, 3)),
    ):
        s_m, e_m = prof_rep[prof]
        w_each = cc.frac_div(w_orb, Fraction(20, 1))
        for swap_rail in (0, 1):
            for refl in (0, 1):
                for shift in range(5):
                    ns_m = 0
                    ne_m = 0

                    def map_v(v_0):
                        ring = v_0 // 5
                        pos = v_0 % 5
                        n_ring = ring ^ swap_rail
                        n_pos = (
                            (shift - pos) % 5 if refl else (pos + shift) % 5
                        )
                        return 5 * n_ring + n_pos

                    for v_old in range(10):
                        if (s_m >> v_old) & 1:
                            ns_m |= 1 << map_v(v_old)
                    for e_old, (u_0, w_0) in enumerate(edges):
                        if (e_m >> e_old) & 1:
                            u_m = map_v(u_0)
                            w_m = map_v(w_0)
                            pair = (u_m, w_m) if u_m < w_m else (w_m, u_m)
                            ne_m |= 1 << emap[pair]
                    primal_terms.append((ns_m, ne_m, w_each))

    dual_l10 = [Fraction(1, 6)] * (10 + len(edges))
    pd_ok, pd_val = cc.verify_primal_dual_fractional(
        10, edges, primal_terms, dual_l10, all_tms=all_tms
    )
    if not pd_ok or pd_val != Fraction(25, 6):
        raise ValueError(f'L_10 primal-dual chi_f failed: {pd_val}')
    return alpha_l10, pd_val


def verify_regular_n7_suite():
    """Certify all 6 non-isomorphic regular graphs on n = 7 vertices."""
    k7_edges = cc.canonicalize_edges(7, itertools.combinations(range(7), 2))
    c7_edges = cc.canonicalize_edges(7, [(i, (i + 1) % 7) for i in range(7)])
    c3c4_edges = cc.canonicalize_edges(
        7, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (3, 6)]
    )
    comp_c7 = cc.canonicalize_edges(
        7, [pair for pair in k7_edges if pair not in set(c7_edges)]
    )
    comp_c3c4 = cc.canonicalize_edges(
        7, [pair for pair in k7_edges if pair not in set(c3c4_edges)]
    )
    suite = [
        ('E7_reg0', [], 0, Fraction(1, 1), 1),
        ('C7_reg2', c7_edges, 2, Fraction(7, 2), 4),
        ('C3_u_C4_reg2', c3c4_edges, 2, Fraction(4, 1), 4),
        ('Comp_C7_reg4', comp_c7, 4, Fraction(21, 4), 6),
        ('Comp_C3_u_C4_reg4', comp_c3c4, 4, Fraction(5, 1), 5),
        ('K7_reg6', k7_edges, 6, Fraction(7, 1), 7),
    ]
    rows = []
    for name, edges, reg_r, exp_chif, exp_chi in suite:
        degs, max_d, _ = cc.compute_degrees_and_deficiency(7, edges)
        if any(deg != reg_r for deg in degs) or max_d != reg_r:
            raise ValueError(f'{name}: not {reg_r}-regular')
        chi_v, col_w = cc.exact_total_chromatic_number(7, edges)
        if not cc.verify_total_coloring(7, edges, col_w, chi_v):
            raise ValueError(f'{name}: invalid total coloring')
        if chi_v != exp_chi:
            raise ValueError(f'{name}: chi={chi_v} != {exp_chi}')

        all_tms = cc.enumerate_total_matchings(7, edges)
        if name == 'C7_reg2':
            chif_v, primal_t = cc.solve_fractional_total_lp_exact(7, edges)
            dual_y = [Fraction(1, 4)] * (7 + len(edges))
        elif name == 'C3_u_C4_reg2':
            chif_v, primal_t = cc.solve_fractional_total_lp_exact(7, edges)
            dual_y = [Fraction(0)] * (7 + len(edges))
            for v_i in (3, 4, 5, 6):
                dual_y[v_i] = Fraction(1, 2)
            for e_i, (u_a, w_b) in enumerate(edges):
                if u_a >= 3 and w_b >= 3:
                    dual_y[7 + e_i] = Fraction(1, 2)
        elif name == 'Comp_C7_reg4':
            emap = {pair: idx for idx, pair in enumerate(edges)}
            by_prof = {}
            for s_m, e_m in all_tms:
                if s_m.bit_count() + e_m.bit_count() == 4:
                    d2 = sum(
                        1
                        for e_i, (u_a, w_b) in enumerate(edges)
                        if ((e_m >> e_i) & 1)
                        and min(w_b - u_a, 7 - (w_b - u_a)) == 2
                    )
                    d3 = e_m.bit_count() - d2
                    by_prof[(s_m.bit_count(), d2, d3)] = (s_m, e_m)
            primal_t = []
            for prof in ((2, 1, 1), (1, 2, 1), (1, 1, 2)):
                s_m, e_m = by_prof[prof]
                for sh in range(7):
                    ns_m = 0
                    ne_m = 0
                    for v_i in range(7):
                        if (s_m >> v_i) & 1:
                            ns_m |= 1 << ((v_i + sh) % 7)
                    for e_i, (u_a, w_b) in enumerate(edges):
                        if (e_m >> e_i) & 1:
                            u_m = (u_a + sh) % 7
                            w_m = (w_b + sh) % 7
                            pair = (u_m, w_m) if u_m < w_m else (w_m, u_m)
                            ne_m |= 1 << emap[pair]
                    primal_t.append((ns_m, ne_m, Fraction(1, 4)))
            dual_y = [Fraction(1, 4)] * (7 + len(edges))
            chif_v = Fraction(21, 4)
        else:
            primal_t = cc.coloring_to_primal_terms(7, len(edges), col_w, chi_v)
            dual_y = [Fraction(1, 7)] * 7 + [Fraction(2, 7)] * len(edges)
            chif_v = Fraction(reg_r + 1, 1)

        pd_ok, pd_val = cc.verify_primal_dual_fractional(
            7, edges, primal_t, dual_y, all_tms=all_tms
        )
        if not pd_ok or pd_val != exp_chif or chif_v != exp_chif:
            raise ValueError(f'{name}: primal-dual chi_f failed ({pd_val})')
        ceil_chif = (pd_val.numerator + pd_val.denominator - 1) // (
            pd_val.denominator
        )
        if ceil_chif != chi_v:
            raise ValueError(f'{name}: unexpected n=7 regular LP gap')
        rows.append({
            'name': name,
            'degree': reg_r,
            'num_edges': len(edges),
            'chi_f_total': cc.frac_str(pd_val),
            'chi_total': chi_v,
            'tcc_type': chi_v - reg_r,
            'ceiling_matches': True,
        })
    return rows


def verify_prong3_census_and_cubic(plant_census_gap=False):
    """Verify Theorem 3.1: n<=6 census, all 6 regular n=7, cubic suite."""
    expected_conn = {2: 1, 3: 2, 4: 6, 5: 21, 6: 112}
    expected_t2 = {2: 1, 3: 0, 4: 2, 5: 1, 6: 5}
    unlabeled = {1: {0: []}}
    order_rows = []

    for num_v in range(2, 7):
        prev = unlabeled[num_v - 1]
        cur = {}
        for prev_edges in prev.values():
            base_adj = [0] * num_v
            for u_v, w_v in prev_edges:
                base_adj[u_v] |= 1 << w_v
                base_adj[w_v] |= 1 << u_v
            deg_prev = [base_adj[idx].bit_count() for idx in range(num_v - 1)]
            for mask in range(1 << (num_v - 1)):
                d_new = mask.bit_count()
                if any(
                    d_new > deg_prev[u_i] + ((mask >> u_i) & 1)
                    for u_i in range(num_v - 1)
                ):
                    continue
                adj = list(base_adj)
                for u_i in range(num_v - 1):
                    if (mask >> u_i) & 1:
                        adj[u_i] |= 1 << (num_v - 1)
                        adj[num_v - 1] |= 1 << u_i
                c_key = canon_graph_key(num_v, adj)
                if c_key not in cur:
                    cur[c_key] = prev_edges + [
                        (u_i, num_v - 1)
                        for u_i in range(num_v - 1)
                        if (mask >> u_i) & 1
                    ]
        unlabeled[num_v] = cur

        conn_graphs = [
            edges for edges in cur.values() if is_graph_connected(num_v, edges)
        ]

        if len(conn_graphs) != expected_conn[num_v]:
            raise ValueError(f'n={num_v}: connected count mismatch')

        t1_cnt = 0
        t2_cnt = 0
        stratum_i = 0
        stratum_ii = 0
        stratum_iii = 0
        stratum_iv = 0
        for edges in conn_graphs:
            _, max_d, _ = cc.compute_degrees_and_deficiency(num_v, edges)
            trial_k = max_d if (plant_census_gap and num_v == 4) else (
                max_d + 1
            )
            if cc.solve_k_total_coloring(num_v, edges, trial_k) is not None:
                t1_cnt += 1
            else:
                t2_cnt += 1
                conf, _, _ = cc.check_conformability(num_v, edges)
                chif, _ = cc.solve_fractional_total_lp_exact(num_v, edges)
                if chif <= max_d + 1:
                    if conf:
                        stratum_iv += 1
                    else:
                        stratum_ii += 1
                else:
                    if conf:
                        stratum_iii += 1
                    else:
                        stratum_i += 1

        if t2_cnt != expected_t2[num_v] or stratum_ii != 0 or stratum_iv != 0:
            raise ValueError(
                f'n={num_v}: unexpected Type-2/ceiling breakdown'
            )
        order_rows.append({
            'n': num_v,
            'unlabeled_total': len(cur),
            'connected_total': len(conn_graphs),
            'type1_count': t1_cnt,
            'type2_count': t2_cnt,
            'stratum_I_frac_nonconf': stratum_i,
            'stratum_II_parity_only': stratum_ii,
            'stratum_III_conf_frac': stratum_iii,
            'stratum_IV_pure_integral': stratum_iv,
        })

    reg7_rows = verify_regular_n7_suite()

    cubic_suite = [
        ('K4_cubic4', 4, list(itertools.combinations(range(4), 2)), 2, False),
        (
            'K3_3_cubic6',
            6,
            [(u_i, 3 + v_j) for u_i in range(3) for v_j in range(3)],
            2,
            False,
        ),
        (
            'Prism_Y3_cubic6',
            6,
            [
                (0, 1), (1, 2), (0, 2),
                (3, 4), (4, 5), (3, 5),
                (0, 3), (1, 4), (2, 5),
            ],
            1,
            False,
        ),
        (
            'Cube_Q3_cubic8',
            8,
            [
                (0, 1), (1, 2), (2, 3), (0, 3),
                (4, 5), (5, 6), (6, 7), (4, 7),
                (0, 4), (1, 5), (2, 6), (3, 7),
            ],
            1,
            False,
        ),
        (
            'Wagner_M8_cubic8',
            8,
            [(idx, (idx + 1) % 8) for idx in range(8)]
            + [(idx, idx + 4) for idx in range(4)],
            2,
            False,
        ),
        (
            'OneTri_K23_cubic8',
            8,
            [
                (0, 1), (1, 2), (0, 2),
                (0, 3), (1, 4), (2, 5),
                (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7),
            ],
            1,
            False,
        ),
        (
            'TriLadder_cubic8',
            8,
            [
                (0, 1), (1, 2), (0, 2),
                (3, 4), (4, 5), (3, 5),
                (0, 6), (3, 6), (1, 7), (4, 7), (6, 7), (2, 5),
            ],
            1,
            False,
        ),
        (
            'TwoDiamonds_cubic8',
            8,
            [
                (0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
                (4, 5), (4, 6), (4, 7), (5, 6), (5, 7),
                (2, 6), (3, 7),
            ],
            1,
            False,
        ),
        (
            'Petersen_P10_class2',
            10,
            [(idx, (idx + 1) % 5) for idx in range(5)]
            + [(5 + idx, 5 + ((idx + 2) % 5)) for idx in range(5)]
            + [(idx, 5 + idx) for idx in range(5)],
            1,
            True,
        ),
        (
            'Prism_L10_cubic10',
            10,
            [
                (idx, (idx + 1) % 5) for idx in range(5)
            ]
            + [
                (5 + idx, 5 + ((idx + 1) % 5)) for idx in range(5)
            ]
            + [(idx, 5 + idx) for idx in range(5)],
            2,
            False,
        ),
        (
            'Bridged_B10_class2',
            10,
            [
                (0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4),
                (5, 6), (5, 7), (5, 8), (6, 7), (6, 9), (7, 8), (8, 9),
                (4, 9),
            ],
            1,
            True,
        ),
        (
            'Tietze_T12_class2',
            12,
            [
                (1, 2), (2, 3), (3, 4),
                (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
                (1, 6), (2, 7), (3, 8), (4, 9),
                (0, 10), (10, 11), (0, 11),
                (0, 1), (10, 4), (11, 5),
            ],
            1,
            True,
        ),
    ]
    cubic_rows = []
    seen_c8_sig = set()
    for name, num_v, raw_e, exp_type, expect_class2 in cubic_suite:
        edges = cc.canonicalize_edges(num_v, raw_e)
        if not is_graph_connected(num_v, edges):
            raise ValueError(f'{name}: disconnected graph in cubic_suite')
        degs, max_d, _ = cc.compute_degrees_and_deficiency(num_v, edges)
        if any(deg != 3 for deg in degs):
            raise ValueError(f'{name}: not 3-regular')
        adj_m = [0] * num_v
        for u_v, w_v in edges:
            adj_m[u_v] |= 1 << w_v
            adj_m[w_v] |= 1 << u_v
        tri_cnt = count_triangles(num_v, adj_m)
        is_bip = cc.bipartition_sides(num_v, edges) is not None
        if num_v == 8:
            seen_c8_sig.add((tri_cnt, is_bip))
        chi_v, _ = cc.exact_total_chromatic_number(num_v, edges)
        if chi_v - max_d != exp_type:
            raise ValueError(f'{name}: expected Type {exp_type}')
        conf, _, _ = cc.check_conformability(num_v, edges)
        rec = {
            'name': name,
            'num_vertices': num_v,
            'connected': True,
            'triangles': tri_cnt,
            'bipartite': is_bip,
            'conformable': conf,
            'chi_total': chi_v,
            'tcc_type': chi_v - max_d,
        }
        if expect_class2:
            if solve_k_edge_coloring(num_v, edges, 3) is not None:
                raise ValueError(f'{name}: unexpectedly 3-edge-colorable')
            ec4 = solve_k_edge_coloring(num_v, edges, 4)
            if ec4 is None or not verify_edge_coloring(num_v, edges, ec4, 4):
                raise ValueError(f'{name}: failed 4-edge coloring witness')
            rec['chromatic_index'] = 4
            rec['edge_class'] = 2
        if name == 'Prism_L10_cubic10':
            alpha_l10, chif_l10 = verify_l10_fractional(edges)
            rec['alpha_total'] = alpha_l10
            rec['chi_f_total'] = cc.frac_str(chif_l10)
        cubic_rows.append(rec)
    if len(seen_c8_sig) != 5:
        raise ValueError('Cubic n=8 suite did not span all 5 non-isomorphic')

    return {
        'connected_census_n2_to_6': order_rows,
        'regular_n7_suite': reg7_rows,
        'cubic_suite': cubic_rows,
    }


def run_verification(
    plant_clique_d1=False,
    plant_unstar=False,
    plant_crown_collision=False,
    plant_mod4=False,
    plant_missing_spacer=False,
    plant_aux_collision=False,
    plant_kempe_bound1=False,
    plant_peel_nonbip=False,
    plant_split_private=False,
    plant_equitable=False,
    plant_census_gap=False,
):
    """Execute the full verification and return receipt dict."""
    if plant_mod4 or plant_missing_spacer:
        verify_prong1_mobius_frobenius(
            plant_mod4=plant_mod4,
            plant_missing_spacer=plant_missing_spacer,
        )
    if plant_aux_collision or plant_kempe_bound1 or plant_peel_nonbip:
        verify_prong2_auxiliary_and_peel(
            plant_aux_collision=plant_aux_collision,
            plant_kempe_bound1=plant_kempe_bound1,
            plant_peel_nonbip=plant_peel_nonbip,
        )
    if plant_split_private or plant_equitable:
        for deg_d in (3, 4):
            build_gd_star_and_audit(
                deg_d,
                plant_split_private=(plant_split_private and deg_d == 4),
                plant_equitable=(plant_equitable and deg_d == 3),
            )
    if plant_census_gap:
        verify_prong3_census_and_cubic(plant_census_gap=True)

    p1_star = verify_prong1_clique_and_star_duality(
        plant_clique_d1=plant_clique_d1,
        plant_unstar=plant_unstar,
    )
    p1_bip = verify_prong1_bipartite_and_crowns(
        plant_crown_collision=plant_crown_collision
    )
    p1_mob = verify_prong1_mobius_frobenius(
        plant_mod4=plant_mod4,
        plant_missing_spacer=plant_missing_spacer,
    )
    p2_aux = verify_prong2_auxiliary_and_peel(
        plant_aux_collision=plant_aux_collision,
        plant_kempe_bound1=plant_kempe_bound1,
        plant_peel_nonbip=plant_peel_nonbip,
    )
    p2_gd = [
        build_gd_star_and_audit(
            deg_d,
            plant_split_private=(plant_split_private and deg_d == 4),
            plant_equitable=(plant_equitable and deg_d == 3),
        )
        for deg_d in (3, 4, 5, 6)
    ]
    p3_cen = verify_prong3_census_and_cubic(plant_census_gap=plant_census_gap)

    return {
        'pod': 'vizing-total-coloring',
        'stage': 'S1.1',
        'zero_float_enforced': True,
        'planted_variants_count': 11,
        'prong1_clique_and_duality': p1_star,
        'prong1_bipartite_and_crowns': p1_bip,
        'prong1_mobius_frobenius': p1_mob,
        'prong2_auxiliary_and_peel': p2_aux,
        'prong2_gd_star_family': p2_gd,
        'prong3_census_and_cubic': p3_cen,
    }


def build_parser():
    """Build CLI parser with 1-letter short aliases for all 16 options."""
    parser = argparse.ArgumentParser(
        description='Verify the total-coloring theorems and the small-graph census.'
    )
    parser.add_argument(
        '-w',
        '--write-receipt',
        action='store_true',
        help='Write deterministic m1_receipt.json to --output.',
    )
    parser.add_argument(
        '-o',
        '--output',
        default=DEFAULT_RECEIPT,
        help='Receipt path for --write-receipt or --verify-receipt.',
    )
    parser.add_argument(
        '-v',
        '--verify-receipt',
        action='store_true',
        help='Verify committed m1_receipt.json matches live run.',
    )
    parser.add_argument(
        '-s',
        '--self-test',
        action='store_true',
        help='Run verification suite quietly without writing files.',
    )
    parser.add_argument(
        '-a',
        '--plant-clique-delta1',
        action='store_true',
        help='Plant 1: claim omega(T(G)) = Delta + 1 at Delta = 1 (K_2).',
    )
    parser.add_argument(
        '-b',
        '--plant-unstar-regular-lp',
        action='store_true',
        help='Plant 2: inject non-star-saturated column into M_8 LP basis.',
    )
    parser.add_argument(
        '-c',
        '--plant-crown-collision',
        action='store_true',
        help='Plant 3: replace transversal Latin square by (i+j) mod 4.',
    )
    parser.add_argument(
        '-d',
        '--plant-mobius-mod4',
        action='store_true',
        help='Plant 4: assert naive mod-4 chi_f(M_20) = 50/12 != 4.',
    )
    parser.add_argument(
        '-e',
        '--plant-mobius-missing-spacer',
        action='store_true',
        help='Plant 5: omit spoke-spacer B_1 across Mobius twist on M_12.',
    )
    parser.add_argument(
        '-f',
        '--plant-auxiliary-collision',
        action='store_true',
        help='Plant 6: collide matching edge color with center star in A_3.',
    )
    parser.add_argument(
        '-k',
        '--plant-kempe-bound1',
        action='store_true',
        help='Plant 7: claim universal <= 1 Kempe swap bound on A_3 (2, 1).',
    )
    parser.add_argument(
        '-g',
        '--plant-peel-nonbipartite',
        action='store_true',
        help='Plant 8: relax peel inequality < to <= (off-by-one on C_5).',
    )
    parser.add_argument(
        '-i',
        '--plant-kdelta-split-private',
        action='store_true',
        help='Plant 9: omit incidence conflicts to split private K_{3,4}.',
    )
    parser.add_argument(
        '-l',
        '--plant-gdstar-equitable',
        action='store_true',
        help='Plant 10: recolor vertex 0 on G_3^* to attempt spread 1.',
    )
    parser.add_argument(
        '-m',
        '--plant-census-gap-n6',
        action='store_true',
        help='Plant 11: use off-by-one palette Delta in n = 4 census.',
    )
    return parser


def main(argv=None):
    """CLI entrypoint returning 0 on clean pass and 1 on any failure."""
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        receipt = run_verification(
            plant_clique_d1=args.plant_clique_delta1,
            plant_unstar=args.plant_unstar_regular_lp,
            plant_crown_collision=args.plant_crown_collision,
            plant_mod4=args.plant_mobius_mod4,
            plant_missing_spacer=args.plant_mobius_missing_spacer,
            plant_aux_collision=args.plant_auxiliary_collision,
            plant_kempe_bound1=args.plant_kempe_bound1,
            plant_peel_nonbip=args.plant_peel_nonbipartite,
            plant_split_private=args.plant_kdelta_split_private,
            plant_equitable=args.plant_gdstar_equitable,
            plant_census_gap=args.plant_census_gap_n6,
        )
        rendered = cc.serialize_receipt(receipt)
        digest = hashlib.sha256(rendered.encode('utf-8')).hexdigest()
        if args.write_receipt:
            with open(args.output, 'w', encoding='utf-8') as handle:
                handle.write(rendered)
        if args.verify_receipt:
            with open(args.output, 'r', encoding='utf-8') as handle:
                stored_raw = handle.read()
            json.loads(
                stored_raw,
                parse_float=cc.reject_float,
                parse_constant=cc.reject_constant,
            )
            if stored_raw != rendered:
                raise ValueError('Stored m1_receipt.json mismatch')
        quiet = (
            args.self_test or args.verify_receipt or args.write_receipt
        )
        if not quiet:
            print(f'S1.1 verification PASS (sha256={digest[:16]})')
        return 0
    except Exception as exc:
        print(f'S1.1 verification FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
