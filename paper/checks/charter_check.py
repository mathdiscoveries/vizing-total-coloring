"""Exact total-coloring and fractional checks on nine calibration graphs.

Implements in pure exact integer and rational arithmetic (zero float,
zero complex, zero ast.Div):
1. Exact total-graph T(G) construction, clique-number verifier, and
   DSATUR backtracking k-total-coloring solver / certificate auditor.
2. Chetwynd-Hilton deficiency def(G) = sum_v (Delta(G) - d_G(v)),
   exact parity-conformability solver, and Hamilton-Hilton-Hind
   bipartite biconformability auditor.
3. Exact Fraction Phase-I/Phase-II simplex solver and primal-dual
   certificate verifier for the fractional total chromatic number
   chi_f''(G).
4. Deterministic calibration on C_5, K_3, K_4, K_5, K_6, Petersen P_10,
   K_{3,3}, K_{4,4}, and the Wagner / Mobius ladder M_8, plus five
   planted false variants exiting with code 1.
"""

# Standard Library
import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import os
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_RECEIPT = os.path.join(HERE, 's0_receipt.json')


def reject_float(token):
    """Reject any floating-point literal during JSON deserialization."""
    raise ValueError(f'Float token forbidden in zero-float JSON: {token!r}')


def reject_constant(token):
    """Reject NaN/Infinity constants during JSON deserialization."""
    raise ValueError(f'Constant token forbidden in JSON: {token!r}')


def frac_div(num_frac, den_frac):
    """Exact rational quotient without using ast.Div."""
    if den_frac == 0:
        raise ZeroDivisionError('Exact rational division by zero')
    return Fraction(
        num_frac.numerator * den_frac.denominator,
        num_frac.denominator * den_frac.numerator,
    )


def frac_str(val):
    """Canonical string representation 'p' or 'p/q' of a Fraction."""
    if val.denominator == 1:
        return str(val.numerator)
    return f'{val.numerator}/{val.denominator}'


def canonicalize_edges(num_vertices, edges):
    """Return sorted deduplicated undirected edges (u, v) with u < v."""
    cleaned = set()
    for u_raw, v_raw in edges:
        if not (0 <= u_raw < num_vertices and 0 <= v_raw < num_vertices):
            raise ValueError(f'Vertex out of range in edge {(u_raw, v_raw)}')
        if u_raw == v_raw:
            raise ValueError(f'Self-loop forbidden in simple graph: {u_raw}')
        pair = (u_raw, v_raw) if u_raw < v_raw else (v_raw, u_raw)
        cleaned.add(pair)
    return sorted(cleaned)


def compute_degrees_and_deficiency(num_vertices, edges, plant_bad_def=False):
    """Return (degrees, max_deg, deficiency) for a simple graph."""
    degs = [0] * num_vertices
    for u_v, w_v in edges:
        degs[u_v] += 1
        degs[w_v] += 1
    max_deg = max(degs) if num_vertices > 0 else 0
    if plant_bad_def:
        deficiency = num_vertices * max_deg - len(edges)
    else:
        deficiency = sum(max_deg - deg for deg in degs)
    return degs, max_deg, deficiency


def build_total_graph(num_vertices, edges, plant_missing_inc=False):
    """Build bitmask adjacency list of T(G) on V + E elements."""
    num_edges = len(edges)
    total_n = num_vertices + num_edges
    adj_masks = [0] * total_n
    for e_idx, (u_v, w_v) in enumerate(edges):
        e_node = num_vertices + e_idx
        adj_masks[u_v] |= 1 << w_v
        adj_masks[w_v] |= 1 << u_v
        if not plant_missing_inc:
            adj_masks[u_v] |= 1 << e_node
            adj_masks[e_node] |= 1 << u_v
            adj_masks[w_v] |= 1 << e_node
            adj_masks[e_node] |= 1 << w_v
    for idx_a in range(num_edges):
        u_a, w_a = edges[idx_a]
        node_a = num_vertices + idx_a
        for idx_b in range(idx_a + 1, num_edges):
            u_b, w_b = edges[idx_b]
            if u_a == u_b or u_a == w_b or w_a == u_b or w_a == w_b:
                node_b = num_vertices + idx_b
                adj_masks[node_a] |= 1 << node_b
                adj_masks[node_b] |= 1 << node_a
    return adj_masks


def verify_total_coloring(
    num_vertices, edges, coloring, max_colors, plant_missing_inc=False
):
    """Verify that coloring is a proper max_colors-total coloring of G."""
    total_n = num_vertices + len(edges)
    if len(coloring) != total_n:
        return False
    for color in coloring:
        if not isinstance(color, int) or not (0 <= color < max_colors):
            return False
    adj_masks = build_total_graph(
        num_vertices, edges, plant_missing_inc=plant_missing_inc
    )
    for idx_x in range(total_n):
        mask = adj_masks[idx_x]
        while mask:
            lsb = mask & -mask
            idx_y = lsb.bit_length() - 1
            mask ^= lsb
            if idx_y > idx_x and coloring[idx_x] == coloring[idx_y]:
                return False
    return True


def solve_k_total_coloring(
    num_vertices, edges, num_colors, plant_missing_inc=False
):
    """Exact DSATUR backtracking solver for k-total-coloring on T(G)."""
    total_n = num_vertices + len(edges)
    if total_n == 0:
        return []
    if num_colors <= 0:
        return None
    adj_masks = build_total_graph(
        num_vertices, edges, plant_missing_inc=plant_missing_inc
    )
    degs, _, _ = compute_degrees_and_deficiency(num_vertices, edges)
    colors = [-1] * total_n

    if not plant_missing_inc and num_vertices > 0:
        hub = max(range(num_vertices), key=lambda v_i: degs[v_i])
        star_clique = [hub] + [
            num_vertices + e_i
            for e_i, (u_v, w_v) in enumerate(edges)
            if u_v == hub or w_v == hub
        ]
        if len(star_clique) > num_colors:
            return None
        for c_idx, node in enumerate(star_clique):
            colors[node] = c_idx

    uncolored = [idx for idx in range(total_n) if colors[idx] == -1]
    deg_t = [adj_masks[idx].bit_count() for idx in range(total_n)]
    all_color_mask = (1 << num_colors) - 1

    def backtrack():
        if not uncolored:
            return True
        best_pos = -1
        best_node = -1
        best_sat = -1
        best_deg = -1
        best_forbid = 0
        for pos, node in enumerate(uncolored):
            forbid = 0
            nbrs = adj_masks[node]
            while nbrs:
                lsb = nbrs & -nbrs
                nbr = lsb.bit_length() - 1
                nbrs ^= lsb
                c_val = colors[nbr]
                if c_val >= 0:
                    forbid |= 1 << c_val
            sat = forbid.bit_count()
            if sat == num_colors:
                return False
            if sat > best_sat or (sat == best_sat and deg_t[node] > best_deg):
                best_pos = pos
                best_node = node
                best_sat = sat
                best_deg = deg_t[node]
                best_forbid = forbid

        uncolored[best_pos] = uncolored[-1]
        uncolored.pop()
        avail = all_color_mask & ~best_forbid
        while avail:
            lsb = avail & -avail
            c_val = lsb.bit_length() - 1
            avail ^= lsb
            colors[best_node] = c_val
            if backtrack():
                return True
            colors[best_node] = -1
        uncolored.append(best_node)
        uncolored[-1], uncolored[best_pos] = uncolored[best_pos], uncolored[-1]
        return False

    if backtrack():
        return colors
    return None


def exact_total_chromatic_number(
    num_vertices,
    edges,
    plant_missing_inc=False,
    plant_type1_k4=False,
):
    """Compute exact chi''(G) together with a verified optimal coloring."""
    if plant_type1_k4 and num_vertices == 4 and len(edges) == 6:
        return 4, [0] * (num_vertices + len(edges))
    _, max_deg, _ = compute_degrees_and_deficiency(num_vertices, edges)
    lower = 1 if plant_missing_inc else max_deg + 1
    for k_col in range(lower, num_vertices + len(edges) + 2):
        witness = solve_k_total_coloring(
            num_vertices, edges, k_col, plant_missing_inc=plant_missing_inc
        )
        if witness is not None:
            return k_col, witness
    raise RuntimeError('Failed to color finite total graph')


def check_conformability(
    num_vertices,
    edges,
    plant_bad_def=False,
    plant_inverted_parity=False,
):
    """Exact Chetwynd-Hilton (Delta+1)-conformability solver."""
    _, max_deg, deficiency = compute_degrees_and_deficiency(
        num_vertices, edges, plant_bad_def=plant_bad_def
    )
    num_classes = max_deg + 1
    adj_v = [0] * num_vertices
    for u_v, w_v in edges:
        adj_v[u_v] |= 1 << w_v
        adj_v[w_v] |= 1 << u_v

    class_masks = [0] * num_classes
    class_sizes = [0] * num_classes
    assign = [-1] * num_vertices

    def search_v(v_idx):
        if v_idx == num_vertices:
            if plant_inverted_parity:
                bad_parity = sum(
                    1 for sz in class_sizes if (sz % 2) == (num_vertices % 2)
                )
            else:
                bad_parity = sum(
                    1 for sz in class_sizes if (sz % 2) != (num_vertices % 2)
                )
            return bad_parity <= deficiency
        used_empty = False
        for c_idx in range(num_classes):
            if class_sizes[c_idx] == 0:
                if used_empty:
                    continue
                used_empty = True
            if (class_masks[c_idx] & adj_v[v_idx]) == 0:
                class_masks[c_idx] |= 1 << v_idx
                class_sizes[c_idx] += 1
                assign[v_idx] = c_idx
                if search_v(v_idx + 1):
                    return True
                assign[v_idx] = -1
                class_sizes[c_idx] -= 1
                class_masks[c_idx] ^= 1 << v_idx
        return False

    found = search_v(0)
    witness = list(assign) if found else None
    return found, deficiency, witness


def bipartition_sides(num_vertices, edges):
    """Return (side_a_mask, side_b_mask) if bipartite, else None."""
    adj = [[] for _ in range(num_vertices)]
    for u_v, w_v in edges:
        adj[u_v].append(w_v)
        adj[w_v].append(u_v)
    side = [-1] * num_vertices
    for start in range(num_vertices):
        if side[start] != -1:
            continue
        side[start] = 0
        queue = [start]
        q_pos = 0
        while q_pos < len(queue):
            cur = queue[q_pos]
            q_pos += 1
            for nbr in adj[cur]:
                if side[nbr] == -1:
                    side[nbr] = 1 - side[cur]
                    queue.append(nbr)
                elif side[nbr] == side[cur]:
                    return None
    mask_a = sum((1 << idx) for idx in range(num_vertices) if side[idx] == 0)
    mask_b = sum((1 << idx) for idx in range(num_vertices) if side[idx] == 1)
    return mask_a, mask_b


def check_bipartite_biconformability(num_vertices, edges):
    """Check Hamilton-Hilton-Hind biconformability on bipartite graphs.

    In any (Delta+1)-total coloring of a bipartite graph G = (A u B, E),
    each color class I_c = S_c u M_c has |M_c| <= min(|A\\S_c|, |B\\S_c|),
    leaving at least ||A\\S_c| - |B\\S_c|| vertices uncovered by I_c, so
    sum_{c=1}^{Delta+1} ||A\\S_c| - |B\\S_c|| <= def(G).
    """
    bip = bipartition_sides(num_vertices, edges)
    if bip is None:
        return None
    mask_a, mask_b = bip
    size_a = mask_a.bit_count()
    size_b = mask_b.bit_count()
    _, max_deg, deficiency = compute_degrees_and_deficiency(
        num_vertices, edges
    )
    num_classes = max_deg + 1
    adj_v = [0] * num_vertices
    for u_v, w_v in edges:
        adj_v[u_v] |= 1 << w_v
        adj_v[w_v] |= 1 << u_v

    class_masks = [0] * num_classes

    def search_bi(v_idx):
        if v_idx == num_vertices:
            imbalance = 0
            for c_mask in class_masks:
                rem_a = size_a - (c_mask & mask_a).bit_count()
                rem_b = size_b - (c_mask & mask_b).bit_count()
                imbalance += abs(rem_a - rem_b)
            return imbalance <= deficiency
        used_empty = False
        for c_idx in range(num_classes):
            if class_masks[c_idx] == 0:
                if used_empty:
                    continue
                used_empty = True
            if (class_masks[c_idx] & adj_v[v_idx]) == 0:
                class_masks[c_idx] |= 1 << v_idx
                if search_bi(v_idx + 1):
                    return True
                class_masks[c_idx] ^= 1 << v_idx
        return False

    return search_bi(0)


def enumerate_total_matchings(num_vertices, edges):
    """Enumerate all total matchings (s_mask, e_mask) of G."""
    adj_v = [0] * num_vertices
    for u_v, w_v in edges:
        adj_v[u_v] |= 1 << w_v
        adj_v[w_v] |= 1 << u_v

    indep_sets = []

    def gen_indep(v_idx, cur_mask):
        if v_idx == num_vertices:
            indep_sets.append(cur_mask)
            return
        gen_indep(v_idx + 1, cur_mask)
        if (adj_v[v_idx] & cur_mask) == 0:
            gen_indep(v_idx + 1, cur_mask | (1 << v_idx))

    gen_indep(0, 0)
    results = []
    for s_mask in indep_sets:
        avail_edges = [
            e_idx
            for e_idx, (u_v, w_v) in enumerate(edges)
            if ((s_mask >> u_v) & 1) == 0 and ((s_mask >> w_v) & 1) == 0
        ]

        def gen_match(pos, used_v, e_mask):
            if pos == len(avail_edges):
                results.append((s_mask, e_mask))
                return
            gen_match(pos + 1, used_v, e_mask)
            e_idx = avail_edges[pos]
            u_v, w_v = edges[e_idx]
            if ((used_v >> u_v) & 1) == 0 and ((used_v >> w_v) & 1) == 0:
                gen_match(
                    pos + 1,
                    used_v | (1 << u_v) | (1 << w_v),
                    e_mask | (1 << e_idx),
                )

        gen_match(0, s_mask, 0)
    return results


def solve_fractional_total_lp_exact(num_vertices, edges):
    """Exact two-phase Bland-rule Fraction simplex solver for chi_f''(G)."""
    all_tms = enumerate_total_matchings(num_vertices, edges)
    combined = sorted(
        [(s_m | (e_m << num_vertices), s_m, e_m) for s_m, e_m in all_tms],
        key=lambda item: item[0].bit_count(),
        reverse=True,
    )
    maximal = []
    kept_masks = []
    for full_m, s_m, e_m in combined:
        if not any((full_m & km) == full_m for km in kept_masks):
            kept_masks.append(full_m)
            maximal.append((s_m, e_m))

    rows = num_vertices + len(edges)
    cols_k = len(maximal)
    total_cols = cols_k + 2 * rows
    tab = [[Fraction(0)] * (total_cols + 1) for _ in range(rows + 1)]
    basis = [cols_k + rows + r_i for r_i in range(rows)]

    for r_i in range(rows):
        for c_j, (s_m, e_m) in enumerate(maximal):
            bit = (
                (s_m >> r_i) & 1
                if r_i < num_vertices
                else (e_m >> (r_i - num_vertices)) & 1
            )
            if bit:
                tab[r_i][c_j] = Fraction(1)
        tab[r_i][cols_k + r_i] = Fraction(-1)
        tab[r_i][cols_k + rows + r_i] = Fraction(1)
        tab[r_i][total_cols] = Fraction(1)

    for c_j in range(cols_k + rows):
        col_sum = Fraction(0)
        for r_i in range(rows):
            col_sum += tab[r_i][c_j]
        tab[rows][c_j] = -col_sum
    tab[rows][total_cols] = Fraction(-rows)

    def pivot(piv_r, piv_c):
        piv_val = tab[piv_r][piv_c]
        inv_val = frac_div(Fraction(1), piv_val)
        row_p = tab[piv_r]
        for idx_c in range(total_cols + 1):
            row_p[idx_c] = row_p[idx_c] * inv_val
        for idx_r in range(rows + 1):
            if idx_r == piv_r:
                continue
            factor = tab[idx_r][piv_c]
            if factor != 0:
                row_r = tab[idx_r]
                for idx_c in range(total_cols + 1):
                    row_r[idx_c] -= factor * row_p[idx_c]
        basis[piv_r] = piv_c

    def run_bland(col_limit):
        while True:
            enter_c = -1
            for idx_c in range(col_limit):
                if tab[rows][idx_c] < 0:
                    enter_c = idx_c
                    break
            if enter_c == -1:
                break
            leave_r = -1
            best_ratio = None
            for idx_r in range(rows):
                coeff = tab[idx_r][enter_c]
                if coeff > 0:
                    ratio = frac_div(tab[idx_r][total_cols], coeff)
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (
                            ratio == best_ratio
                            and basis[idx_r] < basis[leave_r]
                        )
                    ):
                        best_ratio = ratio
                        leave_r = idx_r
            if leave_r == -1:
                raise RuntimeError('Unbounded primal LP in fractional total')
            pivot(leave_r, enter_c)

    run_bland(cols_k + rows)
    if tab[rows][total_cols] != 0:
        raise RuntimeError('Infeasible Phase-I LP in fractional total')

    for idx_r in range(rows):
        if basis[idx_r] >= cols_k + rows:
            for idx_c in range(cols_k + rows):
                if tab[idx_r][idx_c] != 0:
                    pivot(idx_r, idx_c)
                    break

    costs = [
        Fraction(1) if idx_c < cols_k else Fraction(0)
        for idx_c in range(cols_k + rows)
    ]
    for idx_c in range(cols_k + rows):
        red = costs[idx_c]
        for idx_r in range(rows):
            if basis[idx_r] < cols_k + rows:
                red -= costs[basis[idx_r]] * tab[idx_r][idx_c]
        tab[rows][idx_c] = red
    obj_val = Fraction(0)
    for idx_r in range(rows):
        if basis[idx_r] < cols_k + rows:
            obj_val -= costs[basis[idx_r]] * tab[idx_r][total_cols]
    tab[rows][total_cols] = obj_val

    run_bland(cols_k + rows)
    primal_witness = []
    for idx_r in range(rows):
        b_col = basis[idx_r]
        w_val = tab[idx_r][total_cols]
        if b_col < cols_k and w_val > 0:
            s_m, e_m = maximal[b_col]
            primal_witness.append((s_m, e_m, w_val))
    return -tab[rows][total_cols], primal_witness


def verify_primal_dual_fractional(
    num_vertices, edges, primal_terms, dual_weights, all_tms=None
):
    """Verify strong LP duality for chi_f''(G) in exact Fraction arithmetic."""
    adj_t = build_total_graph(num_vertices, edges)
    total_n = num_vertices + len(edges)
    if len(dual_weights) != total_n:
        return False, Fraction(0)
    if any(w_y < 0 for w_y in dual_weights):
        return False, Fraction(0)

    cover = [Fraction(0)] * total_n
    primal_sum = Fraction(0)
    for s_mask, e_mask, weight in primal_terms:
        if weight <= 0:
            return False, Fraction(0)
        full_mask = s_mask | (e_mask << num_vertices)
        for idx_x in range(total_n):
            if (full_mask >> idx_x) & 1:
                if adj_t[idx_x] & full_mask:
                    return False, Fraction(0)
                cover[idx_x] += weight
        primal_sum += weight

    if any(cov < 1 for cov in cover):
        return False, Fraction(0)

    tms = (
        all_tms
        if all_tms is not None
        else enumerate_total_matchings(num_vertices, edges)
    )
    for s_mask, e_mask in tms:
        dual_dot = Fraction(0)
        for v_i in range(num_vertices):
            if (s_mask >> v_i) & 1:
                dual_dot += dual_weights[v_i]
        for e_i in range(len(edges)):
            if (e_mask >> e_i) & 1:
                dual_dot += dual_weights[num_vertices + e_i]
        if dual_dot > 1:
            return False, Fraction(0)

    dual_sum = sum(dual_weights, Fraction(0))
    if primal_sum != dual_sum:
        return False, Fraction(0)
    return True, primal_sum


def coloring_to_primal_terms(num_vertices, num_edges, coloring, num_colors):
    """Convert an integral k-total coloring into unit-weight primal terms."""
    terms = []
    for c_val in range(num_colors):
        s_mask = 0
        e_mask = 0
        for v_i in range(num_vertices):
            if coloring[v_i] == c_val:
                s_mask |= 1 << v_i
        for e_i in range(num_edges):
            if coloring[num_vertices + e_i] == c_val:
                e_mask |= 1 << e_i
        if s_mask or e_mask:
            terms.append((s_mask, e_mask, Fraction(1)))
    return terms


def build_calibration_suite():
    """Construct the nine Stage S0 calibration benchmarks."""
    petersen_edges = canonicalize_edges(
        10,
        [
            (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
            (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
            (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        ],
    )
    m8_edges = canonicalize_edges(
        8,
        [(idx, (idx + 1) % 8) for idx in range(8)]
        + [(idx, idx + 4) for idx in range(4)],
    )
    return [
        (
            'C5_odd_cycle',
            5,
            canonicalize_edges(5, [(idx, (idx + 1) % 5) for idx in range(5)]),
            Fraction(10, 3),
            4,
            False,
        ),
        (
            'K3_odd_clique',
            3,
            canonicalize_edges(3, itertools.combinations(range(3), 2)),
            Fraction(3, 1),
            3,
            True,
        ),
        (
            'K4_even_clique',
            4,
            canonicalize_edges(4, itertools.combinations(range(4), 2)),
            Fraction(5, 1),
            5,
            False,
        ),
        (
            'K5_odd_clique',
            5,
            canonicalize_edges(5, itertools.combinations(range(5), 2)),
            Fraction(5, 1),
            5,
            True,
        ),
        (
            'K6_even_clique',
            6,
            canonicalize_edges(6, itertools.combinations(range(6), 2)),
            Fraction(7, 1),
            7,
            False,
        ),
        (
            'Petersen_P10_snark',
            10,
            petersen_edges,
            Fraction(4, 1),
            4,
            True,
        ),
        (
            'K3_3_bipartite',
            6,
            canonicalize_edges(
                6, [(u_i, 3 + v_j) for u_i in range(3) for v_j in range(3)]
            ),
            Fraction(5, 1),
            5,
            False,
        ),
        (
            'K4_4_bipartite',
            8,
            canonicalize_edges(
                8, [(u_i, 4 + v_j) for u_i in range(4) for v_j in range(4)]
            ),
            Fraction(6, 1),
            6,
            True,
        ),
        (
            'Wagner_M8_mobius',
            8,
            m8_edges,
            Fraction(4, 1),
            5,
            True,
        ),
    ]


def dual_certificate_for_benchmark(
    name, num_v, num_e, max_deg, plant_weak_lp=False
):
    """Construct exact dual weight vector y on V u E for each benchmark."""
    if plant_weak_lp and name == 'C5_odd_cycle':
        return [Fraction(3, 10)] * (num_v + num_e)
    if name == 'C5_odd_cycle':
        return [Fraction(1, 3)] * (num_v + num_e)
    if name in ('K4_even_clique', 'K6_even_clique'):
        half_r = num_v // 2
        return [Fraction(1, half_r)] * (num_v + num_e)
    if name in ('K3_3_bipartite', 'K4_4_bipartite'):
        return [Fraction(1, max_deg)] * (num_v + num_e)
    return (
        [Fraction(1, num_v)] * num_v
        + [Fraction(2, num_v)] * num_e
    )


def m8_half_integral_primal_terms(edges):
    """Construct the 8 cyclic shifts of {3,5} u {{0,4},{1,2},{6,7}} on M_8."""
    edge_index = {pair: idx for idx, pair in enumerate(edges)}
    terms = []
    for shift in range(8):
        s_mask = (1 << ((3 + shift) % 8)) | (1 << ((5 + shift) % 8))
        e_mask = 0
        for u_raw, w_raw in ((0, 4), (1, 2), (6, 7)):
            u_s = (u_raw + shift) % 8
            w_s = (w_raw + shift) % 8
            pair = (u_s, w_s) if u_s < w_s else (w_s, u_s)
            e_mask |= 1 << edge_index[pair]
        terms.append((s_mask, e_mask, Fraction(1, 2)))
    return terms


def run_calibration(
    plant_missing_inc=False,
    plant_bad_def=False,
    plant_inverted_parity=False,
    plant_weak_lp=False,
    plant_type1_k4=False,
):
    """Run all Stage S0 calibration checks and return deterministic receipt."""
    suite = build_calibration_suite()
    records = []
    simplex_names = {
        'C5_odd_cycle',
        'K3_odd_clique',
        'K4_even_clique',
        'K5_odd_clique',
        'K3_3_bipartite',
    }

    for name, num_v, edges, exp_chif, exp_chi, exp_conf in suite:
        _, max_deg, deficiency = compute_degrees_and_deficiency(
            num_v, edges, plant_bad_def=plant_bad_def
        )
        chi_val, col_wit = exact_total_chromatic_number(
            num_v,
            edges,
            plant_missing_inc=plant_missing_inc,
            plant_type1_k4=plant_type1_k4,
        )
        if not verify_total_coloring(num_v, edges, col_wit, chi_val):
            raise ValueError(f'{name}: invalid total coloring certificate')
        if chi_val != exp_chi:
            raise ValueError(
                f'{name}: chi_total={chi_val} != expected {exp_chi}'
            )

        conf_ok, def_val, _ = check_conformability(
            num_v,
            edges,
            plant_bad_def=plant_bad_def,
            plant_inverted_parity=plant_inverted_parity,
        )
        expected_def = sum(
            max_deg - deg
            for deg in compute_degrees_and_deficiency(num_v, edges)[0]
        )
        if def_val != expected_def:
            raise ValueError(
                f'{name}: deficiency={def_val} != expected {expected_def}'
            )
        if conf_ok != exp_conf:
            raise ValueError(
                f'{name}: conformable={conf_ok} != expected {exp_conf}'
            )

        biconf = check_bipartite_biconformability(num_v, edges)
        all_tms = enumerate_total_matchings(num_v, edges)
        alpha_t = max(
            (s_m.bit_count() + e_m.bit_count()) for s_m, e_m in all_tms
        )

        if name in simplex_names:
            lp_opt, primal_terms = solve_fractional_total_lp_exact(
                num_v, edges
            )
            if lp_opt != exp_chif:
                raise ValueError(
                    f'{name}: simplex chi_f={lp_opt} != {exp_chif}'
                )
        elif name == 'Wagner_M8_mobius':
            primal_terms = m8_half_integral_primal_terms(edges)
        else:
            primal_terms = coloring_to_primal_terms(
                num_v, len(edges), col_wit, chi_val
            )

        dual_y = dual_certificate_for_benchmark(
            name, num_v, len(edges), max_deg, plant_weak_lp=plant_weak_lp
        )
        pd_ok, pd_val = verify_primal_dual_fractional(
            num_v, edges, primal_terms, dual_y, all_tms=all_tms
        )
        if not pd_ok or pd_val != exp_chif:
            raise ValueError(
                f'{name}: primal-dual fractional check failed ({pd_val})'
            )

        records.append({
            'name': name,
            'num_vertices': num_v,
            'num_edges': len(edges),
            'max_degree': max_deg,
            'deficiency': def_val,
            'total_matching_count': len(all_tms),
            'alpha_total_graph': alpha_t,
            'conformable': conf_ok,
            'biconformable': biconf,
            'chi_f_total': frac_str(pd_val),
            'chi_total': chi_val,
            'tcc_type': chi_val - max_deg,
            'integrality_gap': frac_str(Fraction(chi_val) - pd_val),
            'optimal_coloring': col_wit,
        })

    k44_rec = next(rec for rec in records if rec['name'] == 'K4_4_bipartite')
    k44_sep = (
        k44_rec['conformable'] is True and k44_rec['biconformable'] is False
    )
    if not k44_sep:
        raise ValueError('K4_4 conformable vs biconformable separation failed')

    return {
        'pod': 'vizing-total-coloring',
        'stage': 'S0',
        'zero_float_enforced': True,
        'benchmark_count': len(records),
        'benchmarks': records,
    }


def serialize_receipt(payload):
    """Serialize receipt deterministically with allow_nan=False."""
    dumped = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False)
    return dumped + '\n'


def build_parser():
    """Build CLI parser with 1-letter short flags for every option."""
    parser = argparse.ArgumentParser(
        description='Stage S0 calibration verifier for vizing-total-coloring.'
    )
    parser.add_argument(
        '-w',
        '--write-receipt',
        action='store_true',
        help='Write deterministic s0_receipt.json to --output.',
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
        help='Verify committed receipt matches live deterministic run.',
    )
    parser.add_argument(
        '-s',
        '--self-test',
        action='store_true',
        help='Run calibration suite without touching files on disk.',
    )
    parser.add_argument(
        '-p',
        '--plant-missing-incidence',
        action='store_true',
        help='Planted false variant 1: omit vertex-edge conflicts in T(G).',
    )
    parser.add_argument(
        '-d',
        '--plant-bad-deficiency',
        action='store_true',
        help='Planted false variant 2: omit factor 2 in handshaking def(G).',
    )
    parser.add_argument(
        '-c',
        '--plant-inverted-parity',
        action='store_true',
        help='Planted false variant 3: invert Chetwynd-Hilton parity test.',
    )
    parser.add_argument(
        '-f',
        '--plant-weak-lp-bound',
        action='store_true',
        help='Planted false variant 4: corrupt C_5 dual LP certificate.',
    )
    parser.add_argument(
        '-k',
        '--plant-type1-even-clique',
        action='store_true',
        help='Planted false variant 5: falsely claim K_4 is Type 1.',
    )
    return parser


def main(argv=None):
    """CLI entrypoint returning 0 on clean pass and 1 on any failure."""
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        receipt = run_calibration(
            plant_missing_inc=args.plant_missing_incidence,
            plant_bad_def=args.plant_bad_deficiency,
            plant_inverted_parity=args.plant_inverted_parity,
            plant_weak_lp=args.plant_weak_lp_bound,
            plant_type1_k4=args.plant_type1_even_clique,
        )
        rendered = serialize_receipt(receipt)
        digest = hashlib.sha256(rendered.encode('utf-8')).hexdigest()
        if args.write_receipt:
            with open(args.output, 'w', encoding='utf-8') as handle:
                handle.write(rendered)
        if args.verify_receipt:
            with open(args.output, 'r', encoding='utf-8') as handle:
                stored_raw = handle.read()
            json.loads(
                stored_raw,
                parse_float=reject_float,
                parse_constant=reject_constant,
            )
            if stored_raw != rendered:
                raise ValueError('Stored receipt differs from live run')
        quiet = (
            args.self_test or args.verify_receipt or args.write_receipt
        )
        if not quiet:
            print(f'S0 calibration PASS (sha256={digest[:16]})')
        return 0
    except Exception as exc:
        print(f'S0 calibration FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
