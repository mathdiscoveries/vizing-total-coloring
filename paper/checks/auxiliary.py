"""Auxiliary-class census and Kempe-distance check (prop:auxcensus).

Standard library only, exact integer arithmetic. It re-runs the enumerator
`m1_verify.py` (a byte-identical copy of the finding's enumerator, kept next to
this script; it imports its sibling `charter_check.py`, also copied here) for
the ten strata of the auxiliary class with D <= 5. It then checks, with its own
code:

* its own enumeration of the labeled edge-maximal members with p = 1 agrees with
  the imported one;
* an unrestricted breadth-first search over single Kempe chain changes (every
  component of every pair of colors) gives the exact distance to a coloring
  rainbow on J for every star-fixed proper (D+1)-edge coloring at (3,2,1),
  (4,3,1) and (5,4,1); every coloring must reach a rainbow one;
* at (4,2,2), for each of the two edges of M taken as x1y1, the peeling of
  Lemma 27 for every maximal matching M1', and the existence of a matching of
  H - v0 containing x1y1 and not e2 that covers every vertex of degree 4 in H.

Run from any directory (every path is resolved from this file's folder):

  python3 checks/auxiliary.py

Python 3.10 or newer is required (`int.bit_count`).

The function `kempe_bfs_on_graph` is copied from the earlier manuscript's
recompute.py, with the reachability assertion added.
"""
from __future__ import annotations

from collections import deque
import importlib.util
import itertools
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent


def load_m1():
    sys.path.insert(0, str(HERE))
    spec = importlib.util.spec_from_file_location('m1_verify', HERE / 'm1_verify.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def kempe_bfs_on_graph(n_verts, edges, j_indices, d_colors):
    """Return exact star-fixed Kempe-distance histogram for proper d-colorings."""
    m = len(edges)
    adj_inc = [[] for _ in range(n_verts)]
    for idx, (u, v) in enumerate(edges):
        adj_inc[u].append(idx)
        adj_inc[v].append(idx)
    # Fix colors of edges incident to vertex 0 to 0, 1, ..., s-1
    star_edges = [idx for idx, (u, v) in enumerate(edges) if u == 0 or v == 0]
    s_deg = len(star_edges)
    fixed = {star_edges[i]: i for i in range(s_deg)}
    col = [-1] * m
    used = [set() for _ in range(n_verts)]
    for idx, c in fixed.items():
        u, v = edges[idx]
        col[idx] = c
        used[u].add(c)
        used[v].add(c)
    free_edges = [i for i in range(m) if i not in fixed]
    all_cols = []

    def bt(pos):
        if pos == len(free_edges):
            all_cols.append(tuple(col))
            return
        idx = free_edges[pos]
        u, v = edges[idx]
        for c in range(d_colors):
            if c not in used[u] and c not in used[v]:
                col[idx] = c
                used[u].add(c)
                used[v].add(c)
                bt(pos + 1)
                used[u].remove(c)
                used[v].remove(c)
                col[idx] = -1

    bt(0)

    def canon(state):
        # Canonicalize by permuting colors so star edges take 0..s-1 and remaining
        # colors appear in first-seen order across non-star edges
        perm = {}
        for i, idx in enumerate(star_edges):
            perm[state[idx]] = i
        nxt = s_deg
        for c in range(d_colors):
            if c not in perm:
                perm[c] = nxt
                nxt += 1
        # Try all permutations of the d_colors - s_deg non-star colors
        rem_cols = [c for c in range(d_colors) if c not in {state[i] for i in star_edges}]
        best = None
        for p in itertools.permutations(rem_cols):
            mp = {state[star_edges[i]]: i for i in range(s_deg)}
            for k_i, rc in enumerate(p):
                mp[rc] = s_deg + k_i
            cand = tuple(mp[x] for x in state)
            if best is None or cand < best:
                best = cand
        return best

    def kempe_neighbors(state):
        out = set()
        for a in range(d_colors):
            for b in range(a + 1, d_colors):
                seen = set()
                for e_idx in range(m):
                    if state[e_idx] not in (a, b) or e_idx in seen:
                        continue
                    comp = set()
                    q = deque([e_idx])
                    while q:
                        cur = q.popleft()
                        if cur in comp:
                            continue
                        comp.add(cur)
                        u, v = edges[cur]
                        for nb in adj_inc[u] + adj_inc[v]:
                            if nb not in comp and state[nb] in (a, b):
                                q.append(nb)
                    seen |= comp
                    nxt = list(state)
                    for ce in comp:
                        nxt[ce] = b if state[ce] == a else a
                    out.add(canon(tuple(nxt)))
        return out

    canon_map = {}
    for st in all_cols:
        cs = canon(st)
        canon_map[cs] = canon_map.get(cs, 0) + 1

    # Reverse multi-source BFS from rainbow canonical states
    dist = {}
    q = deque()
    for cs in canon_map:
        if len({cs[i] for i in j_indices}) == len(j_indices):
            dist[cs] = 0
            q.append(cs)
    # Build undirected adjacency on canonical states
    graph_adj = {cs: set() for cs in canon_map}
    for cs in canon_map:
        for nb in kempe_neighbors(cs):
            if nb in graph_adj:
                graph_adj[cs].add(nb)
                graph_adj[nb].add(cs)
    while q:
        cur = q.popleft()
        for nb in graph_adj[cur]:
            if nb not in dist:
                dist[nb] = dist[cur] + 1
                q.append(nb)
    unreached = [cs for cs in canon_map if cs not in dist]
    assert not unreached, f'{len(unreached)} colorings reach no rainbow one'
    hist = {}
    for cs, mult in canon_map.items():
        d_val = dist[cs]
        hist[d_val] = hist.get(d_val, 0) + mult
    return hist, len(all_cols)


def verify_auxiliary_kempe_and_m2():
    """Verify auxCexGraph, (3,2,1) Kempe histogram, and (4,2,2) peel stats."""
    # 1. All 5 labeled maximal graphs on (D=3, s=2, p=1)
    base_edges = [(0, 1), (0, 2), (3, 4)]
    cand = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
    maximal_321 = []
    for mask in range(1 << len(cand)):
        es = list(base_edges) + [cand[i] for i in range(len(cand)) if (mask >> i) & 1]
        deg = [0] * 5
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        if max(deg) > 3:
            continue
        is_max = True
        for i, (u, v) in enumerate(cand):
            if not ((mask >> i) & 1) and deg[u] < 3 and deg[v] < 3:
                is_max = False
                break
        if is_max:
            maximal_321.append(es)
    assert len(maximal_321) == 5

    total_hist = {0: 0, 1: 0, 2: 0}
    total_sf = 0
    for es in maximal_321:
        h, cnt = kempe_bfs_on_graph(5, es, [0, 1, 2], 4)
        total_sf += cnt
        for k_d, v_c in h.items():
            total_hist[k_d] = total_hist.get(k_d, 0) + v_c
    assert total_sf == 76
    assert total_hist == {0: 40, 1: 32, 2: 4}
    # Full colorings = 4 * 3 * star-fixed (since 2 star edges have 4*3 = 12 ordered colors)
    full_hist = {k_d: v_c * 12 for k_d, v_c in total_hist.items()}
    assert sum(full_hist.values()) == 912
    assert full_hist == {0: 480, 1: 384, 2: 48}

    # Explicit auxCexGraph check
    cex_edges = [(0, 1), (0, 2), (3, 4), (1, 3), (1, 4), (2, 3), (2, 4)]
    psi = (0, 1, 0, 2, 3, 3, 2)
    assert len({psi[0], psi[1], psi[2]}) == 2  # Not rainbow on J
    # Verify 0 one-step Kempe flips make J rainbow
    adj_inc = [[] for _ in range(5)]
    for idx, (u, v) in enumerate(cex_edges):
        adj_inc[u].append(idx)
        adj_inc[v].append(idx)

    def flip_comp(state, a, b, start_v):
        comp = set()
        q = deque()
        for e_i in adj_inc[start_v]:
            if state[e_i] in (a, b):
                q.append(e_i)
        while q:
            cur = q.popleft()
            if cur in comp:
                continue
            comp.add(cur)
            u, v = cex_edges[cur]
            for nb in adj_inc[u] + adj_inc[v]:
                if nb not in comp and state[nb] in (a, b):
                    q.append(nb)
        nxt = list(state)
        for e_i in comp:
            nxt[e_i] = b if state[e_i] == a else a
        return tuple(nxt)

    one_step_hits = 0
    for a in range(4):
        for b in range(a + 1, 4):
            for v in range(5):
                nxt = flip_comp(psi, a, b, v)
                if len({nxt[0], nxt[1], nxt[2]}) == 3:
                    one_step_hits += 1
    assert one_step_hits == 0
    step1 = flip_comp(psi, 1, 2, 0)
    step2 = flip_comp(step1, 0, 1, 0)
    assert step2 == (1, 2, 0, 2, 3, 3, 1)
    assert len({step2[0], step2[1], step2[2]}) == 3

    return total_hist, full_hist


def labeled_maximal(deg_d, s_cnt, p_cnt):
    """Labeled edge-maximal members of A_D with center 0 of degree s_cnt.

    J is the star (0, 1), ..., (0, s) and the matching edges (s+1, s+2), ...;
    every other edge joins two vertices other than 0, and the graph is
    edge-maximal under the degree bound D.
    """
    num_v = 1 + s_cnt + 2 * p_cnt
    j_edges = [(0, i) for i in range(1, s_cnt + 1)]
    j_edges += [(s_cnt + 1 + 2 * i, s_cnt + 2 + 2 * i) for i in range(p_cnt)]
    cand = [(u, v) for u in range(1, num_v) for v in range(u + 1, num_v)
            if (u, v) not in j_edges]
    out = []
    for mask in range(1 << len(cand)):
        extra = [cand[i] for i in range(len(cand)) if mask >> i & 1]
        deg = [0] * num_v
        for u, v in j_edges + extra:
            deg[u] += 1
            deg[v] += 1
        if max(deg) > deg_d:
            continue
        if any(not mask >> i & 1 and deg[u] < deg_d and deg[v] < deg_d
               for i, (u, v) in enumerate(cand)):
            continue
        out.append(j_edges + extra)
    return out


def kempe_histograms(m1):
    """Exact Kempe-distance histograms over all star-fixed colorings, p = 1."""
    out = {}
    for deg_d, s_cnt in ((3, 2), (4, 3), (5, 4)):
        graphs = labeled_maximal(deg_d, s_cnt, 1)
        theirs = m1.enumerate_labeled_maximal_auxiliary(deg_d, s_cnt, 1)
        assert sorted(map(sorted, graphs)) == sorted(map(sorted, theirs))
        hist, total = {}, 0
        for edges in graphs:
            h, cnt = kempe_bfs_on_graph(1 + s_cnt + 2, edges,
                                        list(range(s_cnt + 1)), deg_d + 1)
            total += cnt
            for d_val, mult in h.items():
                hist[d_val] = hist.get(d_val, 0) + mult
        out[(deg_d, s_cnt, 1)] = (len(graphs), total, dict(sorted(hist.items())))
    return out


def matchings(edges):
    """All matchings (sets of pairwise disjoint edges) in a list of edges."""
    out = []
    for r in range(len(edges) + 1):
        for sub in itertools.combinations(edges, r):
            ends = [x for e in sub for x in e]
            if len(ends) == len(set(ends)):
                out.append(sub)
    return out


def check_422():
    """(D,s,p) = (4,2,2): symmetry classes, Lemma 27 and the matching count."""
    graphs = labeled_maximal(4, 2, 2)
    assert len(graphs) == 138
    perms = []
    for sp in itertools.permutations((1, 2)):
        for order in (((3, 4), (5, 6)), ((5, 6), (3, 4))):
            for sw1 in (0, 1):
                for sw2 in (0, 1):
                    p = [0] * 7
                    p[1], p[2] = sp
                    p[3], p[4] = order[0][::-1] if sw1 else order[0]
                    p[5], p[6] = order[1][::-1] if sw2 else order[1]
                    perms.append(p)

    def canon(es):
        return min(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in es))
                   for p in perms)

    classes = {}
    for es in graphs:
        classes.setdefault(canon(es), []).append(es)
    assert len(classes) == 17
    m_edges = ((3, 4), (5, 6))

    def pool(es, e1, e2):
        return [e for e in es
                if 0 not in e and not set(e) & set(e1) and e != e2]

    def peel_ok(es, e1, e2):
        # Lemma 27 for every maximal matching M1' of H - {v0, x1, y1} - e2.
        cands = pool(es, e1, e2)
        count = 0
        for m in matchings(cands):
            covered = {x for e in m for x in e}
            if any(not set(e) & covered for e in cands):
                continue
            rest = [e for e in es if e != e1 and e not in m]
            deg = [0] * 7
            for u, v in rest:
                deg[u] += 1
                deg[v] += 1
            if any(deg[u] == 4 and deg[v] == 4 and (u, v) != e2
                   for u, v in rest):
                return False, count
            count += 1
        return True, count

    def covers(es, e1, e2):
        # A matching of H - v0 with x1y1 = e1, without e2, covering every
        # vertex whose degree in H is 4.
        deg = [0] * 7
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        targets = {v for v in range(1, 7) if deg[v] == 4} - set(e1)
        return any(targets <= {x for e in m for x in e}
                   for m in matchings(pool(es, e1, e2)))

    peel_cases = 0
    for es in graphs:
        for i in (0, 1):
            ok, count = peel_ok(es, m_edges[i], m_edges[1 - i])
            assert ok
            peel_cases += count
    one = both = 0
    for members in classes.values():
        flags = {tuple(covers(es, m_edges[i], m_edges[1 - i]) for i in (0, 1))
                 for es in members}
        # "for at least one edge" and "for both edges" are class invariants
        assert len({any(f) for f in flags}) == 1
        assert len({all(f) for f in flags}) == 1
        f = flags.pop()
        one += any(f)
        both += all(f)
    return len(classes), peel_cases, one, both


def main():
    m1 = load_m1()
    res = m1.verify_prong2_auxiliary_and_peel()
    print('auxiliary class A_D, D <= 5 (all strata s + p = D, 2 <= s <= D)')
    print('labeled members: vertex set {0, ..., s + 2p}, center 0, J = the '
          'star 0i (1 <= i <= s) and the matching (s+1)(s+2), ..., '
          '(s+2p-1)(s+2p); star fixed: c(0i) = i - 1')
    tot_unl = tot_lab = 0
    for row in res['auxiliary_strata']:
        D, s, p = row['D'], row['s_center_deg'], row['p_matching']
        tot_unl += row['unlabeled_maximal_graphs']
        tot_lab += row['labeled_maximal_graphs']
        print(f'  stratum D={D} s={s} p={p}: |V|={row["num_vertices"]} '
              f'unlabeled {row["unlabeled_maximal_graphs"]} labeled '
              f'{row["labeled_maximal_graphs"]} every maximal member has a '
              f'(D+1)-edge coloring rainbow on J: '
              f'{row["all_maximal_rainbow_verified"]} Kempe-audit scope: '
              f'{row["kempe_audit_scope"]}')
    d5 = [r for r in res['auxiliary_strata'] if r['D'] == 5]
    print(f'totals over the ten strata: unlabeled {tot_unl}, labeled {tot_lab}')
    print(f'  of which D=5: unlabeled {sum(r["unlabeled_maximal_graphs"] for r in d5)}, '
          f'labeled {sum(r["labeled_maximal_graphs"] for r in d5)}')
    assert (tot_unl, tot_lab) == (702, 44647)
    assert (sum(r['unlabeled_maximal_graphs'] for r in d5),
            sum(r['labeled_maximal_graphs'] for r in d5)) == (675, 44484)
    for (D, s, p), want in (((3, 2, 1), 76), ((4, 3, 1), 3276)):
        row = next(r for r in res['auxiliary_strata']
                   if (r['D'], r['s_center_deg'], r['p_matching']) == (D, s, p))
        assert row['star_fixed_colorings_checked'] == want
        assert row['exhaustive_max_kempe_swaps'] == 2
        print(f'  (D,s,p)=({D},{s},{p}): {want} star-fixed proper {D + 1}-edge '
              f'colorings, largest Kempe distance to a rainbow coloring = 2')
    print(f'connected labeled graphs on 5 vertices: '
          f'{res["labeled_n5_peel_checked"]} checked, '
          f'{res["labeled_n5_peel_feasible"]} admit an independent-seed peel certificate '
          f'at q = Delta + 1')
    assert (res['labeled_n5_peel_checked'], res['labeled_n5_peel_feasible']) == (728, 565)
    hist_sf, hist_full = verify_auxiliary_kempe_and_m2()
    print(f'(3,2,1) Kempe-distance histogram over 76 star-fixed colorings: '
          f'{hist_sf}; over all 912 proper 4-edge-colorings: {hist_full}')
    hists = kempe_histograms(m1)
    for key, (n_graphs, total, hist) in hists.items():
        print(f'  {key}: {n_graphs} labeled maximal graphs, {total} star-fixed '
              f'colorings, every one reaches a rainbow coloring; unrestricted '
              f'single-chain distance histogram {hist}')
    assert hists[(3, 2, 1)] == (5, 76, {0: 40, 1: 32, 2: 4})
    assert hists[(4, 3, 1)] == (17, 3276, {0: 1008, 1: 1752, 2: 516})
    assert hists[(5, 4, 1)] == (71, 473088,
                                {0: 145824, 1: 258192, 2: 68832, 3: 240})
    full = 5 * 4 * 3 * hists[(4, 3, 1)][1]
    assert full == 196560
    print(f'(4, 3, 1): {full} proper 5-edge colorings in all, 3276 for each '
          f'of the 60 ordered assignments of three star colors')
    n_cls, peel_cases, one, both = check_422()
    assert (n_cls, one, both) == (17, 14, 9)
    print(f'(4,2,2): 17 classes / 138 labeled maximal graphs; Lemma 27 holds '
          f'for both choices of x1y1 and all {peel_cases} maximal M1prime; a '
          f'matching through x1y1 avoiding v0 and e2 covers the degree-4 '
          f'vertices of H for at least one choice in {one}/17 classes and for '
          f'both in {both}/17')
    print('AUXILIARY CHECK: PASS')


if __name__ == '__main__':
    sys.exit(main())
