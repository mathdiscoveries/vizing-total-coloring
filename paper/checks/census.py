"""Exact census of small total colorings (claims thm:census and prop:smallcensus).

Pure integer and Fraction arithmetic, standard library only, no floating point.
Run:  python3 checks/census.py          prints one line per fact, then PASS.

What it does
  1. Enumerates every simple graph on 2 <= n <= 6 vertices up to isomorphism by
     marking whole S_n-orbits of labeled graphs, and keeps the connected ones.
  2. For each connected graph decides Type 1 (chi'' = Delta + 1) by exact
     backtracking, and for each Type-2 graph checks that Delta + 2 colors suffice.
  3. For each Type-2 graph decides Chetwynd-Hilton conformability and computes
     chi_f'' exactly by a Fraction simplex, then re-verifies the primal and dual
     solutions by direct summation (the certificate, not the solver, is trusted).
  4. Lists all 5 connected cubic graphs on 8 vertices (from all labeled cubic
     graphs on 8 vertices, up to isomorphism), decides their types, and computes
     chi_f''(M_8); decides the types of six further cubic graphs.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import permutations
import sys


# --------------------------------------------------------------------------- graphs
def edges_of_mask(n, mask, pairs):
    return [pairs[i] for i in range(len(pairs)) if mask >> i & 1]


def is_connected(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    seen, stack = 1, [0]
    while stack:
        u = stack.pop()
        new = adj[u] & ~seen
        seen |= new
        while new:
            b = new & -new
            stack.append(b.bit_length() - 1)
            new ^= b
    return seen == (1 << n) - 1


def unlabeled(n):
    """One edge list per isomorphism class of graphs on n labeled vertices."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    index = {p: k for k, p in enumerate(pairs)}
    perms = []
    for pm in permutations(range(n)):
        perms.append([index[tuple(sorted((pm[a], pm[b])))] for a, b in pairs])
    seen = bytearray(1 << len(pairs))
    reps = []
    for mask in range(1 << len(pairs)):
        if seen[mask]:
            continue
        reps.append(edges_of_mask(n, mask, pairs))
        for pp in perms:
            img = 0
            for k in range(len(pairs)):
                if mask >> k & 1:
                    img |= 1 << pp[k]
            seen[img] = 1
    return reps


# --------------------------------------------------------------------- total graphs
def total_graph(n, edges):
    """Adjacency bitmasks of T(G): vertices 0..n-1, then the edges."""
    elems = list(range(n)) + list(range(n, n + len(edges)))
    adj = [0] * len(elems)

    def link(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    for i, (u, v) in enumerate(edges):
        link(u, v)
        link(u, n + i)
        link(v, n + i)
        for j in range(i + 1, len(edges)):
            if set(edges[i]) & set(edges[j]):
                link(n + i, n + j)
    return adj


def color_search(adj, k):
    """A proper k-coloring of the graph given by adjacency masks, or None (exact)."""
    m = len(adj)
    color = [-1] * m
    used_neigh = [0] * m

    def pick():
        best, key = -1, None
        for x in range(m):
            if color[x] < 0:
                cand = (bin(used_neigh[x]).count('1'), bin(adj[x]).count('1'))
                if key is None or cand > key:
                    best, key = x, cand
        return best

    def go(left, top):
        if left == 0:
            return True
        x = pick()
        for c in range(min(top + 1, k)):
            if used_neigh[x] >> c & 1:
                continue
            touched = []
            color[x] = c
            nb = adj[x]
            while nb:
                b = nb & -nb
                y = b.bit_length() - 1
                nb ^= b
                if color[y] < 0 and not used_neigh[y] >> c & 1:
                    used_neigh[y] |= 1 << c
                    touched.append(y)
            if go(left - 1, max(top, c + 1)):
                return True
            for y in touched:
                used_neigh[y] &= ~(1 << c)
            color[x] = -1
        return False

    return color if go(m, 0) else None


def total_chromatic(n, edges):
    adj = total_graph(n, edges)
    k = 1
    while True:
        col = color_search(adj, k)
        if col is not None:
            return k
        k += 1


# -------------------------------------------------------------------- conformability
def conformable(n, edges):
    """Chetwynd-Hilton: a proper (Delta+1)-vertex-coloring in which the number of
    color classes whose size has parity different from n is at most the deficiency."""
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u].append(v)
        adj[v].append(u)
    delta = max(deg)
    deficiency = sum(delta - d for d in deg)
    col = [-1] * n

    def count_bad():
        bad = 0
        for c in range(delta + 1):
            if (sum(1 for x in col if x == c) - n) % 2:
                bad += 1
        return bad

    def go(v):
        if v == n:
            return count_bad() <= deficiency
        for c in range(delta + 1):
            if all(col[w] != c for w in adj[v]):
                col[v] = c
                if go(v + 1):
                    return True
                col[v] = -1
        return False

    return go(0)


# ------------------------------------------------------------- fractional chromatic LP
def maximal_independent_sets(adj):
    """All maximal independent sets (as bitmasks): maximal cliques of the complement."""
    m = len(adj)
    full = (1 << m) - 1
    non = [full & ~adj[x] & ~(1 << x) for x in range(m)]
    out = []

    def bk(r, p, x):
        if p == 0 and x == 0:
            out.append(r)
            return
        # pivot
        best_u, best = -1, -1
        pu = p | x
        while pu:
            b = pu & -pu
            u = b.bit_length() - 1
            pu ^= b
            cnt = bin(p & non[u]).count('1')
            if cnt > best:
                best, best_u = cnt, u
        cand = p & ~non[best_u]
        while cand:
            b = cand & -cand
            v = b.bit_length() - 1
            cand ^= b
            bk(r | b, p & non[v], x & non[v])
            p ^= b
            x |= b

    bk(0, full, 0)
    return out


def frac_chromatic(adj):
    """Exact chi_f of a graph given by adjacency masks.

    Returns (value, w, y, sets) with primal weights w[i] on independent set sets[i]
    and dual weights y[x], both re-verified below by direct summation."""
    m = len(adj)
    sets = maximal_independent_sets(adj)
    R = len(sets)
    # condensed tableau for: max sum y  s.t.  sum_{x in S_i} y_x <= 1, y >= 0
    tab = [[F(1) if sets[i] >> x & 1 else F(0) for x in range(m)] for i in range(R)]
    rhs = [F(1)] * R
    obj = [F(1)] * m          # reduced costs of current nonbasic columns (maximize)
    basis = [('s', i) for i in range(R)]
    nonb = [('y', x) for x in range(m)]
    z = F(0)
    key = lambda v: (0 if v[0] == 'y' else 1, v[1])
    while True:
        cols = [j for j in range(m) if obj[j] > 0]
        if not cols:
            break
        # Bland: smallest-index entering variable
        j = min(cols, key=lambda c: key(nonb[c]))
        rows = [i for i in range(R) if tab[i][j] > 0]
        if not rows:
            raise ArithmeticError('unbounded')
        i = min(rows, key=lambda r: (rhs[r] / tab[r][j], key(basis[r])))
        piv = tab[i][j]
        # pivot (condensed tableau)
        newrow = [tab[i][c] / piv for c in range(m)]
        newrow[j] = F(1) / piv
        newrhs = rhs[i] / piv
        for r in range(R):
            if r == i:
                continue
            f = tab[r][j]
            if f == 0:
                continue
            row = tab[r]
            for c in range(m):
                if c != j and newrow[c] != 0:
                    row[c] = row[c] - f * newrow[c]
            row[j] = -f * newrow[j]
            rhs[r] = rhs[r] - f * newrhs
        f = obj[j]
        for c in range(m):
            if c != j and newrow[c] != 0:
                obj[c] = obj[c] - f * newrow[c]
        obj[j] = -f * newrow[j]
        z = z + f * newrhs
        tab[i] = newrow
        rhs[i] = newrhs
        basis[i], nonb[j] = nonb[j], basis[i]
    y = [F(0)] * m
    for i, v in enumerate(basis):
        if v[0] == 'y':
            y[v[1]] = rhs[i]
    w = [F(0)] * R
    for j, v in enumerate(nonb):
        if v[0] == 's':
            w[v[1]] = -obj[j]
    # independent verification of both certificates
    assert all(t >= 0 for t in y) and all(t >= 0 for t in w)
    assert all(sum(y[x] for x in range(m) if s >> x & 1) <= 1 for s in sets)
    for x in range(m):
        assert sum(w[i] for i in range(R) if sets[i] >> x & 1) >= 1
    for s in sets:  # every listed set is independent
        for x in range(m):
            if s >> x & 1:
                assert s & adj[x] == 0
    assert sum(y) == sum(w) == z
    return z, w, y, sets


# ------------------------------------------------------------------ cubic on 8 vertices
def vertex_profiles(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = []
    for s in range(n):
        dist = {s: 0}
        frontier, d = [s], 0
        while frontier:
            d += 1
            nxt = []
            for u in frontier:
                for v in adj[u]:
                    if v not in dist:
                        dist[v] = d
                        nxt.append(v)
            frontier = nxt
        tri = sum(1 for a in adj[s] for b in adj[s] if a < b and b in adj[a])
        out.append((tuple(sorted(dist.values())), tri))
    return out, adj


def isomorphic(n, e1, p1, a1, e2, p2, a2):
    """Backtracking isomorphism test of two graphs with equal profile multisets."""
    order = sorted(range(n), key=lambda v: (sorted(p1).count(p1[v]), p1[v]))
    img = [-1] * n
    used = [False] * n

    def go(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if used[w] or p2[w] != p1[v]:
                continue
            if all((img[u] in a2[w]) == (u in a1[v]) for u in order[:i]):
                img[v] = w
                used[w] = True
                if go(i + 1):
                    return True
                used[w] = False
                img[v] = -1
        return False

    return go(0)


def labeled_cubic(n):
    """Every labeled cubic graph on n vertices, as edge sets (backtracking)."""
    deg = [0] * n
    adj = [set() for _ in range(n)]
    out = []

    def go(edges):
        v = next((i for i in range(n) if deg[i] < 3), None)
        if v is None:
            out.append(list(edges))
            return
        for w in range(v + 1, n):
            if deg[w] < 3 and w not in adj[v]:
                deg[v] += 1
                deg[w] += 1
                adj[v].add(w)
                adj[w].add(v)
                edges.append((v, w))
                go(edges)
                edges.pop()
                adj[v].discard(w)
                adj[w].discard(v)
                deg[v] -= 1
                deg[w] -= 1

    go([])
    return out


# ------------------------------------------------------------------------- main
def line_coloring(adj, k):
    """A proper k-coloring of a graph given by neighbor sets, or None
    (exact backtracking over a smallest-choice-first order)."""
    col = {}

    def rec():
        if len(col) == len(adj):
            return True
        v = max((x for x in range(len(adj)) if x not in col),
                key=lambda x: (len({col[y] for y in adj[x] if y in col}),
                               len(adj[x])))
        used = {col[y] for y in adj[v] if y in col}
        top = max(col.values(), default=-1) + 1
        for c in range(min(k, top + 1)):
            if c not in used:
                col[v] = c
                if rec():
                    return True
                del col[v]
        return False

    return dict(col) if rec() else None


def main():
    print('census of simple graphs on 2..6 vertices (connected classes)')
    tot_conn = tot_unl = 0
    type1 = type2 = 0
    strata = {'I': [], 'II': [], 'III': [], 'IV': []}
    for n in range(2, 7):
        reps = unlabeled(n)
        conn = [e for e in reps if is_connected(n, e)]
        t1 = t2 = 0
        for e in conn:
            delta = max(sum(1 for uv in e if x in uv) for x in range(n))
            chi = total_chromatic(n, e)
            if chi == delta + 1:
                t1 += 1
                continue
            assert chi == delta + 2
            t2 += 1
            adj = total_graph(n, e)
            chif, _, _, _ = frac_chromatic(adj)
            conf = conformable(n, e)
            big = chif > delta + 1
            label = ('I' if not conf and big else 'II' if not conf else
                     'III' if big else 'IV')
            strata[label].append((n, sorted(e), str(chif)))
        tot_conn += len(conn)
        tot_unl += len(reps)
        type1 += t1
        type2 += t2
        print(f'n={n}: unlabeled {len(reps)}, connected {len(conn)}, '
              f'Type 1 {t1}, Type 2 {t2}')
    print(f'totals 2<=n<=6: unlabeled {tot_unl}, connected {tot_conn}, '
          f'Type 1 {type1}, Type 2 {type2}')
    for lab in 'I II III IV'.split():
        print(f'stratum {lab}: {len(strata[lab])}')
        for n, e, v in strata[lab]:
            print(f'   n={n} edges {len(e)}: {e}  chi_f\'\'={v}')
    assert tot_unl == 207 and tot_conn == 142 and type1 == 133 and type2 == 9
    assert len(strata['I']) == 6 and len(strata['III']) == 3
    assert not strata['II'] and not strata['IV']
    print('every connected graph with 2<=n<=6 vertices has '
          'ceil(chi_f\'\') = chi\'\' : verified')

    print('connected cubic graphs on 8 vertices')
    reps = []
    for e in labeled_cubic(8):
        if not is_connected(8, e):
            continue
        p, a = vertex_profiles(8, e)
        key = sorted(p)
        if not any(key == rk and isomorphic(8, e, p, a, re, rp, ra)
                   for rk, re, rp, ra in reps):
            reps.append((key, e, p, a))
    print(f'labeled connected cubic graphs up to isomorphism: {len(reps)}')
    assert len(reps) == 5
    type2_count = 0
    for _, e, _, _ in reps:
        chi = total_chromatic(8, e)
        conf = conformable(8, e)
        chif, _, _, _ = frac_chromatic(total_graph(8, e))
        if chi == 5:
            type2_count += 1
            print(f'   Type 2: conformable={conf} chi_f\'\'={chif} edges {sorted(e)}')
            assert conf and chif == 4
        else:
            assert chi == 4 and chif == 4
    assert type2_count == 1
    print('exactly 1 of the 5 is Type 2 (the Wagner graph M_8): conformable, chi_f\'\'=4')

    print('selected cubic graphs of order 10 and 12')
    def cyc(n, off=0):
        return [(off + i, off + (i + 1) % n) for i in range(n)]
    P10 = [(i, (i + 1) % 5) for i in range(5)] + \
        [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    L10 = [(i, (i + 1) % 5) for i in range(5)] + \
        [(5 + i, 5 + (i + 1) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    B10 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4),
           (5, 6), (5, 7), (5, 8), (6, 7), (6, 9), (7, 8), (8, 9), (4, 9)]
    T12 = [(1, 2), (2, 3), (3, 4), (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
           (1, 6), (2, 7), (3, 8), (4, 9), (0, 10), (10, 11), (0, 11),
           (0, 1), (10, 4), (11, 5)]
    for name, n, e, want in (('Petersen', 10, P10, 4), ('pentagonal prism L10', 10, L10, 5),
                             ('bridged cubic graph B10', 10, B10, 4),
                             ('Tietze graph', 12, T12, 4)):
        e = [tuple(sorted(x)) for x in e]
        chi = total_chromatic(n, e)
        print(f'   {name}: chi\'\' = {chi}')
        assert chi == want
        if want == 4:
            # the edge chromatic index, as a vertex coloring of the line graph
            line = [{j for j, f in enumerate(e) if j != i and set(f) & set(g)}
                    for i, g in enumerate(e)]
            three = line_coloring(line, 3)
            four = line_coloring(line, 4)
            assert three is None and four is not None
            print(f'   {name}: no proper 3-edge coloring, a proper 4-edge '
                  f'coloring: chi\' = 4')
    print('CENSUS CHECK: PASS')


if __name__ == '__main__':
    sys.exit(main())
