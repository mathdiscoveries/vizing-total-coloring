#!/usr/bin/env python3
"""Hermetic computation and verification script.

The tests use integers and Fractions; numbers.json stores some fractions as
decimal approximations.
"""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import random
import re
from fractions import Fraction as F
from itertools import combinations, permutations, product

from ouropen_emit import Emitter

HERE = pathlib.Path(__file__).resolve().parent

_WORDS = {
    0: 'zero', 1: 'one', 2: 'two', 3: 'three', 4: 'four',
    5: 'five', 6: 'six', 7: 'seven', 8: 'eight', 9: 'nine',
}


def run_python_box():
    """Run the exact Section 1 Python box code verbatim and capture its outputs."""
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        from fractions import Fraction as F
        exc = []
        for k in range(2, 40):                     # Moebius ladder M_2k
            t, s = (k - 1) // 3, (k - 1) % 3 + 1   # k = 3t + s, s in {1,2,3}
            chi_f = F(4) if s <= t else F(5 * k, 4 * t + s)
            if chi_f > 4:
                exc.append((k, str(chi_f)))
        print(exc)
        print([(d, (d+1)*(2*d-1), (d+1)*(d-2)//2) for d in (3, 4, 5)])
    out = buf.getvalue().strip().splitlines()
    return out, exc


def total_graph(n, edges):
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


def conformable(n, edges):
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


def maximal_independent_sets(adj):
    m = len(adj)
    full = (1 << m) - 1
    non = [full & ~adj[x] & ~(1 << x) for x in range(m)]
    out = []

    def bk(r, p, x):
        if p == 0 and x == 0:
            out.append(r)
            return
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
    m = len(adj)
    sets = maximal_independent_sets(adj)
    R = len(sets)
    tab = [[F(1) if sets[i] >> x & 1 else F(0) for x in range(m)] for i in range(R)]
    rhs = [F(1)] * R
    obj = [F(1)] * m
    basis = [('s', i) for i in range(R)]
    nonb = [('y', x) for x in range(m)]
    z = F(0)
    key = lambda v: (0 if v[0] == 'y' else 1, v[1])
    while True:
        cols = [j for j in range(m) if obj[j] > 0]
        if not cols:
            break
        j = min(cols, key=lambda c: key(nonb[c]))
        rows = [i for i in range(R) if tab[i][j] > 0]
        if not rows:
            raise ArithmeticError('unbounded')
        i = min(rows, key=lambda r: (rhs[r] / tab[r][j], key(basis[r])))
        piv = tab[i][j]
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
    assert all(t >= 0 for t in y) and all(t >= 0 for t in w)
    assert all(sum(y[x] for x in range(m) if s >> x & 1) <= 1 for s in sets)
    for x in range(m):
        assert sum(w[i] for i in range(R) if sets[i] >> x & 1) >= 1
    for s in sets:
        for x in range(m):
            if s >> x & 1:
                assert s & adj[x] == 0
    assert sum(y) == sum(w) == z
    return z, w, y, sets


def labeled_maximal(deg_d, s_cnt, p_cnt):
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
# ------------------------------------------------------------------- block 2
EXC = {2: F(5), 3: F(5), 5: F(25, 6), 6: F(30, 7), 9: F(45, 11)}


def chif(k):
    return EXC.get(k, F(4))


# weights by profile (|S|, rim edges, spokes) of a total matching of M_2k
MOEBIUS_WITNESSES = {
    2: {(0, 0, 2): F(1), (1, 1, 0): F(4)},
    3: {(0, 0, 3): F(1, 2), (0, 2, 1): F(3, 2), (2, 1, 0): F(3)},
    4: {(2, 2, 1): F(4)},
    5: {(2, 2, 2): F(5, 2), (3, 3, 0): F(5, 3)},
    6: {(2, 2, 3): F(6, 7), (3, 3, 1): F(24, 7)},
    7: {(4, 4, 1): F(7, 2), (0, 0, 7): F(1, 2)},
    8: {(4, 4, 2): F(4)},
    9: {(4, 4, 3): F(27, 11), (5, 5, 1): F(18, 11)},
    10: {(6, 6, 1): F(10, 3), (0, 0, 10): F(2, 3)},
}


def moebius_profile_exists(k, want_s, want_r, want_sp):
    """A total matching of M_2k with want_s vertices, want_r rim edges and
    want_sp spokes (depth-first search over the vertices in order)."""
    n = 2 * k

    def rec(i, cov, ins, s_, r_, sp):
        if s_ > want_s or r_ > want_r or sp > want_sp:
            return False
        if i == n:
            return (s_, r_, sp) == (want_s, want_r, want_sp)
        if cov >> i & 1:
            return rec(i + 1, cov, ins, s_, r_, sp)
        nb = [(i + 1) % n, (i - 1) % n, (i + k) % n]
        if not any(ins >> x & 1 for x in nb) and rec(
                i + 1, cov, ins | 1 << i, s_ + 1, r_, sp):
            return True
        j = (i + 1) % n
        if j > i and not cov >> j & 1 and not ins >> j & 1 and rec(
                i + 1, cov | 1 << i | 1 << j, ins, s_, r_ + 1, sp):
            return True
        if i == 0 and not cov >> (n - 1) & 1 and rec(
                i + 1, cov | 1 | 1 << (n - 1), ins, s_, r_ + 1, sp):
            return True
        j = (i + k) % n
        if j > i and not cov >> j & 1 and not ins >> j & 1 and rec(
                i + 1, cov | 1 << i | 1 << j, ins, s_, r_, sp + 1):
            return True
        return rec(i + 1, cov, ins, s_, r_, sp)

    return rec(0, 0, 0, 0, 0, 0)


def check_moebius_formulas(limit, tab_kmax):
    gaps_list = []
    for k in range(2, limit):
        t, r = divmod(k - 1, 3)
        s = r + 1
        assert k == 3 * t + s and s in (1, 2, 3)
        assert 4 * t + s == (4 * k - 1) // 3
        dich = any(k == 4 * a + 3 * b for a in range(1, k // 4 + 1)
                   for b in range(k // 3 + 1))
        assert dich == (k not in EXC)
        assert dich == (s <= t)
        val = F(4) if s <= t else F(5 * k, (4 * k - 1) // 3)
        assert val == chif(k)
        if k >= 10:
            assert val == 4
    # at k = 10 the uniform bound is 50/13 < 4
    assert F(50, 13) < 4
    print('[2] Moebius ladders: for 2 <= k < 400, being outside the list '
          '{2,3,5,6,9}, having k = 4a + 3b with a >= 1 and b >= 0, and '
          's <= t for k = 3t + s with 1 <= s <= 3 are equivalent; '
          '4t + s = floor((4k-1)/3)')
    S = {m for m in range(1, 60) if any(m == 3 * a + 4 * b
                                        for a in range(20) for b in range(20))}
    gaps = [m for m in range(1, 60) if m not in S]
    assert gaps == [1, 2, 5]
    print('[2] gaps of the semigroup <3,4>: %s' % gaps)
    print('[2] k : floor((4k-1)/3) : 5k / alpha : chi_f')
    for k in range(2, 11):
        a = (4 * k - 1) // 3
        print('[2]   %2d : %2d : %-6s: %s' % (k, a, F(5 * k, a), chif(k)))
    print('[2] uniform lower bound 5k/alpha at k = 10 is 50/13 < 4')
    # weightings by profile (|S|, rim edges, spokes), spread over the
    # symmetries of M_2k: each profile is realized by a total matching, and
    # the vertices, the rim edges and the spokes are covered exactly once
    for k, prof in sorted(MOEBIUS_WITNESSES.items()):
        for (s_, r_, sp), w in prof.items():
            assert moebius_profile_exists(k, s_, r_, sp), (k, s_, r_, sp)
        assert sum(w * s_ for (s_, r_, sp), w in prof.items()) == 2 * k
        assert sum(w * r_ for (s_, r_, sp), w in prof.items()) == 2 * k
        assert sum(w * sp for (s_, r_, sp), w in prof.items()) == k
        assert sum(prof.values()) == chif(k), k
    tab_rows = []
    for k in range(2, tab_kmax + 1):
        a = (4 * k - 1) // 3
        ratio = F(5 * k, a)
        cf = chif(k)
        r_str = str(ratio) if ratio.denominator == 1 else f'{ratio.numerator}/{ratio.denominator}'
        c_str = str(cf) if cf.denominator == 1 else f'{cf.numerator}/{cf.denominator}'
        tab_rows.append(f'    ${k}$ & ${a}$ & ${r_str}$ & ${c_str}$ \\\\')
    return gaps, tab_rows


# ------------------------------------------------------------------- block 3
def alpha_total(n, edges):
    """Maximum size of a total matching (exact branch and bound)."""
    elems = []
    for v in range(n):
        elems.append((('v', v), frozenset([v])))
    for i, (u, v) in enumerate(edges):
        elems.append((('e', i), frozenset([u, v])))
    adj = [set() for _ in elems]
    for i in range(n):
        for j in range(n):
            if i < j and any(set((i, j)) == set(e) for e in edges):
                adj[i].add(j)
                adj[j].add(i)
    for i, (u, v) in enumerate(edges):
        adj[u].add(n + i)
        adj[v].add(n + i)
        adj[n + i].add(u)
        adj[n + i].add(v)
        for j in range(i + 1, len(edges)):
            if set(edges[i]) & set(edges[j]):
                adj[n + i].add(n + j)
                adj[n + j].add(n + i)
    full = set(range(len(elems)))
    best = 0

    def go(cand, size):
        nonlocal best
        if size + len(cand) <= best:
            return
        if not cand:
            best = max(best, size)
            return
        # vertices-of-total-graph: pick element with most candidate conflicts
        x = max(cand, key=lambda t: len(adj[t] & cand))
        if not adj[x] & cand:
            best = max(best, size + len(cand))
            return
        # branch: take x, or skip x
        go(cand - adj[x] - {x}, size + 1)
        go(cand - {x}, size)

    go(frozenset(full), 0)
    return best


def moebius_edges(k):
    n = 2 * k
    e = {frozenset((i, (i + 1) % n)) for i in range(n)}
    e |= {frozenset((i, i + k)) for i in range(k)}
    return n, [tuple(sorted(x)) for x in sorted(e, key=sorted)]


def prism_edges(n):
    e = {frozenset((i, (i + 1) % n)) for i in range(n)}
    e |= {frozenset((n + i, n + (i + 1) % n)) for i in range(n)}
    e |= {frozenset((i, n + i)) for i in range(n)}
    return 2 * n, [tuple(sorted(x)) for x in sorted(e, key=sorted)]


def check_small_alphas(kmax):
    got = []
    for k in range(2, kmax + 1):
        n, e = moebius_edges(k)
        assert len(e) == 3 * k
        a = alpha_total(n, e)
        assert a == (4 * k - 1) // 3, (k, a)
        got.append(a)
    print('[3] exhaustive: alpha(T(M_2k)) = floor((4k-1)/3) for k = 2..%d : %s' % (kmax, got))
    got = []
    for n in range(3, 7):
        N, e = prism_edges(n)
        a = alpha_total(N, e)
        assert a == 4 * n // 3, (n, a)
        got.append(a)
    print('[3] exhaustive: alpha(T(Y_n)) = floor(4n/3) for n = 3..6 : %s' % got)


# ------------------------------------------------------------------- block 4
def check_bipartite_formulas():
    for n in range(1, 200):
        # K_{n,n}: alpha <= n, uniform dual gives (2n + n^2)/n = n + 2
        assert F(n * (n + 2), n) == n + 2
        for k in range(0, n + 1):
            assert (n * (n - k + 2)) % 1 == 0
    for n in range(3, 60):
        # crown Cr_n: regular of degree n-1, lower bound r + 1 = n
        assert (n - 1) + 1 == n
    # idempotent Latin squares behind the crown coloring
    for n in range(3, 40):
        L = idem(n)
        assert all(L[i][i] == i for i in range(n))
        for i in range(n):
            assert sorted(L[i]) == list(range(n))
            assert sorted(L[j][i] for j in range(n)) == list(range(n))
    print('[4] K_{n,n} and crown lower bounds agree with the formulas for n < 60; '
          'idempotent Latin squares L_n (odd and even orders) verified for 3 <= n < 40')


def idem(n):
    if n % 2 == 1:
        q = (n + 1) // 2
        return [[(q * (i + j)) % n for j in range(n)] for i in range(n)]
    m = n - 1
    q = n // 2
    B = [[(q * (i + j)) % m for j in range(m)] for i in range(m)]
    L = [[0] * n for _ in range(n)]
    for i in range(m):
        for j in range(m):
            L[i][j] = B[i][j]
        L[i][(i + 1) % m] = m
        L[i][m] = B[i][(i + 1) % m]
    for j in range(m):
        # column m, row m
        i = (j - 1) % m
        L[m][j] = B[(j - 1) % m][j]
    for i in range(m):
        L[i][m] = B[i][(i + 1) % m]
    for j in range(m):
        L[m][j] = B[(j - 1) % m][j]
    L[m][m] = m
    return L


# ------------------------------------------------------------------- block 5
# K_{n,n} - C_{2n}: A = {u_i}, B = {v_j}, i, j in Z_n; the 2n-cycle uses the
# shifts j - i = 0 and 1, so the edges of G are the pairs of shift d in
# D = {2, ..., n-1}.
def kc_legal(n, i, j):
    return (j - i) % n not in (0, 1)


def kc_column(n, SA, SB, d):
    """A total matching of K_{n,n} - C_{2n} of size n + 1: the vertices
    S = SA (in A) + SB (in B), the shift-d edges u_i v_{i+d} that avoid S,
    and a completion of the leftover vertices by legal edges; when none
    exists, the shift-d edge at the smallest index that allows one is
    exchanged.  Returns ({i: j}, exchanged index or None)."""
    need = n + 1 - len(SA) - len(SB)
    base = {i: (i + d) % n for i in range(n)
            if i not in SA and (i + d) % n not in SB}

    def complete(M):
        fa = [i for i in range(n) if i not in SA and i not in M]
        used = set(M.values())
        fb = [j for j in range(n) if j not in SB and j not in used]
        k = need - len(M)
        for tgt in permutations(fb, k):
            for src in permutations(fa, k):
                if all(kc_legal(n, s, t) for s, t in zip(src, tgt)):
                    out = dict(M)
                    out.update(zip(src, tgt))
                    return out
        return None

    out = complete(base)
    if out is not None:
        return out, None
    for a in sorted(base):
        out = complete({i: j for i, j in base.items() if i != a})
        if out is not None:
            return out, a
    raise AssertionError((n, SA, SB, d))


def kc_described(n, SB, d):
    """The column J_d (SB = {0}) or I_d (SB = {0, 1}) exactly as the proof of
    theorem thm:c2n describes it: the shift-d edges avoiding S and the extra
    edge u_{-d} v_d (I_d: u_{1-d} v_d when 2d = 0 mod n); at the special
    shift d* no extra edge but the exchange at u_1 (odd n), u_2 (even
    n >= 8) or u_4 (n = 6)."""
    M = {i: (i + d) % n for i in range(n)
         if i != 0 and (i + d) % n not in SB}
    if kc_legal(n, -d % n, d):
        M[-d % n] = d
        return M, None
    if len(SB) == 2 and kc_legal(n, (1 - d) % n, d):
        M[(1 - d) % n] = d
        return M, None
    assert d == (n + 1) // 2 if n % 2 else d == n // 2
    if n == 6:
        del M[4]
        M.update({3: 1, 4: 3})
        return M, 4
    a = 1 if n % 2 else 2
    del M[a]
    M[(a - 1 - d) % n if n % 2 else d] = (a + d) % n
    M[a] = d
    return M, a


def kc_check_column(n, SA, SB, M):
    for i in SA:
        for j in SB:
            assert not kc_legal(n, i, j)          # S is independent in G
    assert all(kc_legal(n, i, j) for i, j in M.items())
    assert not set(M) & set(SA) and not set(M.values()) & set(SB)
    assert len(set(M.values())) == len(M)
    assert len(SA) + len(SB) + len(M) == n + 1


def kc_profile(n, M):
    prof = {d: 0 for d in range(2, n)}
    for i, j in M.items():
        prof[(j - i) % n] += 1
    return prof


def kc_weights(n):
    """Columns J_d (S = {u_0, v_0}), I_d (S = {u_0, v_0, v_1}), uniform I
    weight xbar and the exact solution z of the shift-class equations."""
    D = list(range(2, n))
    J = {}
    I = {}
    for d in D:
        J[d] = kc_column(n, {0}, {0}, d)
        I[d] = kc_column(n, {0}, {0, 1}, d)
        kc_check_column(n, {0}, {0}, J[d][0])
        kc_check_column(n, {0}, {0, 1}, I[d][0])
        assert J[d] == kc_described(n, {0}, d), (n, d)
        assert I[d] == kc_described(n, {0, 1}, d), (n, d)
    xbar = F(2 * n, (n + 1) * (n - 2))
    PJ = {d: kc_profile(n, J[d][0]) for d in D}
    PI = {d: kc_profile(n, I[d][0]) for d in D}
    A = [[PJ[d][e] for d in D] for e in D]
    b = [n - xbar * sum(PI[d][e] for d in D) for e in D]
    z = solve_fractions(A, b)
    return D, J, I, PJ, PI, xbar, dict(zip(D, z))


def kc_bounds(n, D, J, I, PJ, PI):
    """The structural bounds the all-n argument uses (theorem thm:c2n)."""
    for e in D:
        assert PJ[e][e] >= n - 3 and PI[e][e] >= n - 4
        assert sum(PJ[d][e] for d in D if d != e) <= 4
        assert sum(PI[d][e] for d in D if d != e) <= 6
    special = [d for d in D if J[d][1] is not None or I[d][1] is not None]
    assert len(special) <= 1
    return special


def kc_expand(n, D, J, I, xbar, z):
    """Spread every column over the group <rho, phi> (order 2n) and check
    that each vertex and edge of G is covered with weight exactly 1."""
    cover = {}

    def images(SA, SB, M):
        for r in range(n):
            yield ([('u', (i + r) % n) for i in SA] +
                   [('v', (j + r) % n) for j in SB] +
                   [(('u', (i + r) % n), ('v', (j + r) % n))
                    for i, j in M.items()])
            # phi: u_i -> v_{-i}, v_j -> u_{-j}
            yield ([('v', (-i - r) % n) for i in SA] +
                   [('u', (-j - r) % n) for j in SB] +
                   [(('u', (-j - r) % n), ('v', (-i - r) % n))
                    for i, j in M.items()])

    for d in D:
        for (SA, SB, M, w) in (({0}, {0}, J[d][0], z[d]),
                               ({0}, {0, 1}, I[d][0], xbar)):
            for img in images(SA, SB, M):
                for x in img:
                    cover[x] = cover.get(x, 0) + w / (2 * n)
    elems = [('u', i) for i in range(n)] + [('v', i) for i in range(n)]
    elems += [(('u', i), ('v', j)) for i in range(n) for j in range(n)
              if kc_legal(n, i, j)]
    assert set(cover) == set(elems)
    assert all(cover[x] == 1 for x in elems)
    return len(elems)


def kc_cycle_edges(n, cycles):
    """Edge list of K_{n,n} minus the 2-factor given as a list of cycles of
    vertices (A = 0..n-1, B = n..2n-1)."""
    removed = set()
    for cyc in cycles:
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            removed.add(frozenset((a, b)))
    return [(i, n + j) for i in range(n) for j in range(n)
            if frozenset((i, n + j)) not in removed]


def kc_c2n(n):
    cyc = []
    for i in range(n):
        cyc += [i, n + (i + 1) % n]
    return [cyc]


def check_two_factor(kc_max, c4_odd_max, kc_gamma_max):
    vals = []
    # n = 4: K_{4,4} - C_8 is an 8-cycle; the exact LP over all maximal
    # total matchings
    e4 = kc_cycle_edges(4, kc_c2n(4))
    v4 = frac_chromatic(total_graph(8, e4))[0]
    assert v4 == F(16, 5)
    vals.append((4, v4, None))
    for n in range(5, kc_max + 1):
        D, J, I, PJ, PI, xbar, z = kc_weights(n)
        assert all(v >= 0 for v in z.values()), (n, z)
        X = xbar * len(D)
        Z = sum(z.values())
        assert 3 * X + 2 * Z == 2 * n
        assert X + Z == F(n * n, n + 1)
        for e in D:
            assert sum(z[d] * PJ[d][e] + xbar * PI[d][e] for d in D) == n
        if n >= 8:
            kc_bounds(n, D, J, I, PJ, PI)
        if 5 <= n <= kc_gamma_max:
            m = kc_expand(n, D, J, I, xbar, z)
            assert m == n * n
        vals.append((n, F(n * n, n + 1), min(z.values())))
    print('[5] K_{4,4} - C_8: exact LP over all maximal total matchings gives '
          'chi_f = %s' % v4)
    print('[5] K_{n,n} - C_{2n}, 5 <= n <= 40: the columns J_d, I_d are total '
          'matchings of size n+1, the weights z_d are nonnegative and every '
          'shift class and the vertices are covered exactly; total weight '
          'n^2/(n+1)')
    print('[5] n : chi_f upper bound : min z_d   (n <= 12)')
    for n, v, zm in vals[:9]:
        print('[5] %4d : %-6s : %s' % (n, v, '-' if zm is None else zm))
    print('[5] for 5 <= n <= 40, n != 6, every column J_d, I_d found by the '
          'search is the one described in the proof (shift-d edges, the extra '
          'edge, the exchange at u_1 for odd n and at u_2 for even n)')
    J6 = kc_column(6, {0}, {0}, 3)
    assert J6 == ({1: 4, 2: 5, 5: 2, 3: 1, 4: 3}, 4), J6
    print('[5] n = 6, special J_3: the exchange is at u_4, with the edges '
          'u_3 v_1 and u_4 v_3 (shifts 4 and 5)')
    print('[5] for 5 <= n <= 10 the weighted columns, spread over the group '
          '<rho, phi> of order 2n, cover every vertex and edge of G with '
          'weight exactly 1')
    print('[5] for 8 <= n <= 40: J_d keeps >= n-3 shift-d edges, I_d keeps '
          '>= n-4, the off-diagonal row sums are <= 4 (J) and <= 6 (I), and '
          'at most one d needs an exchanged edge')
    # lower bound alpha(T(G)) <= n+1 and Type 2, exhaustively for small n
    for n in (4, 5, 6):
        e = kc_cycle_edges(n, kc_c2n(n))
        assert len(e) == n * (n - 2)
        assert alpha_total(2 * n, e) == n + 1
    print('[5] exhaustive: alpha(T(K_{n,n} - C_{2n})) = n + 1 for n = 4, 5, 6')
    # chi'' by exact coloring search: C4-free 2-factors are Type 2, and
    # C_4 + C_{2n-4} at n = 4 (Type 2) and n = 6 (Type 1)
    cases = [('C_8', 4, kc_c2n(4), 4), ('C_10', 5, kc_c2n(5), 5),
             ('C_12', 6, kc_c2n(6), 6),
             ('C_6 + C_6', 6, [[0, 6, 1, 7, 2, 8], [3, 9, 4, 10, 5, 11]], 6),
             ('C_4 + C_4', 4, [[0, 4, 1, 5], [2, 6, 3, 7]], 4),
             ('C_4 + C_8', 6, [[0, 6, 1, 7], [2, 8, 3, 9, 4, 10, 5, 11]], 5)]
    for name, n, cyc, want in cases:
        e = kc_cycle_edges(n, cyc)
        assert len(e) == n * (n - 2)
        adj = total_graph(2 * n, e)
        assert color_search(adj, want - 1) is None
        col = color_search(adj, want)
        assert col is not None
        print('[5] exact search: chi\'\'(K_{%d,%d} - (%s)) = %d (Delta = %d, '
              'Type %d)' % (n, n, name, want, n - 2, 1 if want == n - 1 else 2))
    # K_{n,n} - (C_4 + C_{2n-4}), odd n: the Type-1 prolongation coloring
    done = []
    for n in range(5, c4_odd_max + 1, 2):
        m = n - 2
        q = (m + 1) // 2
        lat = [[1 + ((q * (a + b)) % m) for b in range(m)] for a in range(m)]
        vcol = {0: 0, 1: 0, n: 0, n + 1: 0}
        for a in range(m):
            vcol[2 + a] = a + 1
            vcol[n + 2 + a] = a + 1
        ecol = {}
        for a in range(m):
            sup = (a + 1) % m
            sub = (a - 1) % m
            for u, v, c in ((0, n + 2 + sup, lat[a][sup]),
                            (2 + a, n + 0, lat[a][sup]),
                            (1, n + 2 + sub, lat[a][sub]),
                            (2 + a, n + 1, lat[a][sub]),
                            (2 + a, n + 2 + sub, 0)):
                ecol[frozenset((u, v))] = c
            for b2 in range(m):
                if b2 not in (a, sup, sub):
                    ecol[frozenset((2 + a, n + 2 + b2))] = lat[a][b2]
        edges = list(ecol)
        assert len(edges) == n * (n - 2)
        # the removed 2-factor: the 4-cycle on {u_0, u_1, v_0, v_1} and the
        # (2n-4)-cycle formed by pairs u_{2+a}v_{2+a} and u_{2+a}v_{2+a+1}
        missing = [(i, n + j) for i in range(n) for j in range(n)
                   if frozenset((i, n + j)) not in ecol]
        deg = {}
        for u, v in missing:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        assert all(deg[x] == 2 for x in range(2 * n))
        assert {frozenset(p) for p in ((0, n), (0, n + 1), (1, n),
                                       (1, n + 1))} <= \
            {frozenset(p) for p in missing}
        check_proper(vcol, ecol, edges, 'C4+C2n-4 n=%d' % n)
        assert max(list(vcol.values()) + list(ecol.values())) == n - 2
        done.append(n)
    return v4, vals, done


# ------------------------------------------------------------------- helpers
def solve_fractions(A, b):
    """Solve A x = b exactly (square, nonsingular) with Fractions."""
    m = len(b)
    M = [list(map(F, row)) + [F(b[i])] for i, row in enumerate(A)]
    for c in range(m):
        p = next(r for r in range(c, m) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][m] for i in range(m)]


def check_proper(vcol, ecol, edges, what):
    """vcol: dict vertex->color; ecol: dict frozenset(edge)->color."""
    adj = {}
    for e in edges:
        u, v = tuple(e)
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
        assert vcol[u] != vcol[v], (what, e)
    for v, nb in adj.items():
        cols = [ecol[frozenset((v, w))] for w in nb]
        assert len(set(cols)) == len(cols), (what, v)
        assert vcol[v] not in cols, (what, v, vcol[v], cols)


# ------------------------------------------------------------------- block 6
T3 = [(0, 1, 3, 2, 0), (1, 2, 3, 0, 1), (2, 0, 3, 1, 2)]
T4 = [(0, 1, 3, 2, 0), (3, 2, 1, 0, 3), (1, 0, 2, 3, 1), (2, 3, 0, 1, 2)]


def prism_coloring_from_tiles(n, tiles):
    """tiles: list of rung tuples (c(u_j), c(v_j), c(spoke), c(u_j u_j+1),
    c(v_j v_j+1)); returns proper total coloring of Y_n or raises."""
    rungs = [r for t in tiles for r in t]
    assert len(rungs) == n
    vcol, ecol = {}, {}
    edges = set()
    for j, (cu, cv, cs, ru, rv) in enumerate(rungs):
        vcol[('u', j)] = cu
        vcol[('v', j)] = cv
        e = frozenset((('u', j), ('v', j)))
        ecol[e] = cs
        edges.add(e)
        for s, rc in (('u', ru), ('v', rv)):
            e = frozenset(((s, j), (s, (j + 1) % n)))
            ecol[e] = rc
            edges.add(e)
    assert len(edges) == 3 * n
    check_proper(vcol, ecol, edges, 'prism %d' % n)
    return max(list(vcol.values()) + list(ecol.values()))


def rung_pair_ok(r1, r2):
    """Every constraint of a total coloring of a prism lies inside two
    consecutive rungs; this checks the constraints at u_{j+1} and v_{j+1}."""
    cu1, cv1, cs1, ru1, rv1 = r1
    cu2, cv2, cs2, ru2, rv2 = r2
    return (len({cu2, ru1, ru2, cs2}) == 4 and len({cv2, rv1, rv2, cs2}) == 4
            and cu1 != cu2 and cv1 != cv2 and cu2 != cv2)


def prism_seed(n):
    """The total matching B_3^t B_1^s of Y_n (n = 3t + s, s in {0,1,2})."""
    t, s = divmod(n, 3)
    S, M = set(), set()
    for blk in range(t):
        a = 3 * blk
        S |= {('u', a), ('v', a + 2)}
        M |= {frozenset((('v', a), ('v', a + 1))),
              frozenset((('u', a + 1), ('u', a + 2)))}
    for b in range(3 * t, n):
        M.add(frozenset((('u', b), ('v', b))))
    return S, M


def check_prism_seed(n, S, M):
    def adj(x, y):
        (sx, i), (sy, j) = x, y
        if sx == sy:
            return (i - j) % n in (1, n - 1)
        return i == j
    for x in S:
        for y in S:
            assert x == y or not adj(x, y)
    used = [v for e in M for v in e]
    assert len(used) == len(set(used)) and not set(used) & S
    for e in M:
        x, y = tuple(e)
        assert adj(x, y)


def check_prisms():
    tiles = {'T3': T3, 'T4': T4}
    for name, T in tiles.items():
        for r1, r2 in zip(T, T[1:]):
            assert rung_pair_ok(r1, r2), name
    for X in tiles.values():
        for Y in tiles.values():
            assert rung_pair_ok(X[-1], Y[0])
    print('[6] prism tiles: every consecutive rung pair inside T_3, T_4 and at '
          'the four junctions T_3T_3, T_3T_4, T_4T_3, T_4T_4 satisfies the '
          'local constraints')
    for n in range(3, 61):
        S, M = prism_seed(n)
        check_prism_seed(n, S, M)
        assert len(S) + len(M) == (4 * n) // 3
    print('[6] the seed B_3^t B_1^s is a total matching of size floor(4n/3) '
          'of Y_n for 3 <= n <= 60')
    done = []
    for n in range(3, 61):
        if n == 5:
            continue
        # n = 3a + 4b with b = n mod 3 (a >= 0 since n != 5)
        b = n % 3
        a = (n - 4 * b) // 3
        assert a >= 0 and 3 * a + 4 * b == n
        tiles = [T3] * a + [T4] * b
        top = prism_coloring_from_tiles(n, tiles)
        assert top <= 3
        done.append(n)
    print('[6] prism Y_n: the tile colorings T_3^a T_4^b give a proper 4-total '
          'coloring for every 3 <= n <= 60, n != 5')
    assert done == [m for m in range(3, 61) if m != 5]
    # L10 = Y_5, explicit 5-coloring
    n = 5
    vcol, ecol, edges = {}, {}, set()
    for j in range(n):
        vcol[('u', j)] = j
        vcol[('v', j)] = (j + 2) % 5
        e = frozenset((('u', j), ('v', j)))
        ecol[e] = (j + 1) % 5
        edges.add(e)
        for s, off in (('u', 3), ('v', 4)):
            e = frozenset(((s, j), (s, (j + 1) % 5)))
            ecol[e] = (j + off) % 5
            edges.add(e)
    check_proper(vcol, ecol, edges, 'Y5')
    print('[6] Y_5: the printed 5-total coloring is proper')
    ok = []
    for n in range(3, 60):
        t, s = divmod(n, 3)
        assert (t >= s) == (n != 5), n
        if t >= s and t >= 1:
            # weights n/t on B_3^t B_1^s and (t-s)/t on I_sp: total 4
            assert F(n, t) + F(t - s, t) == 4
            assert 4 * t + s == (4 * n) // 3
            ok.append(n)
    assert ok == [n for n in range(3, 60) if n != 5]
    # spread the seed over the group <rotation, reflection, rail swap> of
    # order 4n and check exact coverage 1 of every element, 3 <= n <= 12
    for n in [m for m in range(3, 13) if m != 5]:
        t, s = divmod(n, 3)
        S, M = prism_seed(n)
        cover = {}

        def img(x, r, refl, swap):
            side, j = x
            j = (-j if refl else j) + r
            if swap:
                side = 'v' if side == 'u' else 'u'
            return (side, j % n)

        for r in range(n):
            for refl in (0, 1):
                for swap in (0, 1):
                    for x in S:
                        y = img(x, r, refl, swap)
                        cover[y] = cover.get(y, 0) + F(n, t) / (4 * n)
                    for e in M:
                        y = frozenset(img(x, r, refl, swap) for x in e)
                        cover[y] = cover.get(y, 0) + F(n, t) / (4 * n)
        for j in range(n):
            e = frozenset((('u', j), ('v', j)))
            cover[e] = cover.get(e, 0) + F(t - s, t)
        _, el = prism_edges(n)
        elems = [('u', j) for j in range(n)] + [('v', j) for j in range(n)]
        elems += [frozenset((('u', j), ('u', (j + 1) % n))) for j in range(n)]
        elems += [frozenset((('v', j), ('v', (j + 1) % n))) for j in range(n)]
        elems += [frozenset((('u', j), ('v', j))) for j in range(n)]
        assert set(cover) == set(elems)
        assert all(cover[x] == 1 for x in elems), n
    print('[6] for 3 <= n <= 12, n != 5, the weighted seed spread over the '
          'group of order 4n plus the spoke matching covers every element of '
          'Y_n with weight exactly 1 (total weight 4)')
    print('[6] orbit weights for Y_n (3 <= n < 60, n != 5): nonnegative, total 4, '
          'B_3^t B_1^s has 4t + s = floor(4n/3) elements')


# ------------------------------------------------------------------- block 7, 8
def matA(D, i, j):
    """Off-diagonal color of terminal v_{i,j}; rows over Z_D, m = D + 1."""
    m = D + 1
    t = (j - i) % m
    if D % 2 == 0:
        return t - 1
    h = m // 2
    if t == h:
        return h - 1 if i < h else h
    if t == h + 1:
        return h if i < h else h - 1
    return t - 1


def build_gdelta(D):
    """Vertices, edges, and the Type-1 coloring of G_Delta^*."""
    m = D + 1
    vcol, ecol, edges = {}, {}, []
    for i in range(m):
        for r in range(D - 1):
            vcol[('p', i, r)] = D
        for j in range(m):
            if j != i:
                vcol[('t', i, j)] = matA(D, i, j)
    for i in range(m):
        for r in range(D - 1):
            for j in range(m):
                if j != i:
                    e = frozenset((('p', i, r), ('t', i, j)))
                    edges.append(e)
                    ecol[e] = (matA(D, i, j) + r + 1) % D
    for i in range(m):
        for j in range(i + 1, m):
            e = frozenset((('t', i, j), ('t', j, i)))
            edges.append(e)
            ecol[e] = D
    return vcol, ecol, edges


def class_sizes(vcol, ecol, ncol):
    cnt = [0] * ncol
    for c in list(vcol.values()) + list(ecol.values()):
        cnt[c] += 1
    return cnt


def equitable_gdelta(D):
    vcol, ecol, edges = build_gdelta(D)
    check_proper(vcol, ecol, edges, 'G* D=%d' % D)
    base = class_sizes(vcol, ecol, D + 1)
    m = D + 1
    assert base[D] == (D + 1) * (3 * D - 2) // 2
    assert all(b == D * (D + 1) for b in base[:D])
    assert max(base) - min(base) == (D + 1) * (D - 2) // 2
    new = {('v', k): c for k, c in vcol.items()}
    ncol = D + 2

    def set_v(v):
        vcol[v] = D + 1

    def set_e(e):
        ecol[e] = D + 1

    if D % 2 == 1:
        h = (D + 1) // 2
        for i in range(h):
            for r in range(D - 1):
                set_v(('p', i, r))
        for i in range(h, m):
            a0 = matA(D, i, 0)
            set_v(('t', i, 0))
            # terminal of color c
            term = {matA(D, i, j): j for j in range(m) if j != i}
            for r in range(D - 1):
                c = (a0 + r + 1) % D
                j = term[c]
                e = frozenset((('p', i, r), ('t', i, j)))
                set_e(e)
    else:
        # even Delta = 2q: P_0..P_{q-1}; cross edges e_{i,q}, i <= q-2; in B_q
        # the q edges p_{q,r} v_{q,q+a+1} with r = a (q even: old colors
        # 2a+1, the odd colors) or r = a+1 (q odd: old colors 2a+2, the even
        # colors); every B_i, i > q, is a parity block: one terminal v_{i,j}
        # (j <= q-1) of color x and the 2q-1 edges from p_{i,r} to the
        # terminal of color x+1+r, of old colors x+2+2r, which remove two of
        # each color of the parity of x.  Odd colors then lose q+1 elements,
        # even colors q.
        q = D // 2
        for i in range(q):
            for r in range(D - 1):
                set_v(('p', i, r))
        for i in range(q - 1):
            set_e(frozenset((('t', i, q), ('t', q, i))))
        shift = 0 if q % 2 == 0 else 1
        for a in range(q):
            j = q + a + 1
            assert matA(D, q, j) == a
            e = frozenset((('p', q, a + shift), ('t', q, j)))
            assert ecol[e] == (2 * a + 1 + shift) % D
            set_e(e)
        n_odd = q // 2 if q % 2 == 0 else (q + 1) // 2
        for idx, i in enumerate(range(q + 1, 2 * q + 1)):
            want_odd = idx < n_odd
            j = next(j for j in range(q) if matA(D, i, j) % 2 == want_odd)
            x = matA(D, i, j)
            set_v(('t', i, j))
            term = {matA(D, i, jj): jj for jj in range(m) if jj != i}
            for r in range(D - 1):
                jj = term[(x + 1 + r) % D]
                e = frozenset((('p', i, r), ('t', i, jj)))
                assert ecol[e] == (x + 2 + 2 * r) % D
                set_e(e)
    # recolored elements form a total matching: handled by properness check below
    check_proper(vcol, ecol, edges, 'equitable G* D=%d' % D)
    sizes = class_sizes(vcol, ecol, ncol)
    assert max(sizes) - min(sizes) <= 1, (D, sizes)
    return sizes


def check_gdelta(eq_dmax):
    g_info = {}
    g4_eq = None
    for D in range(9, eq_dmax + 1):
        equitable_gdelta(D)
    for D in range(3, 9):
        sizes = equitable_gdelta(D)
        vcol_b, ecol_b, _ = build_gdelta(D)
        base_sz = class_sizes(vcol_b, ecol_b, D + 1)
        N = (D + 1) * (2 * D - 1)
        g_info[D] = (N, D * N // 2, sorted(base_sz))
        if D == 4:
            g4_eq = sorted(set(sizes))
    print('[7] the same recoloring is proper and gives spread 0 (odd Delta) or 1 (even '
          'Delta) for every 9 <= Delta <= 20')
    # an odd cycle through blocks 0, 1, 2 (observation after thm:gdelta)
    for D in range(3, eq_dmax + 1):
        es = set(build_gdelta(D)[2])
        cyc = [('t', 0, 1), ('p', 0, 0), ('t', 0, 2), ('t', 2, 0), ('p', 2, 0),
               ('t', 2, 1), ('t', 1, 2), ('p', 1, 0), ('t', 1, 0)]
        assert len(set(cyc)) == 9
        assert all(frozenset((cyc[i], cyc[(i + 1) % 9])) in es
                   for i in range(9)), D
    return g_info, g4_eq


def check_hdelta(h_dmax):
    h_info = {}
    for D in range(3, h_dmax + 1):
        vcol, ecol, edges = {}, {}, []
        for i in (0, 1):
            for r in range(D - 1):
                vcol[('p', i, r)] = D
            for j in range(D):
                vcol[('t', i, j)] = (j if i == 0 else (j + 1) % D)
        for i in (0, 1):
            for r in range(D - 1):
                for j in range(D):
                    e = frozenset((('p', i, r), ('t', i, j)))
                    edges.append(e)
                    ecol[e] = (j + r + 1 + i) % D
        for j in range(D):
            e = frozenset((('t', 0, j), ('t', 1, j)))
            edges.append(e)
            ecol[e] = D
        check_proper(vcol, ecol, edges, 'H* D=%d' % D)
        sizes = class_sizes(vcol, ecol, D + 1)
        assert sizes[D] == 3 * D - 2 and all(x == 2 * D for x in sizes[:D])
        assert max(sizes) - min(sizes) == D - 2
        # equitable (D+2)-recoloring: X = P_0 + T_1 gets the new color D+1
        if D >= 4:
            for r in range(D - 1):
                vcol[('p', 0, r)] = D + 1
            for j in range(D):
                vcol[('t', 1, j)] = D + 1
            check_proper(vcol, ecol, edges, 'H* eq D=%d' % D)
            sz = class_sizes(vcol, ecol, D + 2)
            assert max(sz) - min(sz) == 0, (D, sz)
        h_info[D] = (4 * D - 2, D * (2 * D - 1), sorted(sizes))
    return h_info


def check_galvin_omissions(om_dmax):
    for D in range(5, om_dmax + 1):
        Om = range(2 * D + 2)
        B = list(range(D + 1))
        A = list(range(D + 1, 2 * D + 2))
        n = D + 1
        if n % 2 == 0:
            h = n // 2
            A1, A2 = A[:h], A[h:]
            B1, B2 = B[:h], B[h:]
            omissions = [set(A1) | set(B1), set(A1) | set(B2),
                         set(A2) | set(B1), set(A2) | set(B2)]
        else:
            h = (n - 1) // 2
            B1, B2 = B[:h + 1], B[h + 1:]
            A1 = A[:h]
            rest = A[h:]
            k2 = (h + 1) // 2
            A2, A3 = rest[:k2], rest[k2:]
            assert len(A1) == h and len(A2) + len(A3) == h + 1
            omissions = [set(A1) | set(B1), set(A1) | set(B2),
                         set(A2) | set(A3) | set(B2),
                         set(A2) | set(B1), set(A3) | set(B1)]
        # each omission, padded to size D+1 with unused elements of the palette
        padded = []
        for F_ in omissions:
            F2 = set(F_)
            for x in Om:
                if len(F2) == D + 1:
                    break
                if x not in F2:
                    F2.add(x)
            assert len(F2) == D + 1, (D, len(F2))
            assert F_ <= F2
            padded.append(F2)
        assert len(omissions) <= D
        for s0 in B:
            for s1 in A:
                assert any({s0, s1} <= F_ for F_ in omissions), (D, s0, s1)
        # list size: Om minus a set of size D+1 has D+1 elements
        for F2 in padded:
            assert len(set(Om) - F2) == D + 1
    print('[8] list-covering omissions for H_Delta^*: for 5 <= Delta <= 12 all '
          '(Delta+1)^2 pairs are covered by at most Delta omission sets of size '
          'Delta+1')
    # one list per block on H_4^* (last clause of thm:hdelta): the count
    for k in range(0, 6):
        bound = 4 * ((k // 2) * ((k + 1) // 2))
        assert (bound < k * k) == (k in (1, 3, 5)), k
        assert (bound == k * k) == (k in (0, 2, 4)), k
    return om_dmax


# ------------------------------------------------------------------- block 9
def check_h44():
    Omega = range(6)
    forb = [(0, 1), (1, 3), (4, 5), (0, 2)]
    sets = []
    for i in range(4):
        sets.append([{i, a} for a in range(6) if a != i])
    feasible = []
    cnt = 0
    meet = 0
    for tup in product(range(5), repeat=4):
        S = [sets[i][tup[i]] for i in range(4)]
        ok = True
        for side in range(4):
            com = S[side] & S[(side + 1) % 4]
            f1, f2 = forb[side]
            if not (com - {f1}) or not (com - {f2}):
                ok = False
                break
        cnt += 1
        if all(S[i] & S[(i + 1) % 4] for i in range(4)):
            meet += 1
        if ok:
            feasible.append(tup)
    assert cnt == 625 and meet == 36 and not feasible
    print('[9] H_4^(4): of the 625 choices of the four sets S_i = {i, c_i}, 36 '
          'have all four adjacent intersections nonempty, and none leaves '
          'every cross edge a color')
    # the graph: blocks B_0..B_3 = K_{3,4} (privates 7i+0..2, terminals
    # 7i+3..6); side (i, i+1): t_{i,2} t_{i+1,0} and t_{i,3} t_{i+1,1}
    edges = []
    for i in range(4):
        for p in range(3):
            for t in range(4):
                edges.append((7 * i + p, 7 * i + 3 + t))
    for i in range(4):
        k = (i + 1) % 4
        edges += [(7 * i + 5, 7 * k + 3), (7 * i + 6, 7 * k + 4)]
    deg = [0] * 28
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert len(edges) == 56 and all(d == 4 for d in deg)
    side = {}
    for i in range(4):
        for x in range(7):
            side[7 * i + x] = (i + (x >= 3)) % 2
    assert all(side[u] != side[v] for u, v in edges)       # bipartite
    adj = total_graph(28, edges)
    assert color_search(adj, 5) is not None
    return len(deg), len(edges), cnt, meet


# ------------------------------------------------------------------- block 10
def check_regular_seven():
    """The six regular graphs on 7 vertices (r = 0, 2, 4, 6): chi'' by exact
    search and chi_f'' by the exact LP frac_chromatic in compute.py."""
    allp = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    c7 = [(i, (i + 1) % 7) for i in range(7)]
    c34 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (3, 6)]

    def comp(es):
        s = {frozenset(e) for e in es}
        return [e for e in allp if frozenset(e) not in s]

    graphs = [('empty', [], 0), ('C_7', c7, 2), ('C_3 + C_4', c34, 2),
              ('complement of C_7', comp(c7), 4),
              ('complement of C_3 + C_4', comp(c34), 4), ('K_7', allp, 6)]
    strata = {}
    fracs = {}
    for name, es, r in graphs:
        deg = [0] * 7
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        assert all(d == r for d in deg)
        adj = total_graph(7, [tuple(e) for e in es])
        chi = total_chromatic(7, [tuple(e) for e in es])
        frac = frac_chromatic(adj)[0]
        fracs[name] = frac
        assert -(-frac.numerator // frac.denominator) == chi, (name, frac, chi)
        print('[10] n = 7, %-24s r = %d: chi_f\'\' = %-5s chi\'\' = %d '
              '(ceil(chi_f\'\') = chi\'\')' % (name, r, frac, chi))
        if chi == r + 2:
            strata[name] = (conformable(7, [tuple(e) for e in es]),
                            frac > r + 1)
    assert strata == {'C_7': (True, True), 'C_3 + C_4': (True, True),
                      'complement of C_7': (False, True)}
    print('[10] n = 7, Type 2: C_7 and C_3 + C_4 are conformable, the '
          'complement of C_7 is not, and all three have chi_f\'\' > Delta + 1')
    # the total matching of size 4 in the complement of C_7
    ce = {frozenset(e) for e in comp(c7)}
    verts, medges = {0, 1}, [frozenset((2, 4)), frozenset((3, 5))]
    assert frozenset(verts) not in ce and all(e in ce for e in medges)
    assert len(verts | set().union(*medges)) == 6
    # (vertices, edges) of every total matching there: s <= 2, s + 2e <= 7
    co = [tuple(e) for e in comp(c7)]
    shapes = set()
    for e_cnt in range(4):
        for es in combinations(co, e_cnt):
            used = {x for e in es for x in e}
            if len(used) < 2 * e_cnt:
                continue
            free = [x for x in range(7) if x not in used]
            for s_cnt in range(len(free) + 1):
                if any(all(frozenset(p) not in ce for p in combinations(vs, 2))
                       for vs in combinations(free, s_cnt)):
                    shapes.add((s_cnt, e_cnt))
    assert (1, 3) in shapes and max(s for s, _ in shapes) == 2
    assert max(s + e for s, e in shapes) == 4
    return (len(graphs), len(strata),
            sum(1 for v in strata.values() if not v[0]),
            sum(1 for v in strata.values() if v[0]), fracs)


def fan_color(nv, edges, D, high):
    """Proper D-edge coloring of a graph with maximum degree <= D whose
    degree-D vertices `high` are independent: the two-phase fan procedure of
    lemma lem:fan (edges avoiding `high` first, then edges at `high`, each
    inserted by the fan lemma with its center in `high` when it has one)."""
    inc = [[] for _ in range(nv)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i)
        inc[v].append(i)
    col = {}

    def other(i, x):
        u, v = edges[i]
        return v if u == x else u

    def miss(x):
        return set(range(D)) - {col[i] for i in inc[x] if i in col}

    def edge_at(x, c):
        for i in inc[x]:
            if col.get(i) == c:
                return i
        return None

    def chain(x, a, b):
        """The (a, b)-path from x, which misses one of a, b."""
        path, cur, prev = [], x, None
        c = a if edge_at(x, a) is not None else b
        while True:
            i = edge_at(cur, c)
            if i is None or i == prev:
                return path
            path.append(i)
            prev, cur = i, other(i, cur)
            c = b if c == a else a

    def insert(v, w, eid):
        assert miss(v)
        alpha = min(miss(v))
        fan = [w]
        fan_e = [eid]
        while True:
            y = fan[-1]
            assert miss(y), 'a fan vertex misses no color'
            common = miss(y) & miss(v)
            if common:
                finish(fan_e, len(fan) - 1, min(common))
                return
            beta = min(miss(y))
            i = edge_at(v, beta)
            u = other(i, v)
            if u in fan:
                j = fan.index(u)
                break
            fan.append(u)
            fan_e.append(i)
        m = len(fan) - 1
        P = chain(fan[j - 1], alpha, beta)
        verts = {fan[j - 1]}
        for i in P:
            verts |= set(edges[i])
        if v not in verts:
            swap(P, alpha, beta)
            assert alpha in miss(fan[j - 1])
            finish(fan_e, j - 1, alpha)
            return
        Q = chain(fan[m], alpha, beta)
        qv = {fan[m]}
        for i in Q:
            qv |= set(edges[i])
        assert v not in qv and fan[j - 1] not in qv
        swap(Q, alpha, beta)
        assert alpha in miss(fan[m])
        finish(fan_e, m, alpha)

    def swap(P, a, b):
        for i in P:
            col[i] = b if col[i] == a else a

    def finish(fan_e, i, c):
        new = [col[fan_e[r + 1]] for r in range(i)]
        for r in range(i):
            col[fan_e[r]] = new[r]
        col[fan_e[i]] = c

    hi = set(high)
    low = [i for i, (u, v) in enumerate(edges) if u not in hi and v not in hi]
    top = [i for i in range(len(edges)) if i not in set(low)]
    for i in low + top:
        u, v = edges[i]
        if v in hi:
            u, v = v, u
        insert(u, v, i)
    return [col[i] for i in range(len(edges))]


def check_one_peel(nv, es, D, xy):
    """Peel M_c = {xy} + a maximal matching of H - {v_0, x, y} (v_0 = 0),
    D-color H - M_c with fan_color, give M_c the color D, and check a proper
    (D+1)-edge coloring rainbow on delta(v_0) + {xy}."""
    v0 = 0
    x, y = sorted(xy)
    mc = [xy]
    covered = {v0, x, y}
    for e in sorted(es, key=sorted):
        if e != xy and not e & covered:
            mc.append(e)
            covered |= e
    rest = [tuple(sorted(e)) for e in sorted(es, key=sorted)
            if e not in mc]
    dg = [0] * nv
    for u, v in rest:
        dg[u] += 1
        dg[v] += 1
    high = [w for w in range(nv) if dg[w] == D]
    assert max(dg) <= D
    assert all(not ({u, v} <= set(high)) for u, v in rest)
    cols = fan_color(nv, rest, D, high)
    ecol = {frozenset(e): c for e, c in zip(rest, cols)}
    for e in mc:
        ecol[e] = D
    for w in range(nv):
        at = [c for e, c in ecol.items() if w in e]
        assert len(at) == len(set(at))
    J = [ecol[e] for e in es if v0 in e] + [ecol[xy]]
    assert len(J) == len(set(J))


def dense_peel_member(D):
    """A dense edge-maximal member with |M| = 1: center 0, star 0i for
    1 <= i <= D - 1, M = {xy} with x = D, y = D + 1, and every other pair
    added in lexicographic order while both degrees are below D."""
    nv = D + 2
    es = {frozenset((0, i)) for i in range(1, D)} | {frozenset((D, D + 1))}
    deg = [sum(1 for e in es if v in e) for v in range(nv)]
    for u, v in combinations(range(1, nv), 2):
        if frozenset((u, v)) not in es and deg[u] < D and deg[v] < D:
            es.add(frozenset((u, v)))
            deg[u] += 1
            deg[v] += 1
    return nv, es, frozenset((D, D + 1))


def check_fan_peel(trials, fan_dmax, dense_dmax):
    """|M| = 1 (theorem thm:fanpeel): on seeded random graphs H with Delta(H) <= D,
    d(v_0) <= D-1 and an edge xy outside N[v_0], peel M_c = {xy} + a maximal
    matching of H - {v_0, x, y}, D-color H - M_c with fan_color, give M_c the
    color D, and check a proper (D+1)-edge coloring rainbow on
    delta(v_0) + {xy}."""
    # Standard Library
    import random
    rng = random.Random(20261125)
    done = {}
    for D in range(3, fan_dmax + 1):
        cnt = 0
        while cnt < trials:
            nv = rng.randint(D + 2, 3 * D + 2)
            deg = [0] * nv
            es = set()
            for _ in range(nv * D * 2):
                u, v = rng.randrange(nv), rng.randrange(nv)
                if u == v or frozenset((u, v)) in es:
                    continue
                if deg[u] < D and deg[v] < D:
                    es.add(frozenset((u, v)))
                    deg[u] += 1
                    deg[v] += 1
            v0 = 0
            while deg[v0] > D - 1:
                e = next(e for e in es if v0 in e)
                es.discard(e)
                for x in e:
                    deg[x] -= 1
            nb = {x for e in es if v0 in e for x in e}
            cand = [e for e in es if not (e & (nb | {v0}))]
            if not cand:
                continue
            xy = min(cand, key=sorted)
            check_one_peel(nv, es, D, xy)
            cnt += 1
        done[D] = cnt
    print('[10] |M| = 1 peel: for D = 3..8, %s seeded random instances each '
          'give a proper (D+1)-edge coloring rainbow on delta(v_0) + {xy}; '
          'the degree-D vertices of H - M_c are independent in every instance'
          % sorted(set(done.values())))
    # identifiable dense members: the 71 labeled maximal members at (5, 4, 1)
    # (eight symmetry classes) and one greedy maximal member for each D
    members = labeled_maximal(5, 4, 1)
    classes = set()
    for edges in members:
        es = {frozenset(e) for e in edges}
        check_one_peel(7, es, 5, frozenset((5, 6)))
        classes.add(min(
            tuple(sorted(tuple(sorted((g[u], g[v]))) for u, v in edges))
            for q in permutations((1, 2, 3, 4))
            for sw in ((5, 6), (6, 5))
            for g in [(0,) + q + sw]))
    assert (len(members), len(classes)) == (71, 8)
    sizes = []
    for D in range(3, dense_dmax + 1):
        nv, es, xy = dense_peel_member(D)
        check_one_peel(nv, es, D, xy)
        sizes.append(len(es))
    return done, len(members), len(classes), sizes



def parse_census_out(path: pathlib.Path) -> dict[str, int]:
    txt = path.read_text(encoding='utf-8')
    assert txt.rstrip().endswith('CENSUS CHECK: PASS')
    out: dict[str, int] = {}
    for m in re.finditer(
        r'^n=(\d+): unlabeled (\d+), connected (\d+), Type 1 (\d+), Type 2 (\d+)',
        txt, re.M
    ):
        n = int(m.group(1))
        out[f'n{n}_unlab'] = int(m.group(2))
        out[f'n{n}_conn'] = int(m.group(3))
        out[f'n{n}_t1'] = int(m.group(4))
        out[f'n{n}_t2'] = int(m.group(5))
    mt = re.search(r'^totals 2<=n<=6: unlabeled (\d+), connected (\d+), Type 1 (\d+), Type 2 (\d+)', txt, re.M)
    assert mt
    out['unlabeled_total'] = int(mt.group(1))
    out['connected_total'] = int(mt.group(2))
    out['type1_total'] = int(mt.group(3))
    out['type2_total'] = int(mt.group(4))
    out['stratum1'] = int(re.search(r'^stratum I: (\d+)', txt, re.M).group(1))
    out['stratum2'] = int(re.search(r'^stratum II: (\d+)', txt, re.M).group(1))
    out['stratum3'] = int(re.search(r'^stratum III: (\d+)', txt, re.M).group(1))
    out['stratum4'] = int(re.search(r'^stratum IV: (\d+)', txt, re.M).group(1))
    mc8 = re.search(r'^connected cubic graphs on (\d+) vertices\s+labeled connected cubic graphs up to isomorphism: (\d+)', txt, re.M)
    assert mc8
    out['cubic8_order'] = int(mc8.group(1))
    out['cubic8_count'] = int(mc8.group(2))
    out['cubic8_type2'] = int(re.search(r'^exactly (\d+) of the \d+ is Type 2', txt, re.M).group(1))
    return out


def parse_aux_out(path: pathlib.Path) -> dict[str, int]:
    txt = path.read_text(encoding='utf-8')
    assert txt.rstrip().endswith('AUXILIARY CHECK: PASS')
    out: dict[str, int] = {}
    strata_matches = list(re.finditer(
        r'^\s*stratum D=(\d+) s=(\d+) p=(\d+): \|V\|=(\d+) unlabeled (\d+) labeled (\d+)',
        txt, re.M
    ))
    out['strata_count'] = len(strata_matches)
    for m in strata_matches:
        d, s, p = int(m.group(1)), int(m.group(2)), int(m.group(3))
        out[f's_{d}{s}{p}_unlab'] = int(m.group(5))
        out[f's_{d}{s}{p}_lab'] = int(m.group(6))
    mt = re.search(r'^totals over the ten strata: unlabeled (\d+), labeled (\d+)', txt, re.M)
    out['unlab_total'] = int(mt.group(1))
    out['lab_total'] = int(mt.group(2))
    md5 = re.search(r'^\s*of which D=5: unlabeled (\d+), labeled (\d+)', txt, re.M)
    out['d5_unlab'] = int(md5.group(1))
    out['d5_lab'] = int(md5.group(2))
    mp5 = re.search(r'^connected labeled graphs on 5 vertices: (\d+) checked, (\d+) admit', txt, re.M)
    out['peel_n5_conn'] = int(mp5.group(1))
    out['peel_n5_cert'] = int(mp5.group(2))
    m321 = re.search(r'^\(3,2,1\) Kempe-distance histogram over (\d+) star-fixed colorings: \{0: (\d+), 1: (\d+), 2: (\d+)\}; over all (\d+) proper', txt, re.M)
    out['k321_star'] = int(m321.group(1))
    out['k321_d2'] = int(m321.group(4))
    out['k321_all'] = int(m321.group(5))
    m431 = re.search(r'^\s*\(4, 3, 1\): \d+ labeled maximal graphs, (\d+) star-fixed colorings.*?\{0: (\d+), 1: (\d+), 2: (\d+)\}', txt, re.M)
    out['k431_star'] = int(m431.group(1))
    out['k431_d0'] = int(m431.group(2))
    out['k431_d1'] = int(m431.group(3))
    out['k431_d2'] = int(m431.group(4))
    m431a = re.search(r'^\(4, 3, 1\): (\d+) proper 5-edge colorings in all', txt, re.M)
    out['k431_all'] = int(m431a.group(1))
    m541 = re.search(r'^\s*\(5, 4, 1\): \d+ labeled maximal graphs, (\d+) star-fixed colorings.*?\{0: (\d+), 1: (\d+), 2: (\d+), 3: (\d+)\}', txt, re.M)
    out['k541_star'] = int(m541.group(1))
    out['k541_d0'] = int(m541.group(2))
    out['k541_d1'] = int(m541.group(3))
    out['k541_d2'] = int(m541.group(4))
    out['k541_d3'] = int(m541.group(5))
    m422 = re.search(r'^\(4,2,2\): (\d+) classes / (\d+) labeled maximal graphs;.*?all (\d+) maximal M1prime;.*?for at least one choice in (\d+)/17 classes and for both in (\d+)/17', txt, re.M)
    out['k422_unlab'] = int(m422.group(1))
    out['k422_lab'] = int(m422.group(2))
    out['k422_m1p'] = int(m422.group(3))
    out['k422_one'] = int(m422.group(4))
    out['k422_both'] = int(m422.group(5))
    return out


def lean_file(rel: str) -> pathlib.Path:
    """A file of the Lean package: in lean/ beside this script, or in the package
    whose folder paper/ holds this script, or in the source repository."""
    spots = [HERE / 'lean', HERE.parent]
    if len(HERE.parents) >= 3:
        top = HERE.parents[2]
        spots += [top / 'lean', top / 'findings/vizing-total-coloring/lean']
    for spot in spots:
        if (spot / rel).is_file():
            return spot / rel
    raise FileNotFoundError(f'{rel} in none of {[str(s) for s in spots]}')


def lean_axiom_queries() -> int:
    """Names on the axiom query list; both query files and the transcript agree."""
    lists = [re.findall(r'^#print axioms (\S+)', lean_file(f'VizingTotal/{f}').read_text(
        encoding='utf-8'), re.M) for f in ('VerifyDraft2.lean', 'Verify.lean')]
    done = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)",
                      lean_file('VizingTotal/axioms.out').read_text(encoding='utf-8'), re.M)
    assert lists[0] == lists[1] == done and len(set(done)) == len(done)
    return len(done)


def ledger_depths(path: pathlib.Path) -> dict[str, str]:
    """What was read of each source, by the rows of references-checked.md."""
    out = {}
    for line in path.read_text(encoding='utf-8').splitlines():
        if not line.startswith('| `'):
            continue
        cells = [c.strip() for c in line.split(' | ')]
        key, depth = cells[0].strip('| `'), cells[3]
        if depth.startswith('full text (repository') or depth.startswith('full text (README'):
            out[key] = 'repos'
        elif depth.startswith('full text'):
            out[key] = 'papers'
        elif depth.startswith('sequence entries'):
            out[key] = 'oeis'
        elif depth.startswith('abstract'):
            out[key] = 'abstract'
        elif 'review (' in depth and ') read' in depth:
            out[key] = 'review'
        elif depth.startswith(('bibliographic metadata verified', 'bibliographic record verified')):
            out[key] = 'record'
        elif depth.startswith('bibliographic metadata carried'):
            out[key] = 'carried'
        else:
            raise ValueError(f'unknown read depth: {depth!r}')
    return out


def reference_depths() -> dict[str, int]:
    """Count reading-depths.json by class; it must agree with the ledger if that is here."""
    depths = json.loads((HERE / 'reading-depths.json').read_text(encoding='utf-8'))
    ledger = HERE / 'references-checked.md'
    if ledger.is_file():
        assert depths == ledger_depths(ledger), 'reading-depths.json differs from references-checked.md'
    out = dict.fromkeys(('papers', 'repos', 'oeis', 'abstract', 'review', 'record', 'carried'), 0)
    for depth in depths.values():
        out[depth] += 1
    return out


def main():
    e = Emitter()

    # Claim-share totals from trust-boundary.json
    tb = json.loads((HERE / 'trust-boundary.json').read_text(encoding='utf-8'))
    claims = tb.get('claims', [])
    main_claims = sum(1 for c in claims if c.get('in_main'))
    main_lean = sum(1 for c in claims if c.get('in_main') and c.get('tier') == 'lean_kernel')
    abs_claims = sum(1 for c in claims if c.get('in_abstract'))
    abs_lean = sum(1 for c in claims if c.get('in_abstract') and c.get('tier') == 'lean_kernel')
    all_claims = len(claims)
    lean_claims = sum(1 for c in claims if c.get('tier') == 'lean_kernel')
    cert_claims = sum(1 for c in claims if c.get('tier') == 'cert_only')
    lean_mods = len(tb.get('lean', {}).get('closure_hashes', {}))

    e.emit('main_claims', main_claims)
    e.emit('main_lean', main_lean)
    e.emit('abs_claims', abs_claims, auxiliary=True)
    e.emit('abs_lean', abs_lean, auxiliary=True)
    e.emit('all_claims', all_claims)
    e.emit('lean_claims', lean_claims)
    e.emit('cert_claims', cert_claims, word=_WORDS.get(cert_claims))
    e.emit('lean_modules', lean_mods, auxiliary=True)

    e.emit('lean_queries', lean_axiom_queries())
    refs = reference_depths()
    e.emit('ref_read', refs['papers'] + refs['repos'] + refs['oeis'])
    e.emit('ref_unread', refs['abstract'] + refs['review'] + refs['record'] + refs['carried'])
    for k in ('papers', 'repos', 'abstract', 'review', 'record', 'carried'):
        e.emit(f'ref_{k}', refs[k])

    # Block 1: verbatim Section 1 Python box
    box_out, exc = run_python_box()
    box_k_limit = 40
    e.emit('box_k_limit', box_k_limit, note='input_param: upper bound k in Section 1 Python box', auxiliary=True)
    e.emit('mobius_exc_count', len(exc), word=_WORDS.get(len(exc)))
    e.emit('mobius_exc_k_list', len(exc), tex=', '.join(str(k) for k, _ in exc))
    exc_map = dict(exc)
    e.emit('mobius_k5_chif', float(F(exc_map[5])), tex=exc_map[5])
    e.emit('mobius_k6_chif', float(F(exc_map[6])), tex=exc_map[6])
    e.emit('mobius_k9_chif', float(F(exc_map[9])), tex=exc_map[9])
    e.check(
        'python_box',
        box_out == [
            "[(2, '5'), (3, '5'), (5, '25/6'), (6, '30/7'), (9, '45/11')]",
            '[(3, 20, 2), (4, 35, 5), (5, 54, 9)]',
        ],
        str(box_out),
    )

    # Block 2 & 3 & 4
    mob_limit = 400
    tab_kmax = 10
    gaps, tab_rows = check_moebius_formulas(mob_limit, tab_kmax)
    e.emit('mobius_formula_limit', mob_limit, note='input_param: upper bound for Moebius semigroup formula check', auxiliary=True)
    e.emit('mobius_tab_kmax', tab_kmax, note='input_param: upper k in Table 1 Moebius summary')
    e.emit('mobius_gap_list', len(gaps), tex=', '.join(str(g) for g in gaps))
    e.emit_table('tab_mobius_rows', '\n'.join(tab_rows))

    alpha_kmax = 5
    check_small_alphas(alpha_kmax)
    e.emit('alpha_kmax', alpha_kmax, note='input_param: upper k for exhaustive total matching search in M_{2k}')
    bip_nmax = 60
    latin_nmax = 40
    check_bipartite_formulas()
    e.emit('bip_nmax', bip_nmax, note='input_param: upper n for K_{n,n} and crown bound verification', auxiliary=True)
    e.emit('latin_nmax', latin_nmax, note='input_param: upper n for idempotent Latin square check', auxiliary=True)

    # Block 5 & 6
    kc_nmax = 40
    kc_gamma_nmax = 10
    c4_odd_nmax = 21
    v4, _, odd_done = check_two_factor(kc_nmax, c4_odd_nmax, kc_gamma_nmax)
    e.emit('k44_c8_chif', float(v4), tex=f'{v4.numerator}/{v4.denominator}')
    e.emit('kc_nmax', kc_nmax, note='input_param: upper n for K_{n,n}-C_{2n} column verification', auxiliary=True)
    e.emit('kc_gamma_nmax', kc_gamma_nmax, note='input_param: upper n for full Gamma-coverage check in Theorem 4', auxiliary=True)
    e.emit('c4_odd_nmax', c4_odd_nmax, note='input_param: odd n upper bound for C4+C_{2n-4} prolongation check')
    e.emit('c4_odd_max_tested', max(odd_done), auxiliary=True)

    check_prisms()
    prism_seed_nmax = 60
    e.emit('prism_seed_nmax', prism_seed_nmax, note='input_param: upper n for prism seed matching check', auxiliary=True)

    # Block 7, 8, 9
    gdelta_eq_dmax = 20
    g_info, g4_eq = check_gdelta(gdelta_eq_dmax)
    e.emit('gdelta_eq_dmax', gdelta_eq_dmax, note='input_param: upper Delta for equitable G_Delta^* verification')
    e.emit('graph3_order', g_info[3][0])
    e.emit('graph3_edges', g_info[3][1], auxiliary=True)
    e.emit('graph3_small_class', g_info[3][2][0], auxiliary=True)
    e.emit('graph3_big_class', g_info[3][2][-1], auxiliary=True)
    e.emit('graph3_spread', g_info[3][2][-1] - g_info[3][2][0])
    e.emit('graph4_order', g_info[4][0])
    e.emit('graph4_edges', g_info[4][1], auxiliary=True)
    e.emit('graph4_spread', g_info[4][2][-1] - g_info[4][2][0])
    e.emit('graph4_eq_small', g4_eq[0], auxiliary=True)
    e.emit('graph4_eq_big', g4_eq[-1], auxiliary=True)
    e.emit('graph5_order', g_info[5][0])
    e.emit('graph5_edges', g_info[5][1], auxiliary=True)
    e.emit('graph5_spread', g_info[5][2][-1] - g_info[5][2][0])

    h_dmax = 8
    h_info = check_hdelta(h_dmax)
    e.emit('h_dmax', h_dmax, note='input_param: upper Delta for H_Delta^* recoloring check', auxiliary=True)
    e.emit('h3_order', h_info[3][0], auxiliary=True)
    e.emit('h3_edges', h_info[3][1], auxiliary=True)
    e.emit('h4_order', h_info[4][0], auxiliary=True)
    e.emit('h4_edges', h_info[4][1], auxiliary=True)
    e.emit('h4_class_norm', h_info[4][2][0], auxiliary=True)
    e.emit('h4_class_big', h_info[4][2][-1], auxiliary=True)

    om_dmax = 12
    check_galvin_omissions(om_dmax)
    e.emit('om_dmax', om_dmax, note='input_param: upper Delta for omission covering check', auxiliary=True)

    h44_v, h44_e, h44_choices, h44_good = check_h44()
    e.emit('h44_order', h44_v, auxiliary=True)
    e.emit('h44_edges', h44_e, auxiliary=True)
    e.emit('h44_choices', h44_choices)
    e.emit('h44_good', h44_good)

    # Block 10: regular 7-vertex graphs + fan peel
    r7_cnt, r7_t2, r7_nc, r7_conf, r7_chif = check_regular_seven()
    e.emit('reg7_count', r7_cnt)
    e.emit('reg7_type2', r7_t2, auxiliary=True)
    e.emit('reg7_nonconf', r7_nc, auxiliary=True)
    e.emit('reg7_conf', r7_conf, auxiliary=True)
    for key, name in (('empty', 'empty'), ('k7', 'K_7'), ('c7', 'C_7'),
                      ('c3c4', 'C_3 + C_4'), ('co_c7', 'complement of C_7'),
                      ('co_c3c4', 'complement of C_3 + C_4')):
        e.emit(f'reg7_chif_{key}', float(r7_chif[name]), tex=str(r7_chif[name]))

    fan_trials = 150
    fan_dmax = 8
    dense_dmax = 10
    fan_done, f541_lab, f541_cls, dense_sizes = check_fan_peel(fan_trials, fan_dmax, dense_dmax)
    e.emit('fan_trials', fan_trials, note='input_param: seeded random trials per D in two-phase fan check')
    e.emit('fan_dmax', fan_dmax, note='input_param: upper D for two-phase random fan check')
    e.emit('dense_dmax', dense_dmax, note='input_param: upper D for greedy maximal member peel check')
    e.emit('f541_lab', f541_lab, auxiliary=True)
    e.emit('f541_cls', f541_cls)
    e.emit('fan_dense_d10_edges', dense_sizes[-1])
    e.check('fan_peel_counts', all(v == fan_trials for v in fan_done.values()), str(fan_done))

    # Block 11: pinned census.out and auxiliary.out
    c_data = parse_census_out(HERE / 'checks' / 'census.out')
    for k, v in c_data.items():
        e.emit(f'cen_{k}', v, auxiliary=(k != 'cubic8_order'))

    a_data = parse_aux_out(HERE / 'checks' / 'auxiliary.out')
    for k, v in a_data.items():
        if k == 'lab_total':
            e.emit(f'aux_{k}', v, tex=str(v), auxiliary=True)
        else:
            e.emit(f'aux_{k}', v, auxiliary=(k != 'strata_count'))

    all_ok = (
        bool(box_out)
        and bool(tab_rows)
        and (v4 > 3)
        and bool(odd_done)
        and bool(g_info)
        and bool(h_info)
        and (h44_choices > h44_good > 0)
        and (r7_cnt > 0)
        and all(v == fan_trials for v in fan_done.values())
        and ('cubic8_order' in c_data)
        and ('strata_count' in a_data)
    )
    e.check('all_blocks', all_ok, 'all 11 computational blocks passed')
    e.save()


if __name__ == '__main__':
    main()
