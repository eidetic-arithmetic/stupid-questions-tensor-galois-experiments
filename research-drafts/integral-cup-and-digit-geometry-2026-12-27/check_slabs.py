"""A direct persistence check on finite periodic slabs. Python standard library."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, comb, inf

from check_hear import degrees


def infinite(k):
    """Presence of finite bars only. Every recorded multiplicity is countable."""
    Q = 0
    d = []
    original = k
    seen = set()
    while len(k) > 1:
        q, *v = sorted(k)
        a = [x-q for x in v]
        Q += q
        d += [Q]*a.count(0)
        for j in range(len(a)):
            for S in combinations(a, j+1):
                for t in range(sum(S), sum(S)+q-min(S)):
                    seen.add((j, t+j*Q, t+(j+1)*Q))
        k = [q]+[x for x in a if x]
    assert tuple(d) == degrees(original)
    return seen


def recover(bars):
    if not bars:
        return (1,)
    Q = min(d-b for _, b, d in bars)
    short = defaultdict(list)
    for j, b, d in bars:
        if d-b == Q:
            short[j].append(b)
    k = [1+max(short[0])]
    total = 0
    for j in range(len(short)):
        new = min(short[j])-j*Q
        k.append(Q+new-total)
        total = new
    return tuple(k)


@lru_cache(None)
def periodic(k, N):
    """Finite recursion. Keys are (degree, birth, death)."""
    if len(k) == 1:
        return Counter({(0, 0, inf): 1})
    q, *v = sorted(k)
    a = [x-q for x in v]
    z = a.count(0)
    child = tuple(sorted([q]+[x for x in a if x]))
    raw = Counter()
    for (j, b, d), n in periodic(child, N).items():
        for h in range(z+1):
            raw[j+h, b, d] += n*comb(z, h)
    cells, births, deaths = Counter(), Counter(), Counter()
    for j in range(len(a)+1):
        for S in combinations(a, j):
            for t in range(sum(S), sum(S)+q):
                cells[j, t] += N**len(a)
    for (j, b, d), n in raw.items():
        births[j, b] += n
        deaths[j, d] += n
    for t in range(sum(a)+q):
        prev = 0
        for j in range(len(a)+1):
            prev = cells[j, t]-births[j, t]-deaths[j-1, t]-prev
            assert prev >= 0
            if prev:
                raw[j, t, t] += prev
        assert prev == 0
    return Counter({(j, b+j*q, d+(j+1)*q): n for (j, b, d), n in raw.items()})


def direct(k, N, p):
    """No subtraction. Use the actual cells in the original dimension.

    Vertex orbits modulo N ker(k) have height h and coordinates modulo N.
    Every residue vector of the correct height mod N lifts by primitivity.
    At width sum(k) the projection along the first axis is already full.
    """
    K = sum(k)
    r = len(k)
    residues = defaultdict(list)
    for v in product(range(N), repeat=r):
        residues[sum(x*y for x, y in zip(v, k)) % N].append(v)
    assert all(len(residues[t]) == N**(r-1) for t in range(N))
    labels = []
    for j in range(r+1):
        for S in combinations(range(r), j):
            wt = sum(k[i] for i in S)
            for h in range(K-wt+1):
                for v in residues[h % N]:
                    labels.append((h+wt, j, h, v, S))
    labels.sort()
    pos = {c: i for i, c in enumerate(labels)}
    live, pivots = set(), {}
    bars = Counter()
    for i, (w, j, h, v, S) in enumerate(labels):
        col = {}
        for u, x in enumerate(S):
            T = S[:u]+S[u+1:]
            nv = v[:x]+((v[x]+1) % N,)+v[x+1:]
            upper = pos[w, j-1, h+k[x], nv, T]
            lower = pos[w-k[x], j-1, h, v, T]
            assert upper < i and lower < i
            col[upper] = (-1)**u % p
            col[lower] = -(-1)**u % p
        while col:
            top = max(col)
            if top not in pivots:
                live.remove(top)
                scalar = pow(col[top], -1, p)
                pivots[top] = {x: a*scalar % p for x, a in col.items()}
                b, dim = labels[top][:2]
                if b != w:
                    bars[dim, b, w] += 1
                break
            scale = col[top]
            for row, a in pivots[top].items():
                cur = (col.get(row, 0)-scale*a) % p
                if cur:
                    col[row] = cur
                else:
                    col.pop(row, None)
        else:
            live.add(i)
    for i in live:
        w, j = labels[i][:2]
        bars[j, w, inf] += 1
    return bars, len(labels)


def main():
    assert __debug__
    total = 0
    for r, cap in enumerate([50, 24, 16, 11, 9, 8], start=2):
        n = 0
        for k in combinations_with_replacement(range(1, cap+1), r):
            if gcd(*k) != 1:
                continue
            assert recover(infinite(k)) == k
            n += 1
        total += n
        print("recovery: length", r, "entries through", cap, "lists", n)
    print("recovered", total, "primitive lists and matched all graph degrees")
    print("infinite (2,3,5,7):", sorted(infinite((2, 3, 5, 7))))
    print("finite (2,2,3), N=2:", sorted(periodic((2, 2, 3), 2).items()))
    tests = [(k, N) for r in range(2, 5)
             for k in combinations_with_replacement(range(1, 6), r)
             if sum(k) <= 12 and gcd(*k) == 1 for N in [1, 2]]
    tests += [((2, 3, 5, 7), 3), ((2, 2, 3), 5), ((5, 8, 13), 4),
              ((3, 4, 5, 6, 7), 2), ((1, 1, 1, 1, 1, 1), 2)]
    for p in [2, 3, 101]:
        total = 0
        for k, N in tests:
            expected = periodic(k, N)
            d = degrees(k)
            ends = Counter((j, sum(S), inf) for j in range(len(k))
                           for S in combinations(d, j))
            assert Counter({c: n for c, n in expected.items() if c[2] == inf}) == ends
            got, size = direct(k, N, p)
            assert got == expected, (k, N, p, got-expected, expected-got)
            total += size
        print("prime", p, "complete periodic barcodes", len(tests), "cells", total)


if __name__ == "__main__":
    main()
