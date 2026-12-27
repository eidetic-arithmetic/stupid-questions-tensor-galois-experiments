"""Finite consistency tests for Count Only the Turns. Standard library.

On integer lengths the graph has one vertex for each unit strip.
Deleting leaves computes the finite 2-core independently of the recursion.
Finite graphs can have cycles. These are tests of the local moves only.
"""

from collections import deque
from itertools import product
from random import Random
from sys import argv


def add(x, p, k):
    y = x.copy()
    y[p] += k*(sum(x)-x[p])
    return y


def core(x):
    length = sum(x)
    adj = [[] for _ in range(length)]
    words = [[1]*a for a in x]
    for i, a in enumerate(x):
        for t in range(a):
            u = t+length-a
            adj[t].append((u, i, t))
            adj[u].append((t, i, t))
    degree = list(map(len, adj))
    queue = deque(u for u, d in enumerate(degree) if d == 1)
    while queue:
        u = queue.popleft()
        for v, i, t in adj[u]:
            if words[i][t]:
                words[i][t] = 0
                degree[u] -= 1
                degree[v] -= 1
                if degree[v] == 1:
                    queue.append(v)
    assert all(a == 0 or a >= 2 for a in degree)
    return words


def balance(x, flow):
    length = sum(x)
    net = [0]*length
    for a, f in zip(x, flow):
        assert a == len(f) and f == f[::-1]
        for t, v in enumerate(f):
            net[t] -= v
            net[t+length-a] += v
    assert not any(net)


def lift(words, p, k, r, sign=1):
    """Use the four-piece rule on the vector AFTER run p."""
    q_next = sum(map(len, words))-len(words[r])
    z = q_next-len(words[p])
    assert len(words[r]) > q_next
    gap = [0]*z
    period = words[p]+gap+[sign*t for t in words[r][q_next:]]+gap
    result = words.copy()
    result[p] = k*period+words[p]
    return result

def test(labels, lengths):
    d = len(set(labels))
    last = labels[-1]
    x = [1]*d
    x[last] = d
    b = core(x)
    flow = [[0]*a for a in x]
    flow[last][0] = flow[last][-1] = 1
    flow[(last+1) % d][0] = -1
    balance(x, flow)
    r = last
    prev_loss = None
    for p, k in reversed(list(zip(labels[:-1], lengths))):
        z_mass = sum(sum(w) for i, w in enumerate(b) if i not in (p, r))
        y, c, g = add(x, p, k), lift(b, p, k, r), lift(flow, p, k, r, -1)
        assert c == core(y)
        assert all(abs(value) <= bit for w, v in zip(c, g)
                   for bit, value in zip(w, v))
        balance(y, g)
        assert add(list(map(sum, flow)), p, -k) == list(map(sum, g))
        q = sum(x)-x[p]
        loss = sum(sum(w) for i, w in enumerate(b) if i != p)-sum(c[p][:q])
        assert loss >= 0
        if prev_loss is not None:
            assert prev_loss+loss == 2*z_mass
        x, b, flow, r, prev_loss = y, c, g, p, loss
    return sum(x)


def test_dual():
    count = 0
    for x, y, z in product(range(1, 15), repeat=3):
        for h in range(x+y):
            assert ((h+y+z) % (x+y) >= y) == ((h+z) % (x+y) < x)
            assert ((h+x+z) % (x+y) >= x) == ((h+z) % (x+y) < y)
            count += 1
    return count

def test_products(labels, lengths, d):
    """Check multiplicities, truncation cost and signed matrix loss."""
    n = len(lengths)
    x = [[1]*d for _ in range(n+1)]
    x[n][labels[n]] = d
    for i in range(n-1, -1, -1):
        x[i] = add(x[i+1], labels[i], lengths[i])
    A, h, u = [1]*d, [1]*d, 0
    prev = 0
    visits = list(range(n+1, n+d+1))
    nxt = []
    for i in range(n, -1, -1):
        nxt.append(visits[labels[i]])
        visits[labels[i]] = i
    nxt.reverse()
    for i, k in enumerate(lengths):
        p, r = labels[i:i+2]
        assert h[p]+u <= A[p]
        assert all(h[j] <= A[j]+u for j in range(d) if j != p)
        assert sum(a*b for a, b in zip(A, x[i])) == sum(x[0])
        assert max(A) <= 2*A[p] and A[p] >= prev
        assert 4*A[p]*x[i][p] >= sum(x[0])
        W = x[i+1][p]
        Z = sum(x[i])-x[i][p]-x[i][r]
        cost = 2*k*Z+(2*(k+1)*W if (nxt[i]-i) % 2 else 0)
        if i+2 <= n:
            assert cost <= 6*k*Z
            if labels[i+2] != p:
                assert W < Z and lengths[i+1]*Z <= x[i][r] < (2*lengths[i+1]+1)*Z
            l = lengths[i+1]
            for j in range(d):
                e = [int(t == j) for t in range(d)]
                pos = add(add(e, r, l), p, k)
                neg = list(map(abs, add(add(e, r, -l), p, -k)))
                assert all(a >= b for a, b in zip(pos, neg))
                if j not in (p, r):
                    assert pos[p]-neg[p] == 2*k
        u1 = k*(h[p]+u)-u
        h[p] += u+u1
        u = u1
        prev = k*A[p]
        A = [a+(prev if j != p else 0) for j, a in enumerate(A)]


def patch(draw=False):
    """Certify the patch for every positive tail by testing the cone rays."""
    def test_edge(t, i, di, x):
        a, b, c = x
        raw = 7*sum(x)+23*(t*(b+c)+i*(a+c))
        q, h = divmod(raw, 23*(a+b))
        return q, h < 23*x[di]

    cols = [[int(i == j) for i in range(3)] for j in range(3)]
    crop = [(i, j, d) for i in range(-17, 18)
            for j in range(-6, 7) for d in range(2)]
    for n in range(1, 100):
        cols = [add(add(add(c, 2, 1), 1, 1), 0, 1) for c in cols]
        if all(len({test_edge(*edge, c) for c in cols}) == 1 for edge in crop):
            break
    else:
        raise AssertionError("unstable cone comparisons")
    if not draw:
        print("common projected patch", len(crop), "bonds after", n, "copies of 123")
        return
    paths = {True: [], False: []}
    for i, j, d in crop:
        ok = test_edge(i, j, d, cols[0])[1]
        if not d:
            bond = (i, j, i+1, j) if ok else (i+.5, j-.5, i+.5, j+.5)
        else:
            bond = (i, j, i, j+1) if ok else (i-.5, j+.5, i+.5, j+.5)
        paths[ok].append("({:g},{:g})--({:g},{:g})".format(*bond))
    print("% Reproduce with python3 -B check_turns.py --figure")
    print(r"\begin{tikzpicture}[scale=.36,line cap=round]")
    print(r"\clip (-16.8,-5.8) rectangle (17.3,6.3);")
    for ok, style in [(False, "rust!85,line width=.7pt"),
                      (True, "ink,line width=1.18pt")]:
        print(r"\draw["+style+"]")
        for j in range(0, len(paths[ok]), 4):
            print(" ".join(paths[ok][j:j+4]))
        print(";")
    print(r"\end{tikzpicture}")

def main():
    assert __debug__
    if argv[1:] == ["--figure"]:
        patch(True)
        return
    patch()
    print("d, finite graphs at initial stage, largest height count")
    for d, n in [(2, 6), (3, 5), (4, 4), (5, 4)]:
        number = largest = 0
        for labels in product(range(d), repeat=n+1):
            if len(set(labels)) != d or any(i == j for i, j in zip(labels, labels[1:])):
                continue
            for lengths in product((1, 2), repeat=n):
                largest = max(largest, test(labels, lengths))
                number += 1
        print(d, number, largest)
    print("dual face tests", test_dual())
    rng = Random(2712)
    for _ in range(240):
        d = rng.randrange(2, 10)
        labels = [rng.randrange(d)]
        lengths = []
        for _ in range(160):
            p = rng.randrange(d-1)
            labels.append(p+int(p >= labels[-1]))
            lengths.append(rng.choice([1, 1, 1, 2, 3, 17, 10**20]))
        test_products(labels, lengths, d)
    print("integer product tests 240 directives of 160 runs through d=9")


if __name__ == "__main__":
    main()
