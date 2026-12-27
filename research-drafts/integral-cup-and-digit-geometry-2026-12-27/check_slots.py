"""Exact finite tests for How Many Trees Fit in a Slab? No external packages.

Interval endpoints are integers. A length test counts whole half-open
unit intervals. The code does not infer any infinite recurrence by sampling.
"""

from itertools import product
from random import Random


def lengths(x, p, k):
    y = list(x)
    y[p] += k*(sum(x)-x[p])
    return y


def height(x, z):
    L = sum(x)
    return sum((L-a)*b for a, b in zip(x, z))


def form(z):
    return sum(a*a for a in z)-sum(z)**2


def digit(h, k, q):
    return min(k, h//q)


def test_gaps():
    count = 0
    for d in range(2, 6):
        for tail in product((1, 3), repeat=d):
            x = lengths(tail, 0, 1)
            L, q = sum(x), sum(tail)-tail[0]
            for z in product(range(-2, 3), repeat=d):
                gap = height(x, z)
                if abs(gap) >= L:
                    continue
                assert form(z) >= 0
                if form(z) == 0:
                    assert sum(t != 0 for t in z) <= 1
                A = sum(z)-z[0]
                # Only the intervals between these cuts matter.
                for h in {max(0, -gap), q, L-q, q-gap, L-q-gap}:
                    if not (0 <= h < L and 0 <= h+gap < L):
                        continue
                    stable = True
                    for cut in (q, L-q):
                        m = int(h+gap >= cut)-int(h >= cut)
                        w = (sum(z)-m,)+z[1:]
                        assert height(tail, w) == gap-m*q
                        assert form(w)-form(z) == -2*A*(A-m) <= 0
                        assert min(z) <= min(w) <= max(w) <= max(z)
                        if form(w) == form(z):
                            assert A == 0 or z == w
                        else:
                            stable = False
                        count += 1
                    if stable and q <= h < L-q:
                        assert A == 0
    return count


def test_cylinders():
    count = 0
    for d in range(2, 6):
        for tail in product((1, 2), repeat=d):
            for a, b in product(range(1, 5), repeat=2):
                y = lengths(tail, 1, b)
                x = lengths(y, 0, a)
                q, r, L = sum(x)-x[0], sum(y)-y[1], sum(y)
                for initial in [sum(x)]+[sum(x)-u for u in x]:
                    full, early = [0]*L, [0]*L
                    for h in range(initial):
                        j = digit(h, a, q)
                        full[h-j*q] += 1
                        if j < a:
                            early[h-j*q] += 1
                    assert L*max(full) <= 4*initial
                    assert 3*L*min(early[:y[1]]) >= initial
                    for t in (0, b-1):
                        good = sum(early[t*r:(t+1)*r])
                        assert good*3*(b+2) >= initial
                    count += 1
    return count


def test_transport():
    rng = Random(28122026)
    count = 0
    for d in range(3, 9):
        for _ in range(100):
            markers = [-1]+list(range(d-1))
            states, pivots = [], []
            u = [rng.randrange(-4, 5) for _ in range(d-2)]
            u.append(-sum(u))
            last = 0
            runs = []
            for _ in range(80):
                p = markers.index(-1)
                states.append([u[m] if m != -1 else last for m in markers])
                pivots.append(p)
                runs.append(rng.choice([1, 2, 3, 9, 10**10]))
                a = rng.randrange(d-1)
                last = u[a]
                r = markers.index(a)
                markers[p], markers[r] = a, -1
            y = lengths([1]*d, pivots[-1], 1)
            for i in reversed(range(len(states)-1)):
                p, k = pivots[i], runs[i]
                x = lengths(y, p, k)
                z, w = states[i:i+2]
                q, L = sum(x)-x[p], sum(x)
                m = z[p]-w[p]
                delta, final = height(x, z), height(y, w)
                assert form(z) == sum(a*a for a in u) == form(w)
                assert delta-final == m*q
                # Small k permits an independent exact branch intersection.
                if k <= 9:
                    good = 0
                    for j in range(k+1):
                        if not 0 <= j+m <= k:
                            continue
                        lo = max(j*q, (j+m)*q-delta)
                        hi = min(L if j == k else (j+1)*q,
                                 (L if j+m == k else (j+m+1)*q)-delta)
                        good += max(hi-lo, 0)
                    bound = ((k+2)*abs(final) if m == 0 else
                             2*q+2*abs(delta)+k*abs(final))
                    assert L-good <= bound
                count += 1
                y = x
    return count


def test_excursions():
    count = 0
    for d in (3, 4, 5):
        for c in product((-3, 0, 3), repeat=d-1):
            if sum(c):
                continue
            for b in range(-5, 6):
                z = [b]+list(c)
                allowed = [j for j in range(1, d) if abs(b-z[j]) == 1]
                balanced = [j for j in range(d) if b == z[j]]
                for n in range(5):
                    for middle in product(allowed, repeat=n):
                        for end in balanced:
                            walk = (0,)+middle+(end,)
                            if any(p == r for p, r in zip(walk, walk[1:])):
                                continue
                            values = [None]+list(c)
                            moved = []
                            for p, r in zip(walk, walk[1:]):
                                moved.append(values[r])
                                values[p], values[r] = values[r], None
                            assert len(set(moved)) == 1
                            assert all(values[j] == z[j] for j in range(d) if j != end)
                            count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    print("one-letter gap and matching tests", test_gaps())
    print("conditional cylinder distributions", test_cylinders())
    print("exact marker moves", test_transport())
    print("balanced returns through length five", test_excursions())
