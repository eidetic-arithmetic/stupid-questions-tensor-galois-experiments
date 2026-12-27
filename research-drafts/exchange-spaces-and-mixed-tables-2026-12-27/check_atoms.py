"""Every Matrix Forgets a Word. All phases here are exact exponents of z."""
from functools import cache
from itertools import product
from math import prod

bases = (2, 3)
zero = (0, 0)


def size(t):
    return prod(b**n for b, n in zip(bases, t))


def add(t, u):
    return tuple(a+b for a, b in zip(t, u))


def neg(t):
    return tuple(-a for a in t)


def pos(t):
    return tuple(max(a, 0) for a in t)


def box(lo, hi):
    return product(*(range(a, b+1) for a, b in zip(lo, hi)))


def charge(n):
    return int(n == 0) - int(n == 5)


def digits(t, n):
    for b, count in zip(bases, t):
        for _ in range(count):
            n, digit = divmod(n, b)
            yield b, digit
    assert n == 0


def act(state, word, move):
    cost = 0
    for letter in word:
        step = move(state, letter)
        if step is None:
            return None
        state, price = step
        cost += price
    return state, cost


def squares(states, move):
    total = live = 0
    for s in states:
        for n in range(6):
            total += 1
            xy = act(s, ((2, n % 2), (3, n // 2)), move)
            yx = act(s, ((3, n % 3), (2, n // 3)), move)
            if xy is None:
                assert yx is None
            else:
                live += 1
                assert xy == (yx[0], yx[1]+charge(n))
    return total, live


def orbit(Q):
    pts = [i for i in range(Q) if i % 5]
    inverse = {b: pow(b, -1, Q) for b in (2, 3, 6)}
    weights = {}
    x = 1
    price = 0
    for _ in pts:
        assert x not in weights
        weights[x] = price
        destination = x*inverse[6] % Q
        price += charge(6*destination//Q)
        x = x*inverse[2] % Q
    assert x == 1 and price == 0
    assert set(weights) == set(pts)

    def move(x, letter):
        b, a = letter
        y = inverse[b]*x % Q
        if b*y != x+Q*a:
            return None
        return y, weights[x] if b == 3 else 0
    return pts, move


def test_orbit(L):
    Q = 5
    while Q <= 2*3**L:
        Q *= 5
    pts, move = orbit(Q)
    total, live = squares(pts, move)
    assert live == len(pts)
    words = 0
    least = len(pts)
    for x in pts:
        destinations = set()
        for i in range(L+1):
            for j in range(L+1-i):
                t = i, j
                B = size(t)
                y = (x*pow(B, -1, Q)) % Q
                assert y not in destinations
                destinations.add(y)
                n = B*y//Q
                assert act(x, digits(t, n), move)[0] == y
    for i in range(L+1):
        for j in range(L+1-i):
            B = size((i, j))
            counts = [0] * B
            for y in pts:
                counts[B*y//Q] += 1
            assert min(counts) > 0
            least = min(least, min(counts))
            words += B
    return L, Q, len(pts), total, live, words, least


@cache
def multiply(t, n, u, m):
    """Normalize by adjacent swaps y*x -> z^(-charge) x*y."""
    word = list(digits(t, n)) + list(digits(u, m))
    price = 0
    for i in range(1, len(word)):
        while i and word[i-1][0] > word[i][0]:
            v = word[i-1][1] + 3*word[i][1]
            word[i-1:i+1] = (2, v % 2), (3, v//2)
            price -= charge(v)
            i -= 1
    reading = n + size(t)*m
    assert word == list(digits(add(t, u), reading))
    return reading, price


def cuts(t):
    lo = tuple(-(n//2) for n in t)
    hi = add(t, lo)
    states = [(p, f, a) for p in box(lo, hi)
              for f in range(size(pos(neg(p)))) for a in range(size(pos(p)))]

    @cache
    def move(state, letter):
        p, f, a = state
        b, n = letter
        d = (1, 0) if b == 2 else (0, 1)
        q = add(p, d)
        if any(x > y for x, y in zip(q, hi)):
            return None
        old, new = pos(neg(p)), pos(neg(q))
        h = add(old, neg(new))
        ax, cost = multiply(pos(p), a, d, n)
        v, u = divmod(ax, size(h))
        high, low = divmod(f, size(h))
        if u != low:
            return None
        # Undo multiplication on the positive side, then evaluate f(u * _).
        assert multiply(h, u, pos(q), v)[0] == ax
        cost -= multiply(h, u, pos(q), v)[1]
        assert multiply(h, u, new, high)[0] == f
        cost += multiply(h, u, new, high)[1]
        return (q, high, v), cost
    return states, move, lo, hi


def test_cut(t):
    states, move, lo, hi = cuts(t)
    total, live = squares(states, move)
    assert len(states) == prod(sum(b**abs(i) for i in range(l, h+1))
                               for b, l, h in zip(bases, lo, hi))
    blocks = set()
    for n in range(size(t)):
        word = tuple(digits(t, n))
        v, u = divmod(n, size(neg(lo)))
        cost = -multiply(neg(lo), u, hi, v)[1]
        for f in range(size(neg(lo))):
            answer = act((lo, f, 0), word, move)
            assert answer == (((hi, 0, v), cost) if f == u else None)
        blocks.add((u, v))
    assert len(blocks) == size(t)
    move.cache_clear()
    return t, len(states), total, live, len(blocks)


if __name__ == '__main__':
    assert __debug__
    print("L Q dimension squares live basis_words smallest_support")
    for L in range(1, 8):
        print(*test_orbit(L))
    print("target dimension squares live matrix_units")
    for target in [(0, 0), (3, 0), (0, 5), (1, 1), (2, 1), (1, 4),
                   (3, 3), (4, 4), (5, 4)]:
        print(*test_cut(target))
