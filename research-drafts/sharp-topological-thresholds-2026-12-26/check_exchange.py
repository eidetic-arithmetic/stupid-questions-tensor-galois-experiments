"""Direct finite checks of Who Taught the Digits to Count? Standard library."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, prod


def symmetries(p, q):
    """Permute within species and compare every square."""
    for f in permutations(range(p)):
        for g in permutations(range(q)):
            if all(f[n % p] + p*g[n // p] == g[n % q] + q*f[n // q]
                   for n in range(p*q)):
                yield f, g


def digits(n, radices):
    word = []
    for b in radices:
        n, a = divmod(n, b)
        word.append(a)
    assert not n
    return tuple(word)


def value(word, base):
    return sum(a * base**i for i, a in enumerate(word))


def base_symmetries(b, i, j):
    def block(f, k):
        return tuple(value((f[a] for a in digits(n, [b]*k)), b)
                     for n in range(b**k))
    return {(block(f, i), block(f, j)) for f in permutations(range(b))}


def block_checks(b, i, j):
    """Check the longer-word comparison AB=BA at the first joint length."""
    assert gcd(i, j) == 1
    p, q = b**i, b**j
    assert set(symmetries(p, q)) == base_symmetries(b, i, j)
    A, B = [i]*j, [j]*i
    for n in range(b**(2*i*j)):
        for lengths in (A+B, B+A):
            w = digits(n, [b**k for k in lengths])
            string = [a for x, k in zip(w, lengths)
                      for a in digits(x, [b]*k)]
            assert value(string, b) == n
    print(f"({p},{q}) power case, {len(base_symmetries(b,i,j))} symmetries,"
          f" {b**(2*i*j)} double strings")


def valuation(n, d):
    assert n > 0 and d >= 2
    i = 0
    while n % d == 0:
        i += 1
        n //= d
    return i


def primes(n):
    for i in range(2, n+1):
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
        if n == 1:
            break


def extreme(p, q):
    ratios = {l: Fraction(valuation(p, l), valuation(q, l)) for l in primes(q)}
    return prod(l**valuation(p, l) for l, x in ratios.items()
                if x == min(ratios.values()))


def crt(a, m, b, n):
    g = gcd(m, n)
    assert (b-a) % g == 0
    t = ((b-a)//g * pow(m//g, -1, n//g)) % (n//g)
    c = a + m*t
    assert c > 0 and (c-a) % m == (c-b) % n == 0
    return c


def common_residue(p, q, a, b):
    """Build a positive witness to the intersection of the two nonzero classes."""
    for k in range(500):
        x, y = p**k*a, p**k*b
        m, n = p**(valuation(x, p)+1), q**(valuation(y, q)+1)
        if (x-y) % gcd(m, n) == 0:
            z = crt(x, m, y, n)
            assert z % m == x % m != 0 and z % n == y % n != 0
            return k
    raise AssertionError("no witness within test bound")


def bridges(p, q):
    left, right = extreme(p, q), extreme(q, p)
    assert gcd(left, right) == 1
    worst = 0
    tests = list(range(1, 51)) + [p**5, q**4, p*q**2, q*p**2]
    for a, b in product(tests, repeat=2):
        c = crt(a, left**(valuation(a, p)+1), b, right**(valuation(b, q)+1))
        worst = max(worst, common_residue(p, q, a, c),
                    common_residue(q, p, b, c))
    print(f"({p},{q}) extreme factors {left},{right},"
          f" {len(tests)**2} bridges, max scaling exponent {worst}")


def lin(c, rule):
    out = defaultdict(int)
    for key, coeff in c.items():
        for k, v in rule(*key):
            out[k] += coeff*v
    return {key: x for key, x in out.items() if x}


def cover(b):
    """Track actual ordered affine group products in both chain complexes."""
    r = len(b)
    def size(S):
        return prod(b[i] for i in S)

    def step(z, h, a):
        return z + a*prod(b[i]**k for i, k in enumerate(h))

    def difference(z, h, S, n):
        yield (z, h, S, n), 1
        yield (step(z, h, 1), h, S, (n-1) % size(S)), -1

    def boundary(small):
        def terms(z, h, S, n):
            for j, i in enumerate(S):
                T = S[:j] + S[j+1:]
                h1 = h[:i] + (h[i]+1,) + h[i+1:]
                sign = (-1)**j
                x, a = divmod(n, b[i])
                if not (small and a):
                    yield (step(z, h, a), h1, T, x), sign
                yield (z, h, T, n % size(T)), -sign
        return terms

    C, D = boundary(False), boundary(True)
    total = 0
    for j in range(r+1):
        for S in combinations(range(r), j):
            for n in range(size(S)):
                e = {(0, (0,)*r, S, n): 1}
                assert not lin(lin(e, C), C)
                assert not lin(lin(e, D), D)
                assert lin(lin(e, difference), C) == lin(lin(e, D), difference)
                total += 1
    print(f"{b} both squared boundaries and the difference identity,"
          f" {total} cubes")


if __name__ == "__main__":
    for p, q in [(2, 3), (3, 4), (2, 6), (4, 6)]:
        pred = {(tuple(range(p))[::s], tuple(range(q))[::s]) for s in (1, -1)}
        assert set(symmetries(p, q)) == pred
        print(f"({p},{q}) only identity and simultaneous reversal")
    for b, i, j in [(3, 1, 1), (2, 1, 2), (2, 2, 3)]:
        block_checks(b, i, j)
    for p, q in [(12, 18), (6, 10), (12, 72), (36, 54), (24, 54), (144, 2160)]:
        bridges(p, q)
    for b in [(2, 3, 5, 7), (2, 3, 6), (4, 8, 3), (12, 18, 6)]:
        cover(b)
