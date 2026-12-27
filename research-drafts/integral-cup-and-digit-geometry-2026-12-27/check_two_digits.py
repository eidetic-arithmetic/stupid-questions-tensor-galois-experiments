"""Checks for Two-Digits.tex. Run with leancap-run python3 -B check_two_digits.py.

--emit returns the 108-coordinate sample testing w=1 and 2tw=2w.
No statement about undecidability of the sample is intended.
"""

from collections import Counter
from itertools import product
from random import Random
import json
import sys

from sympy import Poly, symbols

from check_carry import construct, system

A, C, KAPPA, B = 4096, 32768, 262144, 32769
# The short sample uses distinct triple sums of 0, 1 and 4 for the
# witness part, then scales the two positive weights by 16.
M, LABEL, ACTIVE = 269, 16, 64
BETA = A**M


def ec(v):
    return (
        1 + v**LABEL + v**(LABEL + 1) + v**ACTIVE
        - 2 * v**(M - 4) + v**(M - 2 - ACTIVE)
        + v**(M + LABEL - ACTIVE) - 2 * v**(M + LABEL - ACTIVE - 2)
    )


def code(v):
    return ec(v) + A // 2 * ((v**M - 1) // (v - 1))


def equations():
    # Write the new front end and reuse the unchanged signed Lucas test.
    letters, old = system(False)
    front = "t u p r q L ec ee i j k x z K O R sig N Z Y".split()
    names = front + letters[21:]
    assert len(names) == 47 and names == [v for v in letters if v != "d"]
    t, u, p, r, q, L, ec0, ee, i, j, k, x, z, K, O, R, sig, N, Z, Y = symbols(front)
    lam = 14 * r + 3
    e = ec0 + A // 2 * lam
    d = p / BETA**2
    W = (A - 1) * lam
    S = q / 4 + x - 2 * t - p**2 + q * W + L * e + O * K
    T = (
        O * L + q / 2 - 1 - (d - 1) * (ec0 - 1)
        + q * W + O - L * (1 + W) + R * ec0
        + A * (O * (L - q) - R * lam) / (C - 1)
    )
    terms = [
        (t, "t"),
        (p - BETA**2 * (1 + 1155 * (4 * t + 1) * (2 * u + 1)), None),
        (q - 1 - (p - 1) * lam, None),
        (L - q**2, None),
        (e - (p - A) * ee, "e0"),
        (z - x**2, None),
        (4 * (e**2 + z**2) + i**2 + j**2 + k * (k + 1) - 16 * A**2 * lam**2, None),
        (C * K - C * B * z * ec0 - (4 * A + 1) * (q + 1) * (q - 1 + lam), None),
        (p * O - KAPPA * q * L, None),
        (R - KAPPA // C * L**2 + q * O, None),
        (N - 64 * O * L, None),
        (4 * BETA**2 * (C - 1) * (sig - S - T), None),
        (4 * (Z - (sig + 1) * N - (sig - S) - 1), None),
        (BETA * Y - N**2, None),
    ]
    rows = []
    for equation, rhs in terms:
        expanded = {}
        for exps, val in Poly(equation, *symbols(front)).terms():
            assert sum(exps) <= 2 and int(val) == val
            mon = tuple(sorted(v for v, e in zip(front, exps) for _ in range(e)))
            expanded[mon] = int(val)
        rows.append((expanded, rhs))
    rows.extend(old[15:])
    assert len(rows) == 33
    return names, rows


def check_spacing():
    rng = Random(97)
    places = [16 * 5**i for i in range(1, 9)]
    w, v, h = places[3:6]
    rules = {
        0: [(1, w, 2), (-1, 2, 2)],
        places[0]: [(1, 0, w), (-2, v, 2)],
        places[1]: [(1, w, 2), (1, v, 2), (-2, h, 2)],
        places[2]: [(1, w, v), (-2, h, 2)],
    }
    m = 4 * max(places) + 32
    shifts = [j + 1 for j in rules if j]
    coeff = {j: 1 for j in [0, *places, *shifts]}
    for j, row in rules.items():
        for sign, x, y in row:
            idx = m + j - x - y
            assert idx not in coeff
            coeff[idx] = sign * (1 + (x == y))
    out = Counter()
    for _ in range(100):
        letters = {x: rng.randrange(10**8) for x in [0, *places, *shifts]}
        letters[2] = 1
        out.clear()
        for i, j, k in product(letters, letters, coeff):
            out[i + j + k] += letters[i] * letters[j] * coeff[k]
        for l in [0, *places]:
            assert out[m + l] == 2 * sum(
                s * letters[x] * letters[y] for s, x, y in rules.get(l, [])
            )
            assert out[m + l + 1] == 0
            assert out[m + l - 1] == (
                2 * letters[l + 1] * (letters[w] - 2) if l + 1 in shifts else 0
            )
    print("2700 coefficients at and beside the labels, including nonzero shifted dummies")


def check_masks():
    rng = Random(20261227)
    delta = 2**16
    p, mask, base = C * delta, (A + 1) * delta - 1, (4 * A + 1) * delta
    lim = (p * delta - 1) // (8 * B)
    ns = list(range(-(lim // delta) * delta, lim + 1, delta))
    ns += [rng.randint(-lim, lim) for _ in range(30000)]
    false_low = 0
    for n in ns:
        carry, low = divmod(base + B * n, p)
        high = base + carry
        assert 0 <= high < p
        if n and not low & mask:
            false_low += 1
        assert (not (low | high) & mask) == (n == 0)
    assert false_low
    print(len(ns), "signed two-digit tests,", false_low, "nonzero values passing only the low test")


def check_blocks():
    d = 2**60
    assert M % 14 == 3 and M > 4 * ACTIVE + 10
    p = BETA**2 * d
    q = p**M
    lam = (q - 1) // (p - 1)
    assert lam % 14 == 3
    e, raw = code(p), ec(p)
    assert (e - code(A)) % (p - A) == 0 and BETA // 4 <= code(A) < BETA
    W, L = (A - 1) * lam, q**2
    O = KAPPA * q**3 // p
    N = 64 * O * L
    Y = N**2 // BETA
    R = (KAPPA // C) * L**2 - q * O
    high = q * ((p // C - 1) * raw + A * (p // C) * lam)
    assert O * high == R * raw + A * (O * (L - q) - R * lam) // (C - 1)
    T = O * L + q // 2 - 1 - (d - 1) * (raw - 1) + q * W + O - L * (1 + W) + O * high
    assert 0 < T < N
    for t, w, shift in product([0, 1], [0, 1, d - 1], [0, d - 1]):
        assert (d - 1) % (1155 * (4 * t + 1)) == 0
        g = 17 * p**LABEL + shift * p**(LABEL + 1) + w * p**ACTIVE
        x = 2 * t + p**2 + g
        assert 4 * (e**2 + x**4) < 16 * A**2 * lam**2
        K = B * x**2 * raw + (4 * A + 1) * (q + 1) * (q - 1 + lam) // C
        S = q // 4 + g + q * W + L * e + O * K
        assert 0 < S < N
        tau = S.bit_count() + T.bit_count() - (S + T).bit_count()
        assert (tau == 12 * M) == (w == t == 1)
        if w == t == 1 and shift:
            Z = (S + T + 1) * N + T + 1
            X = (N - 1) * Z
            assert 3 * Y <= X <= Y**2 and Y.bit_count() == 1
            assert X % 3 == 0 and X.bit_count() == Y.bit_length() - 1
            assert X.bit_count() % 3 == 0
            bits = X.bit_length()
    print("12 complete block tests, including an accepted X of", bits, "bits")


if __name__ == "__main__":
    data = construct(False, two_digits=equations())
    assert (data["rows"], data["rank"]) == (41, 108)
    if sys.argv[1:] == ["--emit"]:
        sys.set_int_max_str_digits(0)
        print(json.dumps(data, separators=(",", ":")))
    else:
        assert not sys.argv[1:]
        print("47 arithmetic variables, 33 equations, 41 rows, 67 equation coordinates, rank 108")
        print(len(data["triples"]), "nonzero triples on the sample, all equation and lift identities checked")
        print("Sample slots", data["slots"])
        check_spacing()
        check_masks()
        check_blocks()
