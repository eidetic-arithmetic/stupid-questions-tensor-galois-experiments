"""Exact finite checks for Seven.tex, using only the Python standard library."""
from itertools import combinations, product
from math import prod


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def evaluate(terms, x, y, z):
    return sum(c * (x[i] * (y[j] * z[k] - y[k] * z[j])
                    + x[j] * (y[k] * z[i] - y[i] * z[k])
                    + x[k] * (y[i] * z[j] - y[j] * z[i]))
               for c, i, j, k in terms)


def three_form(q):
    # Coordinate pairs give the coefficients of 1,u in each of three rows.
    return [(1, 1, 2, 4), (1, 0, 3, 4), (1, 0, 2, 5), (q, 1, 3, 5)]


def check_minors(q):
    def multiply(x, y):
        a, b = x
        c, d = y
        return (a*c + q*b*d, a*d + b*c)

    tests = 0
    for x, y in product(basis(6), repeat=2):
        answer = []
        for i, j in ((2, 4), (4, 0), (0, 2)):
            a, b = multiply(x[i:i+2], y[j:j+2])
            c, d = multiply(x[j:j+2], y[i:i+2])
            answer += [b-d, a-c]
        values = [evaluate(three_form(q), x, y, z) for z in basis(6)]
        assert answer == values
        tests += len(values)
    print(f"u^2 = {q:2d}   determinant coordinates on basis triples = {tests}")


def check_pfaffians(p):
    quadruples = list(combinations(range(7), 4))
    tests = 0
    for kind, k in product(("0", "def", "dfg"), range(p)):
        terms = [(1, 0, 1, 3), (1, 0, 2, 4), (k, 0, 5, 6)]
        if kind != "0":
            terms.append((1, *(ord(ch) - ord('a') for ch in kind)))
        for x in product(range(p), repeat=7):
            matrix = [[0]*7 for _ in range(7)]
            for coeff, i, j, l in terms:
                matrix[i][j] += coeff*x[l]
                matrix[i][l] -= coeff*x[j]
                matrix[j][l] += coeff*x[i]
            low = all((matrix[i][j]*matrix[l][m] - matrix[i][l]*matrix[j][m]
                       + matrix[i][m]*matrix[j][l]) % p == 0
                      for i, j, l, m in quadruples)
            a, _, c, d, e, f, g = x
            if kind == "0":
                expected = a == 0
            elif kind == "def":
                expected = a == d == e == 0 and k*f % p == 0
            else:
                expected = a == d == 0 and (c == e == 0 or f == g == 0)
            assert low == expected, (kind, p, k, x)
            tests += 1
    print(f"p = {p}       contractions classified by Pfaffians = {tests}")


def local_pair(modulus):
    two_part = modulus & -modulus
    odd_part = modulus // two_part
    # Lift through powers of 2, retaining every root of the quadratic.
    roots = [0]
    digit = 1
    while digit < two_part:
        roots = [v for t in roots for v in (t, t+digit)
                 if (3*v*v + 13) % (2*digit) == 0]
        digit *= 2
    a = [1, 0, 2, roots[0], 0, 0, 0]
    half = pow(2, -1, odd_part)
    b = [half, half, 0, 0, 0, 0, 0]
    x = [u + two_part * (((v-u)*pow(two_part, -1, odd_part)) % odd_part)
         for u, v in zip(a, b)]
    y = [-x[1], x[0], -x[3], x[2], -x[5], x[4], 0]
    return x, y


def check_example():
    terms = three_form(-1) + [(2, 0, 1, 6), (3, 2, 3, 6)]
    moduli = sorted(set([2**j for j in range(1, 33)]
                        + [p**j for p in (3, 5, 7) for j in range(1, 7)]
                        + [2**j * prod((3, 5, 7)) for j in range(1, 17)]))
    for m in moduli:
        x, y = local_pair(m)
        result = [evaluate(terms, x, y, z) % m for z in basis(7)]
        assert result == [0, 0, 0, 0, 0, 0, 1]
    print(f"Gaussian example   moduli = {len(moduli)}   coordinates = {7*len(moduli)}")


if __name__ == "__main__":
    for q in (-1, 0, 1):
        check_minors(q)
    for p in (2, 3):
        check_pfaffians(p)
    check_example()
