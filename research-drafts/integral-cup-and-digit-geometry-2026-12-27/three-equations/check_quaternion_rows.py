"""Four Rows for a Sign. Run with leancap-run python3 -B check_quaternion_rows.py."""

import json
import sys
from itertools import combinations, product

from sympy import Matrix, eye, symbols
from check_three_digits import tensor, lift

I = Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
J = Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]])
K = I * J


def verify():
    for U in [I, J, K]:
        assert U.T == -U and U * U == -eye(4)
    assert J * K == I and K * I == J
    p, q = symbols("p q")
    a = Matrix(symbols("a:4"))
    B = (-K + q * J + p * I + p * q * eye(4)) * a
    assert ((I + p * K) * B - (1 + p**2) * (J + q * K) * a).expand().is_zero_matrix
    assert ((K * a).dot(B) + a.dot(a)).expand() == 0
    print("unrestricted sign identity over Z[p,q,a0,a1,a2,a3] after clearing 1+p^2")
    for xx in product(range(-3, 4), repeat=4):
        y = -K * Matrix(xx)
        assert (I * Matrix(xx)).dot(y) == (J * Matrix(xx)).dot(y) == 0
        assert -(K * Matrix(xx)).dot(y) == sum(z * z for z in xx)
    print("2401 four-square fillings with zero anchor errors")


def build():
    data, pivots, shared = tensor(signs=True)
    start = data["rank"]
    assert (start, data["rows"]) == (92, 33)
    for j, (s, scale) in enumerate(data["signs"]):
        assert scale > 0 and s not in shared and all(s != k for _, k in pivots)
        at = start + 4 * j
        for row, U in [(0, I), (1, J), (s, K)]:
            for a, b in combinations(range(4), 2):
                if U[b, a]:
                    data["triples"].append([scale * int(U[b, a]), row, at + a, at + b])
    data["rank"] += 8
    indices = {(i, j, k) for _, i, j, k in data["triples"]}
    assert len(indices) == len(data["triples"]) and all(0 <= i < j < k < 100 for i, j, k in indices)
    return data, pivots, shared


if __name__ == "__main__":
    data, pivots, shared = build()
    if "--emit" in sys.argv:
        print(json.dumps(data, separators=(",", ":")))
    else:
        verify()
        print("40 signed letters, 30 equations and two inequalities, exact polynomial comparison")
        print("100 generators, 33 + 59 + 8,", len(data["triples"]), "alternating terms")
        lift(data, pivots, shared, lambda x: list(zip(x, map(int, -K * Matrix(x)))))

