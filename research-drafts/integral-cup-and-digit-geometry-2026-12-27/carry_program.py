"""Compile a polynomial over nonnegative integers to a primitive cup target.

The JSON input is a list of monomials [coefficient, power_of_t, power_of_y1, ...].
Include one exponent per variable and use the same length throughout. The
empty list represents zero. For example [[1,1,0],[-1,0,2]] tests squares.

  python3 -B carry_program.py poly.json 49 > target.json
  leancap-run python3 -B carry_program.py --test

The output gives every nonzero coordinate in signed hexadecimal (zero-based
indices) for the fixed three-form in carry.json. Use int(value, 16) to read
an entry. The numbers can be large even for small programs. The compiler
does not search for solutions. See Carry.tex, Sections 3-7.
"""

import json
import sys
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, isqrt
from pathlib import Path

T, ONE, RADIX = -2, -1, 4096


def weights(n):
    """Two special weights 0,1 followed by an increasing list with distinct triple sums."""
    prime = max(4, n + 2)
    while any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        prime += 1
    base = 3 * prime - 2
    return sorted(
        i + base * (comb(i, 2) % prime) + base**2 * (comb(i, 3) % prime)
        for i in range(n + 2)
    )


class Circuit:
    def __init__(self, poly):
        if not isinstance(poly, list) or any(
            not isinstance(row, list)
            or len(row) < 2
            or len(row) != len(poly[0])
            or any(type(x) is not int for x in row)
            or any(x < 0 for x in row[1:])
            for row in poly
        ):
            raise ValueError("Expected integer coefficient and nonnegative exponents.")
        self.gates = []
        self.zero_id = None
        self.one = self.gate("constant", 1)
        t = self.gate("input", 0)
        self.equations = [
            [(1, self.one, ONE), (-1, ONE, ONE)],
            [(1, T, self.one), (-2, t, ONE)],
        ]
        self.arity = len(poly[0]) - 1 if poly else 1
        variables = [t] + [self.gate("input", j) for j in range(1, self.arity)]
        sides = [None, None]
        for coeff, *exponents in poly:
            if not coeff:
                continue
            value = self.one
            for bit in bin(abs(coeff))[3:]:
                value = self.double(value)
                if bit == "1":
                    value = self.add(value, self.one)
            for variable, exponent in zip(variables, exponents):
                while exponent:
                    if exponent & 1:
                        value = self.multiply(value, variable)
                    exponent >>= 1
                    if exponent:
                        variable = self.multiply(variable, variable)
            side = int(coeff < 0)
            prev = sides[side]
            sides[side] = value if prev is None else self.add(prev, value)
        left, right = [self.zero() if w is None else w for w in sides]
        self.equations.append([(1, self.double(left), ONE), (-2, right, ONE)])

    def gate(self, op, *inputs):
        self.gates.append((op, inputs))
        return len(self.gates) - 1

    def zero(self):
        if self.zero_id is None:
            x = self.zero_id = self.gate("constant", 0)
            y = self.gate("constant", 0)
            self.equations.extend(
                [
                    [(1, x, ONE), (-2, y, ONE)],
                    [(1, y, ONE), (-2, x, ONE)],
                ]
            )
        return self.zero_id

    def double(self, x):
        z = self.gate("double", x)
        self.equations.append([(1, z, ONE), (-2, x, ONE)])
        return z

    def add(self, x, y):
        u, v = self.double(x), self.double(y)
        z = self.gate("add", x, y)
        self.equations.append([(1, u, ONE), (1, v, ONE), (-2, z, ONE)])
        return z

    def multiply(self, x, y):
        if x == self.one:
            return y
        if y == self.one:
            return x
        u = self.double(x)
        z = self.gate("multiply", x, y)
        self.equations.append([(1, u, y), (-2, z, ONE)])
        return z

    def coefficients(self):
        """Return weights, labels and the nonconstant part C+D of the code."""
        dummy = len(self.equations) - 1
        numbers = weights(dummy + len(self.gates))
        assert numbers[:2] == [0, 1]
        places = {T: 0, ONE: 1, **dict(enumerate(numbers[dummy + 2 :]))}
        labels = [0, *numbers[2 : 2 + dummy]]
        length = 4 * numbers[-1] + 3
        code = {j: 1 for j in [0, *numbers[2:]]}
        for label, terms in zip(labels, self.equations):
            for coeff, first, second in terms:
                u, v = places[first], places[second]
                e = length + label - u - v
                assert label not in (u, v) and length // 2 < e <= length - 2
                assert e not in code
                code[e] = coeff * (1 + (u == v))
        assert code[length - 2] == -2 and set(code.values()) <= {-2, 1}
        return length, places, labels, code

    def parameters(self):
        length, _, _, code = self.coefficients()
        beta = 1 << (12 * length)
        e0 = RADIX // 2 * ((beta - 1) // (RADIX - 1))
        e0 += sum(v << (12 * j) for j, v in code.items())
        assert beta // 4 <= e0 < beta
        return beta, e0


def target(poly, t):
    if type(t) is not int or t < 0:
        raise ValueError("The input t must be a nonnegative integer.")
    beta, e0 = Circuit(poly).parameters()
    form = json.loads(Path(__file__).with_name("carry.json").read_text())
    params = {"1": 1, "t": t, "beta": beta, "e0": e0}
    return {
        "rank": form["rank"],
        "coordinates": {
            str(i): hex(params[key] * factor)
            for key, (i, factor) in form["slots"].items()
            if params[key]
        },
    }


def check():
    for n in range(2, 49):
        w = weights(n)
        sums = {sum(t) for t in combinations_with_replacement(w, 3)}
        assert len(sums) == comb(n + 4, 3)
    print("Distinct unordered triple sums checked for 2 through 48 witness positions.")
    trials = 0
    squares = [[1, 1, 0], [-1, 0, 2]]
    for poly in [
        [],
        [[0, 0]],
        [[1, 0]],
        [[-2, 0]],
        [[1, 1]],
        squares,
        [[3, 3, 2, 1], [-10, 1, 1, 0], [5, 0, 0, 0], [-1, 0, 0, 1]],
    ]:
        c = Circuit(poly)
        length, places, labels, code = c.coefficients()
        for seed in range(12):
            inputs = [(j * 7 + seed) % 11 for j in range(c.arity)]
            if poly == squares and seed % 2:
                inputs[0] = inputs[1] ** 2
            values = {T: 2 * inputs[0], ONE: 1}
            for i, (op, args) in enumerate(c.gates):
                if op == "input":
                    value = inputs[args[0]]
                elif op == "constant":
                    value = args[0]
                elif op == "double":
                    value = 2 * values[args[0]]
                elif op == "add":
                    value = values[args[0]] + values[args[1]]
                else:
                    assert op == "multiply"
                    value = values[args[0]] * values[args[1]]
                values[i] = value
            residuals = [
                sum(s * values[j] * values[k] for s, j, k in row) for row in c.equations
            ]
            assert not any(residuals[:-1])
            expected = 0
            for coeff, *exps in poly:
                for x, exponent in zip(inputs, exps):
                    coeff *= x**exponent
                expected += coeff
            assert residuals[-1] == 2 * expected
            digits = {places[j]: value for j, value in values.items()}
            digits.update({j: seed + k for k, j in enumerate(labels) if j})
            readings = Counter()
            for i, u in digits.items():
                for j, v in digits.items():
                    for k, w in code.items():
                        readings[i + j + k - length] += u * v * w
            wanted = dict(zip(labels, residuals))
            for pos in digits.keys() - {1}:
                assert readings[pos] == 2 * wanted.get(pos, 0)
            trials += 1
    print(
        trials,
        "circuit evaluations compared with direct monomials and all marked digits.",
    )
    beta, e0 = Circuit(squares).parameters()
    for t in (0, 49, 50):
        output = target(squares, t)
        data = {int(i): int(value, 16) for i, value in output["coordinates"].items()}
        assert output["rank"] == 114
        assert data.pop(79, 0) == 17280 * t
        assert data == {43: 1, 78: 3628800 * beta, 85: 471844800 * e0}
    print(
        "Square program verified at 0, 49 and 50. Code bit lengths",
        beta.bit_length(),
        e0.bit_length(),
    )
    for bad in (None, [[1]], [[1, -1]], [[True, 0]], [[1, 0], [1, 0, 1]]):
        try:
            Circuit(bad)
        except ValueError:
            continue
        raise AssertionError("invalid polynomial accepted")
    print("All malformed test cases rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    if sys.argv[1:] == ["--test"]:
        check()
    elif len(sys.argv) == 3:
        print(
            json.dumps(
                target(json.loads(Path(sys.argv[1]).read_text()), int(sys.argv[2], 0))
            )
        )
    else:
        raise SystemExit(
            "Usage: carry_program.py PROGRAM.json T or carry_program.py --test"
        )
