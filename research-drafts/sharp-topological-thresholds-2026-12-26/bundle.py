"""Integer specification of a single surface bundle. Python 3.10+.

Run with --emit to write the expanded braid data to stdout. Otherwise run
the verification. Requires the adjacent check_circle.py and its imports.
All indices in the braid data are zero-based. See Blocks.tex.
"""
import json
import sys
from collections import Counter
from math import prod
from random import Random

from check_circle import minor_row, setup


def jones(x, n, a, b, c, large):
    """Residuals in the order of Hanson, Fig. 6, positive arguments.

    n, a, b, c stand for n, m1, m2, m3. large(u) denotes u^(5^60).
    """
    p = x[5]**5
    q = x[6]
    A = (x[3]+x[1]*q**3+x[2]*q**5
         +(2*(x[1]-a*x[7])*(1+n*p+x[3])**4 + x[7]*p + x[7]*p*q**4)*q**4)
    B = q**3-x[5]*x[2]+x[2]+x[8]*x[7]*q**3+(p-2)*q**5
    return [
        x[1]*x[2]*x[3]**2+x[4]-(x[5]-n*c)*q**2,
        q-large(x[5]),
        x[7]+q**4-1-x[7]*p,
        x[8]+2*a-p,
        x[2]-b-x[9]*x[8],
        x[1]-c-x[10]*x[8],
        x[11]-q**16,
        A*(x[11]**2-x[11])+B*(x[11]**2-1)-x[12],
        x[13]-2*x[14]*x[15]**2*x[12]**2*x[11]**2,
        x[13]**2*x[16]**2-x[16]**2+1-x[17]**2,
        4*(x[18]-x[16]*x[15]*x[11]**2)**2+x[19]-x[16]**2,
        x[16]-x[12]-1-x[20]*x[13]+x[20],
        x[21]-(x[14]*x[11]**2+1)*x[12]*x[15]*x[11]**2,
        x[18]-2*x[12]-1-x[22],
        x[23]-x[5]*x[14]-x[18]*x[21]+2*x[18]-4*x[21]*x[24]+5*x[24],
        x[23]**2-(x[21]**2-1)*x[18]**2-1,
        x[25]**2-(x[21]**2-1)*x[26]**2*x[18]**4-1,
        (x[23]+x[27]*x[25])**2
        - ((x[21]+x[25]**2*(x[23]**2-x[21]))**2-1)*(2*x[12]+1+x[28]*x[18])**2-1,
    ]


class Poly:
    """Quadratic expression with an explicit circuit for intermediate values."""
    def __init__(self, context, terms):
        self.ctx = context
        self.t = {k: c for k, c in terms.items() if c}
        self.degree = max(map(len, self.t), default=0)
        assert self.degree <= 2

    def __add__(self, y):
        out = Counter(self.t)
        out.update(y.t if isinstance(y, Poly) else {(): y})
        return Poly(self.ctx, out)

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return -self+y

    def __mul__(self, y):
        if not isinstance(y, Poly):
            return Poly(self.ctx, {k: y*c for k, c in self.t.items()})
        x = self
        if x.degree+y.degree > 2:
            x, y = self.ctx.wire(x), self.ctx.wire(y)
        out = Counter()
        for k, c in x.t.items():
            for l, d in y.t.items():
                out[tuple(sorted(k+l))] += c*d
        return Poly(self.ctx, out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 1:
            return self
        a = self**(n//2)
        return a*a if n % 2 == 0 else a*a*self

    def at(self, values):
        return sum(c*prod(values[i] for i in k) for k, c in self.t.items())


def power(x):
    """Sliding window of width four, rechecked by the exponent alone."""
    table = {1: x}
    square = x*x
    for i in range(3, 16, 2):
        table[i] = table[i-2]*square
    b = bin(5**60)[2:]
    val = None
    while b:
        if b[0] == '0':
            val = val*val
            b = b[1:]
            continue
        chunk = b[:4].rstrip('0')
        if val is not None:
            for _ in chunk:
                val = val*val
        u = table[int(chunk, 2)]
        val = u if val is None else val*u
        b = b[len(chunk):]
    return val


class System:
    def __init__(self):
        self.names = [None]
        self.defs = {}
        self.cache = {}
        self.equations = []
        self.parameters = ["1", "e", "t", "m1", "m2", "m3"]
        e, t, a, b, c = [self.var(name) for name in self.parameters[1:]]
        for i in range(1, 6):
            self.equations.append((self.unit(i), i))
        code = self.var("n")
        self.eq(2*(code-1)-(e+t)*(e+t+1)-2*t)
        delta = self.var("delta")
        X = [None]
        for i in range(1, 29):
            A, B, C = [self.var(l+str(i)) for l in "ABC"]
            X.append(self.define(A*A+B*B+C*C+C+delta, "x"+str(i)))
        l = self.var("l")
        guard = self.wire(6*l*l-5*l+1)
        self.residuals = jones(X, code, a, b, c, power)
        self.eq(guard*(delta-1))
        zero = jones([0]*29, code, a, b, c, lambda _: 0)
        for residual, base in zip(self.residuals, zero, strict=True):
            assert isinstance(base, int) or base.degree <= 1
            self.eq(residual+(delta-1)*base)
        self.n = len(self.names)-1

    def unit(self, i):
        return Poly(self, {(i,): 1})

    def var(self, name=None):
        i = len(self.names)
        self.names.append(name or "T"+str(i))
        return self.unit(i)

    def eq(self, expr):
        self.equations.append((expr, None))

    def define(self, expr, name=None):
        value = self.var(name)
        self.defs[len(self.names)-1] = expr
        self.eq(value-expr)
        return value

    def wire(self, expr):
        if expr.degree < 2:
            return expr
        key = tuple(sorted(expr.t.items()))
        if key not in self.cache:
            self.cache[key] = self.define(expr)
        return self.cache[key]

    def build(self):
        n = self.n
        rows = [[sorted(row, key=lambda t: t[1:]), 0 if i == 0 else None]
                for i, row in enumerate(setup(n))]
        for expr, param in self.equations:
            row = minor_row(n, [(c, *k) for k, c in expr.t.items()])
            rows.append([row, param])
        return {"input": self.parameters, "rows": n+3, "tracks": rows}

    def test(self):
        # Independent evaluation of the residuals with modular exponentiation.
        rng = Random(6613)
        for mod in [2, 3, 4, 6, 25, 97, 1009, 10403]:
            for _ in range(10):
                values = [0]+[rng.randrange(mod) for _ in range(self.n)]
                e, t, a, b, c = values[1:6]
                values[6] = ((e+t)*(e+t+1)//2+t+1) % mod
                for i, expr in self.defs.items():
                    assert all(j < i for k in expr.t for j in k)
                    values[i] = expr.at(values) % mod
                X = [None]+[values[self.names.index('x'+str(i))] for i in range(1, 29)]
                expected = jones(X, values[6], a, b, c, lambda u: pow(u, 5**60, mod))
                assert all((expr.at(values)-r) % mod == 0
                           for expr, r in zip(self.residuals, expected, strict=True))
                for f, j in self.equations:
                    if j is not None:
                        assert f.at(values) == values[j]
                for l in range(mod):
                    if (6*l*l-5*l+1) % mod == 0:
                        break
                assert (6*l*l-5*l+1) % mod == 0
                values[self.names.index("l")] = l
                for i, name in enumerate(self.names[1:], 1):
                    if name == "delta" or name[0] in "ABC":
                        values[i] = 0
                for i, expr in self.defs.items():
                    values[i] = expr.at(values) % mod
                assert all((expr.at(values)-(values[p] if p else 0)) % mod == 0
                           for expr, p in self.equations)

    def verify_rows(self, data):
        # Substitute the normalized two columns formally. Check every coefficient.
        n = self.n
        rows = data["tracks"]
        assert len(rows) == n+3+len(self.equations)
        for idx, (blocks, parameter) in enumerate(rows):
            got = Counter()
            for k, i, j in blocks:
                assert 0 <= i < j < n+3
                if i == 0 and j == 1:
                    got[()] += k
                elif i == 0:
                    if j-1 <= n:
                        got[j-1,] += k
                elif i == 1:
                    if j-2:
                        got[j-2,] -= k
                else:
                    for h, a, b in [(k, i-2, j-1), (-k, i-1, j-2)]:
                        if 1 <= a <= n and 1 <= b <= n:
                            got[tuple(sorted((a, b)))] += h
            if idx < n+3:
                want = {(): 1} if idx == 0 else {}
                assert parameter == (0 if idx == 0 else None)
            else:
                expr, expected = self.equations[idx-n-3]
                want = expr.t
                assert parameter == expected
            assert {m: c for m, c in got.items() if c} == want


class Exponent:
    def __init__(self, n):
        self.n = n

    def __mul__(self, other):
        return Exponent(self.n+other.n)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert power(Exponent(1)).n == 5**60
    system = System()
    data = system.build()
    system.verify_rows(data)
    system.test()
    if sys.argv[1:] == ["--emit"]:
        print('{"input":'+json.dumps(data["input"])+',"rows":'+str(data["rows"])+',"tracks":[')
        print(',\n'.join(json.dumps(block, separators=(',', ':')) for block in data["tracks"]))
        print(']}')
        return
    assert len(sys.argv) == 1
    R = data["tracks"]
    g = data["rows"]+len(R)+len(data["input"])+4
    print("integer variables", system.n, "equations", len(system.equations))
    print("rows", data["rows"], "tracks", len(R), "first input slots", len(data["input"]))
    print("two-letter blocks", sum(len(x) for x, p in R),
          "four-letter blocks", sum(p is not None for x, p in R))
    print("genus", g, "first Betti number", g+1)
    print("all minor coefficients checked and 80 modular evaluations passed")


if __name__ == "__main__":
    main()
