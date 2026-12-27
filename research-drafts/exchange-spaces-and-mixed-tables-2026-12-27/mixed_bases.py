"""Construct the two integral bases of Two-Bases.tex and query their tables.

No dependencies. All indexing starts at zero. A built example is sparse even
when its full cyclotomic rank is large. Call table.product(i, j) for one row.
Example of z[0] * z[1] == z[2] with endpoints (0,0,0) and (1,1,1):

    problem = Equations(3)
    problem.require({(0,1): 1, (2,): -1})
    model = problem.build()
    A, B = model.parents()
    C = model.table([2, 3, 6])
    i, j, k = model.readouts[2]
    assert C.product(i, j)[k] == 6
"""
from collections import defaultdict
from dataclasses import dataclass
from math import isqrt, prod


@dataclass(frozen=True)
class Free:
    """One independent position. The index selects its value on solutions."""
    index: int


class Equations:
    """Pointed equations in n variables vanishing at both 0 and 1."""

    def __init__(self, n):
        if n <= 0:
            raise ValueError("At least one separating coordinate is needed")
        self.n = n
        self.gates = [None]*n
        self.terms = []  # rows of (left index, optional right index, sign)

    def _gate(self, i, j):
        result = len(self.gates)
        self.gates.append((i, j))
        self.terms.append([(i, j, 1), (result, None, -1)])
        return result

    def _copy(self, i):
        result = len(self.gates)
        self.gates.append((i,))
        self.terms.append([(i, None, 1), (result, None, -1)])
        return result

    def require(self, polynomial):
        """Input {(i,j,k,...): integer coefficient}, using original indices."""
        if polynomial.get((), 0) or sum(polynomial.values()):
            raise ValueError("Both endpoints must satisfy the equation")
        linear, used = [], set()
        for indices, coeff in polynomial.items():
            if not coeff:
                continue
            if not all(0 <= i < self.n for i in indices):
                raise IndexError(indices)
            k = indices[0]
            for j in indices[1:]:
                k = self._gate(k, j)
            for _ in range(abs(coeff)):
                t = self._copy(k) if k in used else k
                used.add(t)
                linear.append((t, None, 1 if coeff > 0 else -1))
        if linear:
            self.terms.append(linear)

    def build(self):
        """Return the sparse model. The input system can subsequently grow."""
        rows = len(self.terms)
        variables = len(self.gates)
        block = rows+variables
        positions = []
        P = [{rows+i: 1} for i in range(variables)]
        Q = [{rows+i: -1} for i in range(variables)]
        for ell, equation in enumerate(self.terms):
            for i, j, sign in equation:
                left, right = {ell: Free(i)}, {rows+i: 1}
                P[i][ell] = -1
                if j is None:
                    right[ell] = sign
                else:
                    left[rows+j] = 1
                    right[ell] = Free(j)
                    Q[j][ell] = -1
                    positions.append(({rows+j: -1}, {rows+i: 1}))
                positions.append((left, right))
        for i in range(variables):
            positions.append((P[i], {rows+i: Free(i)}))
            positions.append(({rows+i: Free(i)}, Q[i]))
        T = {}
        offset = block+len(positions)
        for s, (left, right) in enumerate(positions, block):
            for i, entry in left.items():
                T[i, s] = entry
            for j, entry in right.items():
                T[s, offset+j] = entry
        return Model(self.n, tuple(self.gates), block, len(positions), T)


def exponents(m):
    """Return a Sidon list with no consecutive positions and no wrapped sums."""
    p = max(m+1, 3)
    while any(p % d == 0 for d in range(2, isqrt(p)+1)):
        p += 1
    c = [2*p*i+i*i % p for i in range(1, m+1)]
    return tuple(4*c[-1]+x for x in c), 1 << (10*c[-1]+2).bit_length()


def square(T):
    by_row = defaultdict(list)
    for (i, j), x in T.items():
        by_row[i].append((j, x))
    out = defaultdict(int)
    for (i, j), x in T.items():
        for k, y in by_row[j]:
            out[i, k] += x*y
    return {key: v for key, v in out.items() if v != 0}


class Model:
    def __init__(self, n, gates, rows, slots, template):
        self.n, self.gates = n, gates
        self.block, self.slots, self.template = rows, slots, template
        self.m = 2*rows+slots
        self.D, self.N = exponents(self.m)
        self.readouts = [None]*n
        for (i, j), a in template.items():
            if isinstance(a, Free) and a.index < n:
                self.readouts[a.index] = (self.D[j], 1, self.D[i]+1)

    def values(self, coordinates):
        if len(coordinates) != self.n:
            raise ValueError("Wrong number of initial coordinates")
        values = list(coordinates)
        for inputs in self.gates[self.n:]:
            values.append(prod(values[k] for k in inputs))
        return values

    def evaluate(self, coordinates):
        values = self.values(coordinates)
        return {key: values[a.index] if isinstance(a, Free) else a
                for key, a in self.template.items()}

    def table(self, coordinates):
        return Table(self.N, self.D, self.evaluate(coordinates))

    def parents(self):
        return self.table([0]*self.n), self.table([1]*self.n)


class Table:
    """Basis and multiplication queries for a solution T of T^2=0."""

    def __init__(self, N, D, T):
        if square(T):
            raise ValueError("T squared is nonzero. The coordinates fail the equations.")
        self.N, self.D = N, D
        self.columns = defaultdict(dict)
        for (i, j), value in T.items():
            if value != 0:
                self.columns[D[j]][D[i]] = value

    def basis(self, j, inverse=False):
        """Basis vector in powers, or the inverse change of coordinates."""
        if not 0 <= j < self.N:
            raise IndexError(j)
        v = {j: 1}
        for i, a in self.columns.get(j, {}).items():
            v[i] = -a if inverse else a
        return v

    def product(self, i, j):
        """Whole product in table coordinates, omitting all zero entries."""
        out = defaultdict(int)
        for a, x in self.basis(i).items():
            for b, y in self.basis(j).items():
                wrap, k = divmod(a+b, self.N)
                for t, w in self.basis(k, inverse=True).items():
                    out[t] += (-1)**wrap*x*y*w
        return {t: v for t, v in out.items() if v != 0}

class Polyhedron:
    """Box of a complex with vertices 0,...,size-1 and nonedge (0,1).

    Supply all minimal nonfaces. Parents correspond to 0 and 1. Given
    barycentric coordinates x, use self.table(x) to query its multiplication.
    """

    def __init__(self, size, nonfaces, d=2):
        nf = {tuple(sorted(set(face))) for face in nonfaces}
        if size < 2 or d < 2 or (0, 1) not in nf:
            raise ValueError("Need a nonedge (0,1) and d >= 2")
        if any(len(face) < 2 or min(face) < 0 or max(face) >= size for face in nf):
            raise ValueError("Invalid nonface")
        if any(set(f) < set(g) for f in nf for g in nf):
            raise ValueError("Nonfaces should be minimal")
        self.size = size
        # Coordinates v,h,z_i,k_i,w_J, in that order.
        initial = 2*size-2
        self.ws = {}
        for f in sorted(nf):
            tail = tuple(i for i in f if i >= 2)
            for m in range(2, len(tail)+1):
                self.ws.setdefault(tail[:m], initial+len(self.ws))
        system = Equations(initial+len(self.ws))

        def impose(*terms):
            coeff = defaultdict(int)
            for signed in terms:
                coeff[tuple(sorted(signed[1:]))] += signed[0]
            system.require(coeff)

        # v + sum(z_i-v) - h = 0 and k_i - h + z_i - v = 0.
        impose((3-size, 0), (-1, 1), *((1, i) for i in range(2, size)))
        for i in range(2, size):
            impose((1, size+i-2), (-1, 1), (1, i), (-1, 0))

        def w(J):
            return J[0] if len(J) == 1 else self.ws[J]

        for J, index in self.ws.items():
            previous, i = w(J[:-1]), J[-1]
            impose((1, index), (-1, 0), (-1, previous, i), (1, previous, 0),
                   (1, 0, i), (-1, 0, 0))
        for f in sorted(nf):
            if f == (0, 1):
                impose((1, 0), (-1, 0, 1))
                continue
            a = w(tuple(i for i in f if i >= 2))
            if 0 in f:
                impose((1, a), (-1, 0), (-1, a, 1), (1, 0, 1))
            elif 1 in f:
                impose((1, a, 0), (-1, 0, 0))
            else:
                impose((1, a), (-1, 0))
        for i in range(initial):
            for _ in range(d-1):
                i = system._gate(i, i)
        self.model = system.build()

    def lift(self, x):
        if len(x) != self.size or sum(x) != 1:
            raise ValueError("Use exact barycentric coordinates summing to one")
        v, h = x[1], 1-x[0]
        return ([v, h] + [v+u for u in x[2:]] + [h-u for u in x[2:]]
                + [v+prod(x[i] for i in J) for J in self.ws])

    def table(self, x):
        return self.model.table(self.lift(x))
