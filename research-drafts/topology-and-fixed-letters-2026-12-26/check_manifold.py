"""Checks for An Undecidable Question on One Smooth Manifold.

Run with Python 3.10+ and assertions enabled. Rows on the 5-spheres
are numbered from zero. The matrix calculation uses actual brackets.
"""
from collections import Counter
from itertools import combinations, product
from math import prod


def shuffle_pairing(p, q):
    """Triangulate a product of fundamental simplices by shuffles.
    Both simplices collapse their boundaries. Only nondegenerate
    projected front and back faces pair with the indicated cochains.
    """
    top = uv = vu = 0
    for pos in combinations(range(p+q), p):
        steps = [int(i in pos) for i in range(p+q)]
        orientation = (-1)**sum(i-j for j, i in enumerate(pos))
        uv += orientation * (sum(steps[:p]) == p and not sum(steps[p:]))
        vu += orientation * (not sum(steps[:q]) and sum(steps[q:]) == p)
        top += 1
    assert uv == 1 and vu == (-1)**(p*q)
    return top, uv, vu


def matmul(A, B):
    C = Counter()
    for (i,j), a in A.items():
        for (k,l), b in B.items():
            if j == k:
                C[i,l] += a*b
    return {k:v for k,v in C.items() if v}


def bracket(A, B):
    """Orientation from the ordered product cell, in odd dimensions."""
    C = Counter(matmul(B,A))
    C.subtract(matmul(A,B))
    return {k:v for k,v in C.items() if v}


def mat5(x, middle, y):
    return {(1,3): x, (2,4): middle, (3,5): y}


def nested(t):
    return bracket(bracket(bracket({(1,2): t}, {(2,3): 1}), {(3,4): 1}), {(4,5): 1})


def ten_cells(t, five, targets, rows):
    """A row of triples (coefficient, i, j) encodes a sum of [u_i,u_j].
    Coefficient -target multiplies the nested attaching term. A value is
    minus the curvature evaluated on the oriented attaching sphere.
    """
    n = nested(t).get((1,5), 0)
    return [target*n - sum(k*bracket(five[i],five[j]).get((1,5),0)
                           for k,i,j in row) for target,row in zip(targets,rows,strict=True)]


TINY = [
    [(1,0,1)],
    [(1,0,2)],
    [(1,3,1)],
    [(1,2,1),(-1,0,3)],
    [(6,2,3),(-5,2,1),(1,0,1)]]
TINY_V = [1,0,0,0,0]


def tiny(x, y, middle=(17,-5,0,43)):
    f = [mat5(*v) for v in zip(x,middle,y,strict=True)]
    return ten_cells(1,f,TINY_V,TINY)


def all_solutions(m):
    """Check every raw pair of vectors, before choosing the unit chart."""
    count = Counter()
    for pair in product(range(m),repeat=8):
        x,y = pair[:4],pair[4:]
        if (x[0]*y[1]-x[1]*y[0])%m != 1:
            continue
        if not any(a%m for a in tiny(x,y)):
            z = (x[2]*y[1]-x[1]*y[2]) % m
            count[z] += 1
    return count


def sl2(m):
    return sum((a*d-b*c)%m == 1 for a,b,c,d in product(range(m),repeat=4))


def roots(m):
    return {z for z in range(m) if (2*z-1)*(3*z-1)%m == 0}


def test_chart():
    for m in range(2,6):
        solutions = all_solutions(m)
        assert solutions == {z:sl2(m) for z in roots(m)}
        print('Raw pairs, modulus', m, 'normalized root counts', sorted(solutions.items()))
    for m in range(2,257):
        assert roots(m)
        for z in roots(m):
            assert not any(a%m for a in tiny([1,0,z,0],[0,1,0,z]))
        assert any(prod((z*z-d) for d in (13,17,221))%m == 0 for z in range(m))
    print('Both arithmetic examples have a solution modulo every m from 2 to 256')
    for z in range(-12,13):
        v = tiny([1,0,z,0],[0,1,0,z])
        assert v == [0,0,0,0,(2*z-1)*(3*z-1)]
    for seq in product((-1,0,1),repeat=8):
        x,y=seq[:4],seq[4:]
        def p(i,j):
            return x[i]*y[j]-x[j]*y[i]
        predicted = [p(0,1)-1,p(0,2),p(3,1),p(2,1)-p(0,3),6*p(2,3)-5*p(2,1)+p(0,1)]
        assert tiny(x,y) == tiny(x,y,(-23,0,13,2)) == predicted
    print('6561 pairs of vectors, each with two different middle choices, agree integrally')


class Chart:
    """Compile affine equations in 1, z_i, z_i z_j to the attaching data.

    Include each parameter as a variable. The corresponding equation has
    that parameter on the right. The targets are the coefficients in
    v_0 + t_1 v_1 + ... + t_k v_k. The nested attaching weights are their
    negatives. Products of higher degree can use intermediate variables.
    """
    def __init__(self, variables, parameters=0):
        self.names = tuple(variables)
        self.X = {name:2+2*i for i,name in enumerate(variables)}
        self.Y = {name:x+1 for name,x in self.X.items()}
        self.rows = []
        self.parameters = parameters
        self.targets = []
        assert len(self.X) == len(variables)
        self.append([(1,0,1)], [1]+[0]*parameters)
        for name in variables:
            i,j = self.X[name],self.Y[name]
            self.append([(1,0,i)])
            self.append([(1,j,1)])
            self.append([(1,i,1),(-1,0,j)])
        for i in range(parameters):
            self.append([(1,self.X[variables[i]],1)],
                        [int(j==i+1) for j in range(parameters+1)])

    def append(self, row, target=None):
        self.rows.append(row)
        self.targets.append(target or [0]*(self.parameters+1))

    def equation(self, *terms):
        row = []
        for coeff, *factors in terms:
            if not factors:
                row.append((coeff,0,1))
            elif len(factors) == 1:
                row.append((coeff,self.X[factors[0]],1))
            else:
                i,j = factors
                row.append((coeff,self.X[i],self.Y[j]))
        self.append(row)

    def evaluate(self, parameters, values):
        assert len(parameters) == self.parameters
        first = (1, *parameters)
        targets = [sum(t*u for t,u in zip(first,v,strict=True)) for v in self.targets]
        f = [mat5(1,7,0),mat5(0,11,1)]
        for i, name in enumerate(self.names):
            z = values[name]
            f += [mat5(z, i**2,0), mat5(0, 3-i,z)]
        return ten_cells(1,f,targets,self.rows)


def small_family():
    # In Z this asks for t = z^2.  Over every Z/m the added factor suffices.
    C = Chart(('t','z','w','u','v'), 1)
    C.equation((1,'u'),(-6,'w','w'),(5,'w'),(-1,))
    C.equation((1,'v'),(-1,'z','z'),(1,'t'))
    C.equation((1,'u','v'))
    print('Square-parameter family: 5 spheres of dimension 3,',
          2+2*len(C.names),'of dimension 5,',len(C.rows),'ten-cells')
    for t,z,w in product(range(-3,6),range(-2,3),range(-3,4)):
        u,v = (2*w-1)*(3*w-1),z*z-t
        answer = C.evaluate([t],dict(t=t,z=z,w=w,u=u,v=v))
        assert answer == [0]*(len(C.rows)-1)+[u*v]
        assert (not any(answer)) == (z*z == t)
    print('315 evaluations of a compiled family recover (2w-1)(3w-1)(z^2-t)')


def main():
    for p,q in [(3,3),(3,5),(5,3),(3,7),(7,3),(5,5)]:
        print(f'S^{p} x S^{q}, shuffles and two cup evaluations',shuffle_pairing(p,q))
    for t in range(-5,6):
        assert nested(t) == ({(1,5):-t} if t else {})
    test_chart()
    small_family()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    main()
