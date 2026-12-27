"""Exact checks for the moving ternary on commuting 3 by 3 matrices."""
from itertools import combinations_with_replacement
from sympy import Matrix, Poly, Symbol, expand, symbols, zeros


def E(i, j):
    a = zeros(3)
    a[i - 1, j - 1] = 1
    return a


def omega(A, B):
    # Contract the two pure-cube determinants with arbitrary symmetric tensors.
    r = symbols("r1:4")
    v = Matrix(r)
    s = 0
    for name, U, V in (("F", A.T, B.T), ("G", A, B)):
        p = Poly(Matrix.hstack(v, U*v, V*v).det(), *r)
        for indices in combinations_with_replacement(range(1, 4), 3):
            mon = tuple(indices.count(i) for i in range(1, 4))
            s += p.coeff_monomial(mon)*Symbol(name + "".join(map(str, indices)))
    return expand(s)


def quadratic(M, X):
    h = Symbol("h")
    A = M + h*X
    return omega(A, A*A).coeff(h, 2)


x, y, z, t = symbols("x y z t")
F111, F112, F113, F123, F133, F223, F233, G233, G333 = symbols(
    "F111 F112 F113 F123 F133 F223 F233 G233 G333")
R = E(1, 3)
X = Matrix([[0, y, t], [0, x, z], [0, 0, 0]])
Q = y*z-x*t
L = F111*y+(F112-G233)*x-G333*z
assert omega(X, R) == expand(L)
assert omega(X, X*X) == expand(L*Q)
A = quadratic(E(3, 3), X)
assert A.coeff(t, 2) == 0
assert A.coeff(t, 1).coeff(z, 1) == 0
assert A.coeff(t, 1).coeff(y, 1) == F111
print("Nilpotent centralizer and transverse minor verified")

R = E(3, 3)
X = Matrix([[x, y, 0], [z, -x, 0], [0, 0, t]])
Q = t**2-x**2-y*z
L = omega(X, R)
assert omega(X, X*X) == expand(L*Q)
A = quadratic(E(3, 1), X)
spec = {s: 0 for s in (L+A).free_symbols if str(s).startswith("G")}
spec.update({F113: 0, F223: 0})
assert L.subs(spec) == -2*F123*x
assert A.subs(spec).subs(x, 0) == 2*F233*y*z-2*F133*y*t
print("Semisimple centralizer and transverse minor verified")

a,b,c,e,p,q,r = symbols("a b c e p q r")
X = Matrix([[0,1,0],[p,a,b],[q,c,-a]])
Y = Matrix([[0,0,1],[q,c,-a],[r,e,-c]])
comm = X*Y-Y*X
assert comm[1,2] == p-2*(a*a+b*c)
assert comm[2,1] == -r+2*(c*c-a*e)
assert comm[1,1] == -q+a*c+b*e
assert comm.subs({p:2*(a*a+b*c), q:a*c+b*e, r:2*(c*c-a*e)}).applyfunc(expand)==zeros(3)
print("Cyclic-basis parametrization verified")

J = E(1,2)+E(2,3)
X = Matrix([[a,b,c],[0,-a,-b],[0,0,a]])
assert J*X+X*J == zeros(3)
op = Matrix.hstack(*[(J*E(i, j)+E(i, j)*J).reshape(9, 1)
                      for i in range(1, 4) for j in range(1, 4)])
assert op.rank() == 6
print("Regular nilpotent anticommutator kernel verified")

from itertools import combinations, product
basis = [E(1,1)-E(2,2), E(2,2)-E(3,3)]
basis += [E(i,j) for i,j in product(range(1,4),repeat=2) if i != j]
def tau(i,j,k):
    A,B,C = [basis[t] for t in (i,j,k)]
    return ((A*B-B*A)*C).trace()

# Coordinate matrix of the infinitesimal GL action.
tangent = zeros(56,64)
for n, triple in enumerate(combinations(range(8),3)):
    for a,j in enumerate(triple):
        for i in range(8):
            w = list(triple)
            w[a] = i
            tangent[n,i*8+j] = tau(*w)
assert tangent.rank() == 56
print("Cartan orbit differential rank 56 verified")

omit = {(6, 2), (6, 5), (7, 7), (7, 8), (8, 2), (8, 3), (8, 7), (8, 8)}
keep = [8*(i-1)+j-1 for i,j in product(range(1,9),repeat=2) if (i,j) not in omit]
assert tangent[:,keep].det(method="domain-ge") == -4*3**22
print("Cartan orbit minor -4*3^22 verified")


# Cubic residue field of the real seventh cyclotomic subfield at 2.
# In the power basis the reduced polynomial is T^3+T^2+1.
def mul(a, b):
    out = 0
    for _ in range(3):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 13
    return out


def trace(a):
    b = mul(a, a)
    return a ^ b ^ mul(b, b)


plane = [a for a in range(8) if trace(a) == 0]
assert len(plane) == 4
for a in plane[1:]:
    assert mul(a, a) in plane and mul(a, a) not in (0, a)
for a in range(1, 8):
    b = mul(a, a)
    assert mul(a, mul(b, mul(b, b))) == 1
print("Trace-zero binary anisotropy and nonzero cubic norms at 2 verified")


# Split the cyclic determinant over an algebraic closure. The three
# independent entries in each block are the three embeddings.
def cyclic_identity():
    from sympy import diag
    prime = Symbol('p')
    r, s, t = [symbols(prefix+'0:3') for prefix in ('r', 's', 't')]

    def sigma(x):
        return x[1:] + x[:1]

    def diff(x):
        return [a-b for a, b in zip(sigma(x), sigma(sigma(x)))]

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    U = Matrix([[0, 1, 0], [0, 0, 1], [prime, 0, 0]])
    R, S, T = [diag(*u) for u in (r, s, t)]
    assert U*R == diag(*sigma(r))*U
    square = (R + S*U + T*U**2)**2
    r2 = [square[i, i] for i in range(3)]
    s2 = [square[0, 1], square[1, 2], square[2, 0]/prime]
    t2 = [square[0, 2], square[1, 0]/prime, square[2, 1]/prime]
    P = 3*dot(diff(r), r2) + prime*(dot(s, sigma(t2))-dot(s2, sigma(t)))
    Z = -diag(*diff(r)) + S*U - T*U**2
    assert expand(P-3*Z.det()) == 0


cyclic_identity()
print("Cyclic determinant identity P = 3 Nrd verified")
