"""Exact checks for Rank-Two.tex. Run with Python 3 and SymPy."""
from itertools import combinations
from sympy import Matrix, cancel, expand, symbols, zeros


def contraction(terms, x, y):
    """Coefficients of tau(x,y,-), in the named coordinate order."""
    c = [0] * len(x)
    for term in terms.split():
        sign = -1 if term.startswith("-") else 1
        i, j, k = map(int, term.lstrip("-"))
        for a, b, d in ((i, j, k), (j, k, i), (k, i, j)):
            c[d] += sign * (x[a] * y[b] - x[b] * y[a])
    return list(map(cancel, c))


def check(terms, x, y):
    c = contraction(terms, x, y)
    assert c == [0] * len(c), c


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


r, s, h, k, m, n, l, d, a, b = symbols("r s h k m n l d a b")
p, q, t, u, v, w, g, j = symbols("p q t u v w g j")
i, z, c, e, f, R, V, U = symbols("i z c e f R V U")
X, Y, Z = symbols("X Y Z")

# The degree-two and degree-one Kronecker blocks, including the
# rank drop of the latter. Coordinates epsilon, a, b, U, V (, H).
pencil2 = "012 -146 -157 236 247"
pencil1 = "012 -145 235 167"
check(pencil2, [r, -n*k*p, -n*k*q, X, Y, Z, v, (s*k-p*v)/q],
      [s, 0, 0, n*p*p, n*p*q, n*q*q, 0, 0])
check(pencil1, [r, -k*p, -k*q, X, Y, k*s, Z, U],
      [s, 0, 0, p, q, 0, 0, 0])
check(pencil1, [r, 0, -m, X, Y, v, Z, U],
      [(n*v + Z*t-U*w)/m, 0, 0, 0, n, 0, w, t])
assert expand((-s+n*q)*X+n*l*s*k-n*n*q*l*k-(s-n*q)*(-X+n*l*k)) == 0
print("Both pencil blocks, exceptional determinant, and scalar factor: OK")

# Symplectic net with traceless involutions A and B on the two rows.
net = "012 145 -167 247 -256 345 367"
A = Matrix.diag(1, 1, -1, -1)
B = Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
T = Matrix([p,q,t,u])
assert A*B == -B*A
check(net, [r,a,b,k,*list((a*A*T+b*B*T+k*T)/h)],
      [2*(p*u-q*t)/h,0,0,h,p,q,t,u])
a0, b0, k0 = q*q-p*p, -2*p*q, p*p+q*q
assert (Matrix([[k0+a0,b0],[b0,k0-a0]])*Matrix([p,q])).applyfunc(expand) == zeros(2,1)
C = Matrix([[X,Y],[Y,Z]])
T1, T2 = Matrix([p*t,p*u]), Matrix([q*t,q*u])
H = (Matrix([[t,u]])*C*Matrix([t,u]))[0]
assert expand(2*(T1.T*C*T2)[0] - 2*p*q*H) == 0
assert expand((T2.T*C*T2)[0]-(T1.T*C*T1)[0]-(q*q-p*p)*H) == 0
print("Nonsingular net, projection conic, and restriction of both quadratics: OK")

# Mixed rank two and rank one in the residual volume case.
volume2 = "012 167 247 -256 345"
check(volume2, [r,n*k,-m*k,(w*l+m*m*k)/n,l*p,l*q,U,(U*q-k*s)/p],
      [s,0,0,w,n*p,n*q,m*p,m*q])
volume1 = "012 167 237 345"
check(volume1, [r,k*n,-k*z,l*n,l*t,l*u,V,-k*s],
      [s,0,0,n,t,u,z,0])
assert expand((h*c*i*j)*r - (l*c*j)*h*j*X + (k*c*i)*h*i*Y
              - h*c*(i*j*r-l*j*j*X+k*i*i*Y)) == 0
print("Residual volume with a two-space block, both ranks and factorization: OK")

# A rank-two witness checking the sign of the contraction by the a axis.
# Coordinates epsilon,a,b,c and the four symplectic ones. Both epsilon*b
# and alpha have value 2, so alpha-epsilon*b vanishes, including modulo 5.
check("012 145 -167 345 367", [1,0,0,0,1,0,1,0], [0,0,2,0,0,1,0,-1])
print("Contraction sign on the two-form pencil checked")

# Mixed rows with zero two-space blocks.
symmetric = "012 345 136 147 246 257"
# W=(W0,w,g) must send (q,-p) to (-m v/n,m u/n).
W = Matrix([[(w*p-m*v/n)/q,w],[w,(w*q-m*u/n)/p]])
tvec = Matrix([u,v])
assert (W*Matrix([q,-p])-Matrix([-m*v/n,m*u/n])).applyfunc(cancel) == zeros(2,1)
lv = (W*tvec)[0]/p
check(symmetric, [r,m*q,-m*p,W[0,0],W[0,1],W[1,1],U,((lv-m*s)/n-p*U)/q],
      [s,0,0,n*p*p,n*p*q,n*q*q,u,v])
singular = "012 345 136 147 256"
check(singular, [R,k*w,-k*z,l*z-k*n,k*t,l*w,l*t-k*s,V],
      [s,0,0,z,0,w,t,n])
quad = lambda x,y,z: x*y+g*c*z*z
assert expand(quad(X,Y-g*c*(2*v*Z+v*v*X),Z+v*X)-quad(X,Y,Z)) == 0
print("Symmetric and incomplete matrices, and ternary isometry: OK")

# Cyclic model. Coordinates h1,h2,u1,u2,u3,v1,v2,v3.
cyclic = "025 136 -047 -147 567"
check(cyclic, [a,b,r,(b*p-d*j)/h,((a+b)*q-d*i)/h,d,b*i/h,(a+b)*j/h],
      [0,h,i*j/h,p,q,0,i,j])
def graph(a,b):
    return [a,b,X*a-q*t*b, Y*b+t*p*(a+b), -Z*(a+b)-p*q*a,
            p*a,q*b,-t*(a+b)]

check(cyclic,graph(1,0),graph(0,1))
def shift(vec):
    w = list(vec)
    w[6] -= t*vec[1]
    w[2] -= t*vec[7]
    w[4] += t*vec[5]
    return w

I = Matrix.eye(8)
for i0,j0,k0 in combinations(range(8),3):
    x0,y0,z0 = (list(I.col(a0)) for a0 in (i0,j0,k0))
    before = contraction(cyclic,x0,y0)[k0]
    after = Matrix(contraction(cyclic,shift(x0),shift(y0))).dot(Matrix(shift(z0)))
    assert expand(after-before) == 0
print("Cyclic kernel and graphs, and all 56 ruling-change coefficients: OK")
