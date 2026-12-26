"""Integer controls for Can a Massey Product Cancel an Identity Matrix?

Use Python 3.10+ with assertions enabled. The bar multiplication in check_massey
uses ordered disk words. Here every distinct labelled vertex has its own slot,
so repeated positions with different labels are retained throughout the lift.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, gcd

from check_massey import Ring, add, scale, signed


class Labelled(Ring):
    def __init__(self,n,a,b,d):
        super().__init__(n,a,b)
        self.original = Ring(n,a,b)
        self.slots = tuple(i for i in range(2*n) for _ in
                           range(1 if i//2 in (0,n-1) else d))
        self.N = len(self.slots)
        self.full = frozenset(range(self.N))
        self.w = tuple(self.original.w[i] for i in self.slots)
        self.choices = [tuple(i for i in self.full if self.slots[i] == v)
                        for v in range(2*n)]
        self.names = list(product(*[range(len(c)) for c in self.choices[::2]]))
        self.corrections = Counter()

    def edge(self,i,j):
        a,b = self.slots[i],self.slots[j]
        return (a == b and i != j) or self.original.edge(a,b)

    def standard(self):
        A = {}
        for i,j in combinations(range(self.n+1),2):
            if j-i == self.n:
                continue
            row = Counter()
            for labs in product(*(range(len(q)) for q in self.choices[2*i:2*j:2])):
                J = [self.choices[v][labs[v//2-i]] for v in range(2*i,2*j)]
                row.update(scale(signed(j-i-1), self.basis(J,J[0])))
            A[i,j] = add(row)
        return A

    def primitive(self,err):
        """Integrate the signed coefficient differences on every support."""
        by_support = defaultdict(dict)
        for w,c in err.items():
            J = tuple(i for i,s in enumerate(w) if s)
            a,b = (i for i in J if w[i] == 2)
            by_support[J][a,b] = c*self.basis(J,a,b)[w]
        ans = Counter()
        for J,values in by_support.items():
            repeated = len({self.slots[i] for i in J}) < len(J)
            self.corrections[repeated] += 1
            assert not {0,self.N-1} <= set(J)
            unseen = set(J)
            f = {}
            while unseen:
                r = min(unseen,key=lambda a:(1-self.slots[a]%2,a))
                unseen.remove(r)
                f[r] = 0
                stack = [r]
                while stack:
                    u = stack.pop()
                    for v in J:
                        if not self.edge(u,v):
                            continue
                        val = f[u] + signed(u>v)*values.get(tuple(sorted((u,v))),0)
                        if v in f:
                            assert f[v] == val
                        else:
                            unseen.remove(v)
                            f[v] = val
                            stack.append(v)
            for v,c in f.items():
                if c:
                    ans.update(scale(c,self.basis(J,v)))
        assert self.d(add(ans)) == err
        return add(ans)

    def matrix(self,cochain):
        ans = []
        for x in self.names:
            row = []
            for y in self.names:
                J = tuple(c[(y if v%2 else x)[v//2]]
                          for v,c in enumerate(self.choices))
                path = [J[0],J[-1],J[1],J[-2],J[0]]
                value = 0
                for a,b in zip(path,path[1:]):
                    (w,s), = self.basis(J,a,b).items()
                    value += s*signed(a>b)*cochain.get(w,0)
                row.append(value)
            ans.append(row)
        return ans

    def entries(self,P,coeff):
        S = sorted(P)
        vertex = 0 if 0 in P else self.N-1
        result = Counter()
        for i,sel in enumerate(product(*(self.choices[v] for v in S))):
            result.update(scale(coeff[i],self.basis(sel,vertex)))
        ans = add(result)
        assert not self.d(ans)
        return ans

    def full_system(self):
        A = self.standard()
        ell,h = self.left,self.n-self.right
        assert ell <= h
        outside = [i for i in range(self.n) if not ell <= i < h]
        P = {0} | {2*i+1 for i in outside[:-1]}
        Q = {2*self.n-1} | {2*i for i in outside[1:]}
        D = len(self.names)
        initial = [(0,ell,P), (h,self.n,Q)]
        if ell == h:
            initial += [(0,self.right,Q), (self.right,self.n,P)]
            coeff = [[(1,3,-2,4,6)[(i+t)%5] for i in range(D)] for t in range(4)]
        else:
            coeff = [[1]+[0]*(D-1)]*2
        for (i,j,J),c in zip(initial,coeff):
            A[i,j] = add(A[i,j],self.entries(J,c))
        for i,j in sorted(A,key=lambda u:u[1]-u[0]):
            err = add(self.rhs(A,i,j),scale(-1,self.d(A[i,j])))
            if err:
                A[i,j] = add(A[i,j],self.primitive(err))
            assert self.d(A[i,j]) == self.rhs(A,i,j)
            assert all(self.degree(w)==(j-i)*self.W+1 for w in A[i,j])
        val = self.rhs(A,0,self.n)
        assert not self.d(val)
        M = self.matrix(val)
        delta = [[x-signed(self.n-1)*(i==j) for j,x in enumerate(row)]
                 for i,row in enumerate(M)]
        if ell == h:
            signs = [(s,t) for s,t in product((1,-1),repeat=2)
                     if all(delta[i][j] ==
                            s*coeff[1][i]*coeff[0][j] + t*coeff[2][i]*coeff[3][j]
                            for i,j in product(range(D),repeat=2))]
            assert len(signs)==1
            assert self.corrections[False] == 0
            return signs[0], M
        assert abs(delta[0][0]) == 1
        return delta[0][0], M


def numerator(n,L,r,d):
    """d^m times the matching polynomial at m. Stop if nonpositive."""
    Q = [1]
    for m in range(1,n):
        val = d*(Q[-1] - sum((n-t*r)*comb(m-1,t*L)*Q[m-1-t*L]
                            for t in range(1,(m-1)//L+1)))
        if val <= 0:
            return 0
        Q.append(val)
    return Q[-1]//d


def first_size(n,a,b):
    g = gcd(a,b)
    L,r = (a+b)//g,max(a,b)//g
    low,high = 0,1
    while not numerator(n,L,r,high):
        low,high = high,2*high
    while low+1 < high:
        d = (low+high)//2
        if numerator(n,L,r,d):
            high = d
        else:
            low = d
    return high


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions by dropping -O.')
    print('Full labelled complex: (n,a,b,d), vertices, matrix size,',
          'support corrections (transversal-compatible, repeated), signs')
    for args in [(4,1,1,2),(4,1,1,3),(5,2,1,2),(5,1,2,2),
                 (6,3,1,2),(5,1,1,2),(6,1,1,2),(6,2,1,2)]:
        ring = Labelled(*args)
        result, mat = ring.full_system()
        print(args, ring.N,len(mat),tuple(ring.corrections[j] for j in (False,True)),result)
        if args == (4,1,1,2):
            print('Projected matrix when both orders of changes are used')
            for v in mat:
                print(*(f'{x:3d}' for x in v))
    print('Smallest d certified by the recursion alone')
    print(' n    L=2   L=4   L=6   L=8   L=10')
    for n0 in [4,5,6,7,8,9,10,12,16,20,40,80,160]:
        print(f'{n0:3d}',*(f'{first_size(n0,l-1,1):5d}' for l in [2,4,6,8,10]))
