#!/usr/bin/env python3
"""Exact finite controls for the accompanying proof. Standard library only.

The checks are examples, enumerations and algebraic calculations. They are
not a proof of asymptotics, of sign-rank minima, or of the cited theorems.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def exponents():
    sig = F(1,58)
    eta = sig/(14+2*sig)
    check(eta/27 == F(1,21978))
    check((F(1,4)-sig)*(F(1,2)-2*eta)>F(1,12))
    check((F(1,54)+sig)*(F(1,2)+eta)<F(1,54))
    check(((1+eta)*(4+sig)+16)/(10+sig)==2-eta)
    check(F(1,2)-9*eta>0)
    print('one-dimensional family gain:',eta/27)
    # Powers of K in the ratio-set proof, with H >= s/K^3.
    growth, loss = 6, 3
    cover = growth + loss
    pair_bound = 4 * growth + 2 * cover
    mismatch = pair_bound + 2 * loss
    times = pair_bound + cover + 2 * loss
    shift = pair_bound + growth + 3 * loss
    whole = pair_bound + 4 * loss
    check((mismatch, times, shift, whole) == (48, 57, 57, 54))
    tc = [(5 - F(1, max(times, shift) + 1), 0),
          (5 - F(1, loss + 1), F(1, 3 * (loss + 1))),
          (5 + F(1, whole), -F(1, whole))]
    # T(a) <= a^u q^v -> normalized exponent in (12).
    general = [(F(7, 3) + (u - 4) / 6, -F(v, 3)) for u, v in tc]
    check(general == [(F(5, 2)-F(1, 348), 0),
                      (F(5, 2)-F(1, 24), -F(1, 36)),
                      (F(5, 2)+F(1, 324), F(1, 162))])
    low = F(2, 5)
    check(2 + low == F(5, 2) - 2 * low / 8 == F(12, 5))
    cap = 2 / (F(1, 2) + 2 - 2 * low)
    check(cap == F(20, 17))
    prime = [(2 + low, 0), (F(7, 2), cap)]

    def matrix(rows):
        out = []
        for a, u in rows:
            row = []
            for b, v in rows:
                d, e = (4-a)/8, (4-b)/8
                lam = F(3, 16)-F(u+v, 16)
                check(0 <= d <= F(1, 2) and 0 <= e <= F(1, 2))
                check((1-2*d)/2+(1-2*e)/2+e == 1-d, 'Holder')
                g = (d+e)/2-lam
                c = g/(3-3*d-e)
                check(c == (5-a-b+u+v)/(16*(3-3*d-e)) and c > 0, a,b,u,v,d,e,c,lam)
                # Check the moment exponent two ways, before substitution.
                for j in range(1, 7):
                    bj = (2*j-1)*c
                    via_mass = (lam + (j*(1-2*e)+(j+1)*(1-2*d))/2
                                + e*(j-F(1, 2)-bj))/(1-d)
                    nxt = (g+e*bj)/(1-d)
                    check(via_mass == j+F(1, 2)-nxt)
                    check(nxt <= (2*j+1)*c)
                row.append(c)
            out.append(row)
        return out

    uniform, pr = matrix(general), matrix(prime)
    check(uniform == [[F(1,6260), F(35,74958), F(7,42269)],
                      [F(5,10662), F(1,1284), F(11,23170)],
                      [F(7,42297), F(11,23286), F(1,5836)]])
    check(pr == [[F(1,176), F(47,6358)], [F(47,7106), F(3,374)]])
    check(min(map(min, uniform)) > F(1,6300) > F(1,10**8))
    check(min(map(min, pr)) > F(1,180) > F(1,1000))
    check((4-F(9,4))/3 == F(7,12))
    check(min(F(1,4)/(3-3*d-e) for d,e in
              [(0,F(1,2)),(F(1,2),0)]) == F(1,10))
    check(matrix([(F(2),0)]) == [[F(1,32)]])
    for label, table in [('odd degree', uniform), ('prime', pr)]:
        print(label, 'gain table', [[str(x) for x in r] for r in table])


class Field:
    """Small prime fields and a polynomial-basis GF(27)."""
    def __init__(self, q):
        self.q = q
        self.p = 3 if q == 27 else q
        self.el = range(q)
        self.nz = range(1,q)
        if q == 27:
            # T^3 - T - 1, no root in GF(3).
            check(all((i**3-i-1)%3 for i in range(3)))
            def digits(x):
                return [x%3, x//3%3, x//9]
            def add(x,y):
                return sum(((a+b)%3)*3**i for i,(a,b) in
                           enumerate(zip(digits(x),digits(y))))
            def mul(x,y):
                a = [0]*5
                for i,b in enumerate(digits(x)):
                    for j,c in enumerate(digits(y)):
                        a[i+j] += b*c
                for i in [4,3]:
                    a[i-2] += a[i]
                    a[i-3] += a[i]
                return sum((a[i]%3)*3**i for i in range(3))
        else:
            def add(x,y): return (x+y)%q
            def mul(x,y): return x*y%q
        self.plus = [[add(i,j) for j in self.el] for i in self.el]
        self.times = [[mul(i,j) for j in self.el] for i in self.el]
        self.neg = [r.index(0) for r in self.plus]
        self.inv = [None] + [r.index(1) for r in self.times[1:]]
        self.ns = next(i for i in self.nz if i not in {mul(x,x) for x in self.el})
        if q%4 == 3:
            self.ns = self.neg[1]
        self.tr = [x if q != 27 else self.a(x,self.a(self.power(x,3),self.power(x,9)))
                   for x in self.el]
        check(set(self.tr) == set(range(self.p)))
        for x,y,z in product(self.el,repeat=3):
            check(self.m(x,self.a(y,z)) == self.a(self.m(x,y),self.m(x,z)))
        for x in self.nz:
            check(self.power(x,q-1) == 1)

    def a(self,x,y): return self.plus[x][y]
    def d(self,x,y): return self.plus[x][self.neg[y]]
    def m(self,x,y): return self.times[x][y]
    def power(self,x,k):
        z = 1
        for _ in range(k):
            z = self.m(x,z)
        return z

    def add(self,x,y): return (self.a(x[0],y[0]),self.a(x[1],y[1]))
    def diff(self,x,y): return (self.d(x[0],y[0]),self.d(x[1],y[1]))
    def norm(self,x):
        a,b = x
        return self.d(self.m(a,a), self.m(self.ns,self.m(b,b)))
    def prod(self,x,y):
        a,b = x
        c,d = y
        return (self.a(self.m(a,c),self.m(self.ns,self.m(b,d))),
                self.a(self.m(a,d),self.m(b,c)))
    def value(self,z):
        return self.a(self.a(z[0],z[0]),self.norm(z))
    def perp(self,x,y):
        return self.m(x[0],y[0]) == self.m(self.ns,self.m(x[1],y[1]))
    def pts(self):
        return [(i%self.q,i//self.q) for i in range(self.q**2)]


def subsets(a, sizes):
    for k in sizes:
        yield from combinations(a,k)


def histnorm(c):
    return sum(v*v for v in c.values())


def ratios(kfield):
    f = kfield
    cases = 0
    for A in subsets(f.el, range(2, min(f.q,5)+1)):
        dif = {f.d(x,y) for x in A for y in A}
        ratioset = {f.m(a,f.inv[b]) for a in dif for b in dif if b}
        for r in set(f.el)-ratioset:
            check(len({f.a(x,f.m(r,y)) for x in A for y in A}) == len(A)**2)
        pairs = Counter(f.m(f.d(z,x),f.inv[f.d(y,x)]) for x,y,z in
                        product(A,repeat=3) if len({x,y,z}) == 3)
        count = histnorm(pairs) + 2*len(A)**2*(len(A)-1)*(len(A)-2)
        if f.q <= 7 and len(A) <= 5:
            grid = list(product(A, repeat=2))
            actual = 0
            for x,y,z in combinations(grid,3):
                a,b = f.diff(y,x)
                c,d = f.diff(z,x)
                actual += 6*(f.m(a,d) == f.m(b,c))
            check(count == actual, 'triples', A)
            cases += 1  # Count only completed direct comparisons.
    return cases


def graph_controls():
    # Test induced-neighborhood counts and walk encodings on all 3x3 graphs.
    cells = list(product(range(3),repeat=2))
    for mask in range(1,512):
        edges = {(x,y) for j,(x,y) in enumerate(cells) if (mask>>j)&1}
        l = [{y for a,y in edges if a==x} for x in range(3)]
        r = [{x for x,b in edges if b==y} for y in range(3)]
        sizes = [sum((a,b) in edges for a in r[y] for b in l[x]) for x,y in cells]
        check(sum(sizes) == sum(len(l[a])*len(r[b]) for a,b in edges))
        check(4*9*sum(sizes) >= len(edges)**3)
        seen = {}
        for x,y,z,w,u in product(range(3),repeat=5):
            if y in l[x]&l[z] and w in l[z]&l[u]:
                key = (x-y,z-y,z-w,u-w)
                check(key[0]-key[1]+key[2]-key[3] == x-u)
                check(seen.setdefault((x,key),(y,z,w,u)) == (y,z,w,u))
    print('graph controls: 511 nonempty graphs')


def energy(f,A,flags=True):
    counts = Counter((f.diff(x,y),f.d(f.norm(x),f.norm(y))) for x,y in product(A,repeat=2))
    val = histnorm(counts)
    if not flags:
        return val
    aset = set(A)
    nondeg = 0
    adjacency = defaultdict(set)
    for x in A:
        disps = {y:f.diff(y,x) for y in A if y != x}
        for y,z in combinations(disps,2):
            a,b = disps[y],disps[z]
            if not f.perp(a,b):
                continue
            w = f.add(y,b)
            if w not in aset:
                continue
            check(len({x,y,z,w}) == 4)
            check(f.a(f.norm(x),f.norm(w)) == f.a(f.norm(y),f.norm(z)))
            def direction(v):
                return f.m(v[1],f.inv[v[0]]) if v[0] else f.q
            dirs = tuple(sorted([direction(a),direction(b)]))
            check(dirs[0] != dirs[1])
            key = (x,dirs)
            check(w not in adjacency[key], 'opposite point repeated')
            adjacency[key].add(w)
            nondeg += 2
    for (x,dirs),neighbors in adjacency.items():
        for w in neighbors:
            check(x in adjacency.get((w,dirs),set()))
    check(val == 2*len(A)**2-len(A)+nondeg, 'energy')
    return val


def eis_mul(z,w):
    a,b = z
    c,d = w
    return (a*c-b*d, a*d+b*c-b*d)


def eis_sum(z):
    a,b,c = z
    return (a-c,b-c)


def eis_norm(z):
    a,b = z
    return a*a-a*b+b*b


def weighted_fourier(f,A,B):
    # Exact Z in Z[exp(2 pi i/3)]. Check (14) and the intermediate
    # differencing identity independently, allowing arbitrary fixture signs.
    def phase(x,y):
        return f.tr[f.value(f.prod(x,y))]
    left = [1 if j%3 else -1 for j in range(len(A))]
    right = [(-1)**j for j in range(len(B))]
    signed = [0]*3
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            signed[phase(x,y)] += left[i]*right[j]
    val = eis_norm(eis_sum(signed))
    pair_sq = 0
    for y,z in product(B,repeat=2):
        a = [0]*3
        for x in A:
            a[(phase(x,y)-phase(x,z))%3] += 1
        pair_sq += eis_norm(eis_sum(a))
    cyc = [0]*3
    for x,u in product(A,repeat=2):
        dx = f.diff(x,u)
        da = f.d(f.norm(x),f.norm(u))
        for y,v in product(B,repeat=2):
            prod0 = f.prod(dx,f.diff(y,v))[0]
            arg = f.a(f.a(prod0,prod0), f.m(da,f.d(f.norm(y),f.norm(v))))
            cyc[f.tr[arg]] += 1
    check(eis_sum(cyc) == (pair_sq,0))
    check(val**2 <= (len(A)*len(B))**2*pair_sq)
    check(pair_sq**2 <= f.q**3*energy(f,A)*energy(f,B))


def spectrum(f):
    # Write the group in a cyclic order by exhaustive search in fixtures.
    # For the ternary phase compute sum of powers of squared singular values
    # by exact cyclic convolution. No floating-point spectral estimates.
    q = f.q
    n = q*q-1
    for g in f.pts()[1:]:
        order = []
        x = (1,0)
        while True:
            order.append(x)
            x = f.prod(x,g)
            if x == (1,0):
                break
            check(len(order) < n)
        if len(order) == n:
            break
    check(len(set(order)) == n)
    phase = [f.tr[f.value(z)] for z in order]
    check(Counter(phase) == Counter(f.tr[f.value(x)] for x in f.pts()[1:]))
    def digit_sign(t):
        if f.p == 3:
            while t and t%3==0:
                t //= 3
            return 1 if t%3!=1 else -1
        return 1 if t == q-1 or t <= (q-3)//2 else -1
    check(sum(digit_sign(t) for t in f.el)==1)
    check(digit_sign(0)==digit_sign(f.neg[1])==1)
    balanced = [digit_sign(f.value(x)) for x in order]
    check(sum(balanced)==0)
    check(all(sum(balanced[(i+j)%n] for i in range(n))==0 for j in range(n)))
    if f.p == 3:
        cov = []
        for j in range(n):
            counts = [0]*3
            for i in range(n):
                counts[(phase[(i+j)%n]-phase[i])%3] += 1
            cov.append(eis_sum(counts))
        # At q=27 the two order-four characters attain 2q exactly.
        # Remove their known contribution before bounding the rest by trace.
        sat = 0
        if q == 27:
            check(n%4 == 0)
            terms = [[0]*3 for _ in range(2)]
            for i,t in enumerate(phase):
                terms[i%2][t] += 1 if i%4 < 2 else -1
            e,o = map(eis_sum,terms)
            check(e[0]*o[1] == e[1]*o[0])  # Im(e * conjugate(o)) = 0
            check(eis_norm(e) + eis_norm(o) == (2*q)**2)
            sat = 2
        k = 1
        while n*cov[0][0] > (1+sat)*(2*q)**(2*k):
            check(k < 64, 'moment test inconclusive', q)
            new = []
            for j in range(n):
                u,v = 0,0
                for i,z in enumerate(cov):
                    a,b = eis_mul(z,cov[j-i])
                    u += a
                    v += b
                new.append((u,v))
            k *= 2
            cov = new
        rem = n*cov[0][0]-sat*(2*q)**(2*k)
        check(cov[0][1]==0 and 0<rem <= (2*q)**(2*k))
        print('exact torus phase spectral certificate q =',q,'Gram power',k)
    else:
        # Test W after clearing its denominator.
        p = f.p
        weights = [p+1 if t<(p-1)//2 else 1-p for t in range(p)]
        check(sum(weights)==0 and min(map(abs,weights)) == p-1)
        signs = [1 if weights[t]>0 else -1 for t in phase]
        check(all(sum(signs[(i+j)%n] for i in range(n)) == sum(signs)
                  for j in range(n)))


def original_phase(f):
    # Cauchy-Schwarz endpoint of the two cubings, in the Eisenstein ring.
    s=isqrt(f.q)+1
    A=list(f.el)[:s]
    B=list(f.el)[1:1+s]
    def sums(C):
        return Counter(f.add(f.add(x,y),z) for x,y,z in product(
            [(t,f.m(t,t)) for t in C],repeat=3))
    U,V=sums(A),sums(B)
    for C,R in [(A,U),(B,V)]:
        sheared=Counter()
        for x,y in product(C,repeat=2):
            a=f.a(x,y)
            b=f.a(f.m(x,x),f.m(y,y))
            for z in C:
                u=f.a(z,a)
                v=f.a(f.m(u,u),f.a(f.m(a,a),b))
                v=f.d(v,f.m(f.a(a,a),u))
                sheared[u,v]+=1
        check(R==sheared and max(R.values())<=2*s)
    for al,be in product(product((1,-1),repeat=s),repeat=2):
        Z=[0]*3
        for i,x in enumerate(A):
            for j,y in enumerate(B):
                t=f.m(x,y)
                Z[f.tr[f.a(t,f.m(t,t))]]+=al[i]*be[j]
        check(eis_norm(eis_sum(Z))**9 <=
              f.q**2*histnorm(U)*histnorm(V)*s**24, 'odd powers')


def test_fields():
    total = triples = 0
    for q in (3,5,7,11,27):
        f = Field(q)
        P = f.pts()
        check(all(f.norm(x)!=0 for x in P[1:]))
        for x in P:
            check(f.a(f.value(x),1) == f.norm(f.add((1,0),x)))
            for y in (P if q<=7 else P[::19]):
                check(f.norm(f.prod(x,y)) == f.m(f.norm(x),f.norm(y)))
        if q <= 7:
            triples += ratios(f)
        if q == 3:
            for A in subsets(P, range(1,len(P)+1)):
                energy(f,A)
                total += 1
        else:
            for a in [P[:q],P[::q],P[1:2*q:2],
                      P[:q*(isqrt(q)+1)],P[::max(1,q//2)][:q+2]]:
                energy(f,a)
                total += 1
        if f.p == 3:
            original_phase(f)
            weighted_fourier(f, P[1:q+1],P[1::q][:q])
            weighted_fourier(f, P[1:2*q:2][:14], P[2:3*q:3][:14])
        spectrum(f)
    check(triples == 142, 'direct grid comparisons', triples)
    print('grid triple controls:',triples,'energy and flag controls:',total)


def mm(A,B):
    cols = list(zip(*B))
    return [[sum(x*y for x,y in zip(r,c)) for c in cols] for r in A]


def tr(A):
    return [list(col) for col in zip(*A)]


def frob2(A):
    return sum(v*v for r in A for v in r)


def local_moment():
    # Tight frames in R^2. All entries are scaled by 65.
    for b in (1,2,3,4):
        n = 2*b
        U = [(3,4),(-4,3)]*b
        V = [(5,12),(12,5),(-5,12),(12,-5),(13,0),(0,-13),(13,0),(13,0)][:n]
        check(mm(tr(U),U) == [[25*b,0],[0,25*b]])
        M = mm(U,tr(V))
        X = [[abs(x) for x in row] for row in M]
        check(min(map(min,X))>0 and frob2(X)*2 == n*n*65**2)
        S = [[1 if x>0 else -1 for x in row] for row in M]
        P,W = M,X
        for j in range(1,7):
            check(frob2(P)*2**(2*j-1) >= (n*65)**(2*j))
            check(frob2(P) <= frob2(W))
            P = mm(P,tr(M) if j%2 else M)
            W = mm(W,tr(X) if j%2 else X)
        # For every support pair optimize signs exactly by enumerating
        # column signs and optimizing the rows independently.
        supports = list(subsets(range(n),range(1,n+1)))
        for J in supports:
            sums = [[abs(sum(row[j]*s for j,s in zip(J,sign))) for row in S]
                    for sign in product((-1,1),repeat=len(J))]
            for I in supports:
                D = max(sum(t[i] for i in I) for t in sums)
                mass = sum(X[i][j] for i in I for j in J)
                check(7*mass <= 11*65*D, 'local mass')
                check(3*D*D >= len(I)*len(J)*max(len(I),len(J)))
    print('tight frames, signed submatrices and paths through 12-cycles: OK')


def regular(S,N):
    n = len(S)
    D = [[S[i%n][j%n]*(1 if (i<n)==(j<n) else -1)
          for j in range(2*n)] for i in range(2*n)]
    def join(A,B,C):
        return [a+b for a,b in zip(A,B)] + [b+c for b,c in zip(tr(B),C)]
    def border(A,v,d):
        return [row+[x] for row,x in zip(A,v)] + [v+[d]]
    b=2*n
    if N%4==3:
        R=border(D,[1]*n+[-1]*n,1)
        v=[-sum(r) for r in R]
        U=[r[:] for r in D]
        for j in range(n):
            U[j][j]=-1
            U[j+n][j+n]=1
            U[j][j+n]=U[j+n][j]=-1
        U=border(U,[1]*n+[-1]*n,-1)
        check(all(sum(r)==-1 for r in U))
        T=border(join(U,R,U),v+v,1)
        b+=1
    elif N%4==1:
        U=[r[:] for r in D]
        for j in range(n):
            U[j][j]=U[j+n][j+n]=U[j][j+n]=U[j+n][j]=1
        T=border(join(D,D,U),[1]*b+[-1]*b,1)
    else:
        T=join(D,D,D)
        if N%4==2:
            T=join(T,[[1,-1],[-1,1]]*(2*n),[[1,-1],[-1,1]])
    check(len(T)==N and T==tr(T))
    check(all(x in (-1,1) for row in T for x in row))
    check([row[b:b+n] for row in T[:n]] == S)
    check({sum(row) for row in T} == [{0},{1},{0},{-1}][N%4])


def regular_controls():
    f = Field(3)
    for n in range(1,17):
        if n<=8:
            P=f.pts()[1:n+1]
            S=[[1 if f.value(f.prod(x,y))!=1 else -1 for y in P] for x in P]
        else:
            S=[[1 if (i*j+3*(i+j))%7 else -1 for i in range(n)] for j in range(n)]
        for rem in range(4):
            regular(S,4*n+rem)
    for n in range(1,200):
        # Exact binary-to-trit block lengths and nonzero padding.
        b=max(1,n.bit_length()-1)
        count=1
        for j in range(0,n,b):
            a=min(n-j,b)
            t=0
            while 3**t < 2**a:
                t+=1
            check(3**(t-1)<2**a<=3**t)
            count+=t
        m=1
        while 2*m<count:
            m+=2
        check(3**(2*m)>2**n and 0 <= 2*m-count < 4)
    print('64 symmetric regular extensions and binary label lengths: OK')


def isotropic():
    for p in (3,5,7,11,13,19,23,31,43):
        t=isqrt(p)
        e=next((a,b,1) for a,b in product(range(p),repeat=2) if (a*a+b*b+1)%p==0)
        v=(e[1],-e[0],0)
        def dot(x,y):
            return sum(i*j for i,j in zip(x,y))%p
        check(dot(e,e)==dot(e,v)==0 and dot(v,v)!=0)
        lift=[]
        for a,b in product(range(p),range(t)):
            x=tuple((a*u+b*w)%p for u,w in zip(e,v))
            lift.append(x+(dot(x,x),))
        check(len(set(lift))==p*t)
        counts=Counter(tuple((u+w)%p for u,w in zip(x,y)) for x,y in product(lift,repeat=2))
        check(histnorm(counts)==p**3*(2*t*t-t))
    print('isotropic-plane energy p^3 (2t^2-t): 9 primes')


def main():
    exponents()
    graph_controls()
    test_fields()
    regular_controls()
    isotropic()
    local_moment()
    print('PASS: finite controls and exact loss arithmetic only.')


if __name__ == '__main__':
    main()
