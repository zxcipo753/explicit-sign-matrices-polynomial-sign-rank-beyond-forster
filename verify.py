#!/usr/bin/env python3
"""Elliptic cone sign matrices: entry algorithms and exact finite checks.

With no arguments run the regressions. --entry N i j is the uniform
bit-polynomial construction. --search N i j uses the single-prime search.
--field p nu i j uses the supplied prime and nonsquare without testing them.
All indices start at zero. The checks are also active under python -O.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
from random import Random


def check(ok, context):
    if not ok:
        raise ArithmeticError(str(context))


def sign_interval(p, x):
    return 1 if 2 * (x % p) < p else -1


def field_entry(p, nu, x, y):
    """The single-prime formula, also used as a residue rule on arbitrary candidate rows."""
    n = (p-1)*p*p
    check(0 <= x < n and 0 <= y < n, "field indices")
    a, z = divmod(x, p*p)
    b, w = divmod(y, p*p)
    u2, u1 = divmod(z, p)
    v2, v1 = divmod(w, p)
    q = (u1-v1)**2 - nu*(u2-v2)**2
    return sign_interval(p, (a+1)*(b+1)*q)


def is_prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def nonsquare_test(p, limit):
    for v in range(2, min(limit, p-1)+1):
        if pow(v, (p-1)//2, p) == p-1:
            return v
    return None


def search_parameters(n):
    check(n > 0, "positive order")
    lo, hi = 1, max(2, n)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 < n:
            lo = mid
        else:
            hi = mid
    p = hi+1
    while not is_prime(p):
        p += 1
    v = nonsquare_test(p, p-1)
    check(v is not None and p < 2*hi, "Bertrand and nonsquare")
    return p, v


def search_entry(n, i, j):
    check(0 <= i < n and 0 <= j < n, "search indices")
    return field_entry(*search_parameters(n), i, j)


def walsh(i, j):
    return 1 - 2*(bin(i & j).count("1") % 2)


def sizes(k, beta=F(21, 40)):
    P = 1 << k
    K = 1 << ((k*beta.numerator+beta.denominator-1)//beta.denominator)
    return P, K, (P//2)**3


def uniform_parameters(n, beta=F(21, 40)):
    check(n > 0, "positive order")
    chosen = None
    for k in range(5, n.bit_length()+6):
        P, K, m = sizes(k, beta)
        if K*m > n:
            break
        chosen = k, P, K, m
    return chosen


def uniform_entry(n, row, col, beta=F(21, 40)):
    check(0 <= row < n and 0 <= col < n, "uniform indices")
    params = uniform_parameters(n, beta)
    if params is None:
        return walsh(row, col)
    k, P, K, m = params
    i, x = divmod(row, m)
    j, y = divmod(col, m)
    if max(i, j) >= K:
        return 1
    p = P-1-i
    nu = 1 + x % (k.bit_length()**2)
    return walsh(i, j)*field_entry(p, nu, x, y)


def powers():
    half, quarter = F(1, 2), F(1, 4)
    # Generate the eight triples (mu,d,e) from the underlying estimates.
    energy = ((F(5, 2), 0), (F(3), -1))
    table = []
    for (alpha, x), (gamma, y) in product(energy, repeat=2):
        table.append((half+F(x+y, 8), half-alpha/8, half-gamma/8))
    for p, h, t in [(2, 0, 2), (2, 2, 0), (F(3, 2), 1, F(3, 2)),
                    (F(3, 2), F(3, 2), 1)]:
        table.append((p*quarter, half-h*quarter, half-t*quarter))
    expected = {
        F(0): "1/60 1/42 1/46 1/36 1/18 1/18 1/18 1/22",
        F(21, 40): "2/141 11/658 33/2162 10/423 19/846 19/846 11/282 3/94",
        F(3, 5): "1/72 1/63 1/69 5/216 1/54 1/54 1/27 1/33",
    }
    for beta, results in expected.items():
        out = []
        for mu, d, e in table:
            theta = min(quarter, half-d)
            a = d+theta
            weights = (half-a, a, half-e, e)
            check(min(weights) >= 0 and sum(weights) == 1, "Holder")
            D = 3-3*a-e-theta
            w = 2*(1-2*a)+(1-2*e)
            lam = (mu+beta*max(d, e))/(3+beta)
            gain = ((d+e)/2-lam)/D
            check(D-w == d+e and D > 0 and gain > 0, "rank powers")
            # Put these powers directly back into the undivided moment.
            L = half-gain
            check(3*L == lam+half*w+(theta+e)*L+a*3*L, "moment fixed point")
            check(lam-(half+3*gain)*d-(half+gain)*e == -(3-4*theta)*gain,
                  "two restriction sizes")
            if not beta and not out:
                check((1+w)/D == F(3, 2) and half+gain == F(31, 60),
                      "single-prime logarithm")
            out.append(gain)
        check(" ".join(map(str, out)) == results and min(out) == out[0], "table")
        print(f"gain array, beta={beta}    {results}")
    check(half+F(1, 96) == F(49, 96), "starting exponent")
    check(F(1, 60)-F(1, 61) == F(1, 3660), "search slack")
    check(F(2, 141)-F(1, 71) == F(1, 10011), "uniform slack")
    check(F(1, 61) > F(1, 71) > F(1, 73) > F(1, 96), "strict gains")
    for c in (F(1, 36), F(1, 14)):
        h, t = half+3*c, half+c
        if c == F(1, 36):
            check(quarter/3-(h+t)/8 == -2*c and F(1, 3) < t < h < F(2, 3),
                  "strip ceiling")
        else:
            check(-t/4 == -2*c, "diagonal ceiling")
    for _, d, e in table:
        if max(d, e) <= quarter:
            beta_power = min(4*d, 4*e)
            weights = (1-4*d, beta_power, max(0, 4*d-4*e))
            check(sum(weights) == 1 and min(weights) >= 0, "block Holder powers")
            check(4*e+weights[2] == 4*max(d, e), "block loss")
        else:
            check((d, e) in ((0, half), (half, 0)), "block endpoints")
    print("fixed points, losses, block powers and both obstruction scales   OK")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def gram4(rows):
    return sum(dot(x, y)**2 for x in rows for y in rows)


def subsets(n):
    for size in range(1, n+1):
        yield from combinations(range(n), size)


def frames():
    # Integer vectors, lengths 5 and 13. Both frames have six vectors.
    U = [(5, 0), (0, 5), (3, 4), (-4, 3), (4, 3), (-3, 4)]
    V = [(5, 12), (12, -5), (5, -12), (12, 5), (-5, -12), (5, 12)]
    n = len(U)
    scale, L = 65, 3
    M = [[dot(u, v) for v in V] for u in U]
    X = [[abs(z) for z in row] for row in M]
    check(all(z for row in X for z in row), "strict signs")
    check(all(dot(z, z) == L*scale**2 for z in zip(*X)), "tight column mass")
    check(n*L**3*scale**4 <= gram4(M) <= gram4(X), "cycle sandwich")
    Y = [[dot(x, y) for y in X] for x in X]
    check(sum(dot(y, [dot(r, x) for r in X]) for y, x in zip(Y, X)) == gram4(X),
          "cycle weighted identity")
    count = 0
    for H, T in product(subsets(n), repeat=2):
        D = [[1 if M[i][j] > 0 else -1 for j in T] for i in H]
        h, t = len(H), len(T)
        total = sum(X[i][j] for i in H for j in T)
        sq = sum(X[i][j]**2 for i in H for j in T)
        check(total**4 <= gram4(D)*h*t*sq*scale**2, "local nuclear pairing")
        check(sq <= min(h, L)*t*scale**2, "local mass")
        count += 1
    print(f"{count} rational frame restrictions and weighted cycle   OK")


def add(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y))


def sub(x, y, p):
    return tuple((a-b) % p for a, b in zip(x, y))


def mul(c, x, p):
    return tuple((a*c) % p for a in x)


def norm(z, p, nu):
    return (z[0]**2-nu*z[1]**2) % p


def cone(x, p, nu):
    return (x[0]*x[3]-x[1]**2+nu*x[2]**2) % p


def pair(x, y, p, nu):
    return (x[0]*y[3]+x[3]*y[0]-2*x[1]*y[1]+2*nu*x[2]*y[2]) % p


def labels(p, nu):
    return [mul(a, (1, i, j, norm((i, j), p, nu)), p)
            for a in range(1, p) for j in range(p) for i in range(p)]


def ray(x, p):
    return mul(pow(next(z for z in x if z), -1, p), x, p)


def pin(x, y, p, nu):
    a = x[0]
    u, v = ray(x, p)[1:3]
    b, z, w, t = y
    return ((t-2*(z*u-nu*w*v)+b*norm((u, v), p, nu))*a % p,
            (z-b*u) % p, (w-b*v) % p, b*pow(a, -1, p) % p)


def project(y, p, nu):
    v = ray(y, p)[1:3]
    return (*v, (norm(v, p, nu)-pow(y[0], -1, p)) % p)


def pin_tests(p, nu, A, rng):
    zero = (0,)*4
    full = A+[(0, 0, 0, t) for t in range(1, p)]
    check(len(set(A)) == (p-1)*p*p and all(not cone(x, p, nu) for x in full),
          "cone labels")
    for x, y in product(full, repeat=2):
        check((pair(x, y, p, nu) == 0) == (ray(x, p) == ray(y, p)), "rays")
    samples = 0
    for x in A if p == 3 else rng.sample(A, 4):
        check(pin(x, x, p, nu) == (0, 0, 0, 1), "pin image")
        projected = {}
        for y in full:
            b = pin(x, y, p, nu)
            check(not cone(b, p, nu), "isometry cone")
            if not b[0]:
                check(ray(x, p) == ray(y, p), "excluded ray")
                continue
            z = project(b, p, nu)
            check(z not in projected.values(), "injective pin map")
            projected[y] = z
            check(sub(b, (0, 0, 0, 1), p) == mul(b[0], (1, *z), p), "pin plane")
        for y, z in product(projected, repeat=2):
            a, b, c = projected[y]
            d, e, f = projected[z]
            inc = (c+f-2*(a*d-nu*b*e)) % p
            val = cone(sub(add(y, z, p), x, p), p, nu)
            check(val == inc*pin(x, y, p, nu)[0]*pin(x, z, p, nu)[0] % p,
                  "pinned incidence")
            samples += 1
        check(pin(x, zero, p, nu) == zero, "linear map")
    return samples


def affine_planes_3():
    # Exhaust all affine 2-planes of the 4-space over F_3, including those
    # passing through zero, and test the two exceptional counts for plane sections.
    p, nu = 3, 2
    zero = (0,)*4
    space = list(product(range(p), repeat=4))
    full = [x for x in space if any(x) and cone(x, p, nu) == 0]
    rays = sorted({ray(x, p) for x in space if any(x)})
    directions = set()
    for u, v in combinations(rays, 2):
        directions.add(frozenset(add(mul(a, u, p), mul(b, v, p), p)
                                 for a, b in product(range(p), repeat=2)))
    check(len(directions) == 130, "Grassmann count")
    planes, rich, exc_a, exc_b = 0, 0, 0, 0
    for U in directions:
        perp = {v for v in space if all(not pair(v, u, p, nu) for u in U)}
        check(len(perp) == 9 and U != perp, "no isotropic plane")
        unused = set(space)
        while unused:
            base = min(unused)
            pi = {add(base, u, p) for u in U}
            unused -= pi
            pts = pi.intersection(full)
            planes += 1
            check(len(pts) <= 2*p, "plane size")
            if zero in pi or len(pts) <= 2:
                continue
            rich += 1
            c1, c2 = Counter(), Counter()
            for x, w in product(full, repeat=2):
                D = add(x, w, p)
                val = cone(D, p, nu)
                if not val:
                    continue
                count = sum(pair(D, z, p, nu) == val for z in pts)
                exception = D in perp and pair(D, base, p, nu) == val
                check(count == len(pts) if exception else count <= 2, "plane cut")
                if exception:
                    if x not in pi:
                        c1[x] += 1
                    else:
                        c2[w] += 1
            check(max(c1.values(), default=0) <= 2, "outside exception")
            check(max(c2.values(), default=0) <= 2, "inside exception")
            exc_a += sum(c1.values())
            exc_b += sum(c2.values())
    check(planes == 1170 and min(rich, exc_a, exc_b) > 0, "coverage")
    print(f"{planes} affine planes over F_3, {rich} rich off-origin sections,"
          f" {exc_a}+{exc_b} exceptional pairs   OK")


def difference_hist(A, p):
    return Counter(sub(x, y, p) for x, y in product(A, repeat=2))


def ray_test(A, C, p, nu):
    h, t = len(A), len(C)
    active = Counter(ray(x, p) for x in A)
    levels = {v: Counter(pair(v, y, p, nu) for y in C) for v in active}
    W = sum(a*sum(z*z for z in levels[v].values()) for v, a in active.items())
    check(W*W <= t*(p*t*W+2*p*h*h*t*t), "ray second moment")
    check(max(W-p*t*t, 0)**2 <= 2*p*h*h*t**3, "ray consequence")
    # If f_j = sum_y exp(2pi i j [v,y]/p), then the sum of |f_j|^2
    # over all j is p times the sum of squared level sizes.
    expanded = 0
    for v, a in active.items():
        hist = Counter()
        for s, ss in product(levels[v], repeat=2):
            wt = levels[v][s]*levels[v][ss]
            for j in range(p):
                hist[j*(s-ss) % p] += wt
        check(len({hist[j] for j in range(1, p)}) == 1, "ray orthogonality")
        expanded += a*(hist[0]-hist[1])
    check(expanded == p*W, "ray Parseval")


def phase_check(A, C, p, nu):
    # Integer histograms before evaluating at ANY pth root of unity.
    exps = [[pair(x, y, p, nu) for y in C] for x in A]
    direct = Counter()
    for i, k in product(range(len(A)), repeat=2):
        diff = Counter((x-y) % p for x, y in zip(exps[i], exps[k]))
        for a, b in product(diff, repeat=2):
            direct[(a-b) % p] += diff[a]*diff[b]
    r, s = difference_hist(A, p), difference_hist(C, p)
    parts = defaultdict(Counter)
    for d, e in product(r, s):
        part = (cone(d, p, nu) == 0, cone(e, p, nu) == 0)
        parts[part][pair(d, e, p, nu)] += r[d]*s[e]
    total = sum(parts.values(), Counter())
    check(total == direct, "exact Fourier fourth trace")
    both = parts[True, True]
    check(sum(both.values()) <= p*p*len(A)*len(C), "isotropic intersection")
    check(sum(total.values()) == (len(A)*len(C))**2, "fourth-power mass")
    ray_test(A, C, p, nu)
    ray_test(C, A, p, nu)
    # Sum of squared magnitudes over the p-1 nontrivial frequencies,
    # computed by orthogonality, and compared to the squared Fourier bound.
    hist = parts[False, False]
    mass_sq = p*sum(v*v for v in hist.values())-sum(hist.values())**2
    e1 = sum(v*v for d, v in r.items() if cone(d, p, nu))
    e2 = sum(v*v for d, v in s.items() if cone(d, p, nu))
    check(0 <= mass_sq <= (p-1)*p**4*e1*e2, "off-ray Fourier norm")


def gauss_checks():
    checks = 0
    for p in (3, 5, 7, 11, 13, 17):
        nu = nonsquare_test(p, p-1)
        plane = list(product(range(p), repeat=2))
        for c in range(1, p):
            check(sum(sign_interval(p, c*norm(z, p, nu)) for z in plane) == 1,
                  "frequency zero")
            for x, y in plane:
                shifted = -norm((x, y), p, nu)*pow(4*c, -1, p) % p
                counts = Counter((c*norm((i, j), p, nu)-x*i+nu*y*j) % p
                                 for i, j in plane)
                check(all(counts[r] == p+1-p*(r == shifted) for r in range(p)),
                      "exact Gauss identity")
                checks += 1
    print(f"{checks} complete Gauss histograms, including zero-frequency tests   OK")


def cone_checks(rng):
    projections, phases, strips, entries = 0, 0, 0, 0
    for p in (3, 5, 7):
        nu = nonsquare_test(p, p-1)
        L = labels(p, nu)
        projections += pin_tests(p, nu, L, rng)
        for i, x in enumerate(L):
            vals = [field_entry(p, nu, i, j) for j in range(len(L))]
            check(sum(vals) == p-1, "full matrix row sum")
            check(vals == [sign_interval(p, pair(x, y, p, nu)) for y in L],
                  "label ordering")
            entries += len(L)
        for _ in range(15):
            A = rng.sample(L, rng.randint(1, min(15, len(L))))
            C = rng.sample(L, rng.randint(1, min(17, len(L))))
            phase_check(A, C, p, nu)
            phases += 1
        A = [x for x in L if ray(x, p)[1:] == (0, 0, 0)]
        h = len(A)
        r = difference_hist(A, p)
        check(all(not cone(d, p, nu) for d in r), "isotropic only")
        check(sum(i*i for i in r.values()) == h*h+h*(h-1)**2, "ray energy")
        phase_check(A, rng.sample(L, min(len(L), 3*p)), p, nu)
        phases += 1
    for p in (5, 7, 11, 13, 17, 19):
        for n in sorted({2*p, 2*p+1, (p-1)*p//2, (p-1)*p}):
            A = [mul(a, (1, u, 0, u*u), p) for a in range(1, p)
                 for u in range(p)][:n]
            r = difference_hist(A, p)
            nu = nonsquare_test(p, p-1)
            good = [c for d, c in r.items() if cone(d, p, nu)]
            check(len(r) <= 4*n*p and sum(good)*2 >= n*n, "strip support")
            check(16*p*sum(x*x for x in good) >= n**3, "strip obstruction")
            strips += 1
    print(f"{entries} field entries, {projections} pinned incidences,"
          f" {phases} trace decompositions and {strips} strips   OK")


def weighted_gram_square(mat, H, cs):
    return sum(sum(mat[x][y]*mat[z][y]*abs(c) for y, c in enumerate(cs))**2
               for x in H for z in H)


def fourth_root_upper(x, scale=10**9):
    """Rational upper bound to x^(1/4), with directed integer rounding."""
    q = x*scale**4
    k = isqrt(isqrt(q.numerator//q.denominator))
    if k**4 < q:
        k += 1
    check((k == 0 or (k-1)**4 < q) and k**4 >= q, "root enclosure")
    return F(k, scale)


def weighted_blocks(K, active, rows, J, total, Bs, Ps):
    h, t = sum(map(len, rows.values())), sum(map(len, J))
    u = {i: len(rows[i])+F(h, K) for i in active}
    check(sum(u.values()) <= 2*h, "weight sum")
    check(sum(u[k]/u[i] for i, k in product(active, repeat=2)) <= 2*K*K,
          "weight reciprocal endpoint")
    check(total <= sum(u[k]*Ps[i, k]/u[i] for i, k in product(active, repeat=2)),
          "weighted Gram AM-GM")
    for k in active:
        check(sum(Bs[i, k] for i in active) <= K*t, "Walsh column budget")
        for D, E in [(3, 3), (3, 2), (2, 3), (2, 2), (4, 2), (2, 4)]:
            # D=16d, E=16e. Normalize the weighted sum by its full right side.
            upper = 0
            for i in active:
                q = ((u[i]/(2*h))**(4-D) * F(Bs[i, k], K*t)**E
                     / K**max(D-E, 0))
                upper += fourth_root_upper(q)
            check(upper <= 1, "weighted block Holder")


def walsh_checks(rng):
    cases = 0
    # Check the Gram calculation with unrelated inner blocks.
    for K in (1, 2, 4, 8, 16):
        W = [[walsh(i, j) for j in range(K)] for i in range(K)]
        for i, k in product(range(K), repeat=2):
            check(dot(W[i], W[k]) == K*(i == k), "Walsh Gram")
        for rep in range(18):
            m = 7
            active = sorted(rng.sample(range(K), rng.randint(1, K)))
            ps = (3, 5, 7, 11)
            mats, rows = {}, {}
            for i in active:
                p = ps[(i+rep) % len(ps)]
                nu = nonsquare_test(p, p-1)
                xs = rng.sample(range((p-1)*p*p), m)
                ys = rng.sample(range((p-1)*p*p), m)
                mats[i] = [[field_entry(p, nu, x, y) for y in ys] for x in xs]
                rows[i] = rng.sample(range(m), rng.randint(1, m))
            J = [rng.sample(range(K), rng.randint(1, K)) for _ in range(m)]
            direct = [[W[i][j]*mats[i][x][y] for y in range(m) for j in J[y]]
                      for i in active for x in rows[i]]
            grouped = 0
            Bs, Ps = {}, {}
            for i in active:
                coef = [[sum(W[i][j]*W[k][j] for j in J[y]) for y in range(m)]
                        for k in range(K)]
                for y in range(m):
                    check(sum(c[y]**2 for c in coef) == K*len(J[y]), "Walsh budget")
                for k in active:
                    cs = coef[k]
                    for x, z in product(rows[i], rows[k]):
                        grouped += sum(mats[i][x][y]*cs[y]*mats[k][z][y]
                                       for y in range(m))**2
                    Bs[i, k] = dot(cs, cs)
                    Ps[i, k] = weighted_gram_square(mats[i], rows[i], cs)
            weighted_blocks(K, active, rows, J, grouped, Bs, Ps)
            check(grouped == gram4(direct), "controlled block fourth norm")
            cases += 1
    print(f"{cases} Walsh block tests, Gram weights and Holder estimates   OK")


def algorithms(rng):
    for n in list(range(1, 101))+[1000, 10000, 99999, 10**6]:
        p, nu = search_parameters(n)
        check(p > 2 and n <= (p-1)*p*p and pow(nu, (p-1)//2, p) == p-1,
              "single-prime parameters")
        check(search_entry(n, 0, n-1) == search_entry(n, n-1, 0), "search entry")
    rows = 0
    good = 0
    counts = []
    for beta in (F(21, 40), F(3, 5)):
        for k in range(5, 19):
            P, K, m = sizes(k, beta)
            n = K*m
            check(uniform_parameters(n, beta) == (k, P, K, m), "uniform dimensions")
            check(uniform_entry(n+1, n, 0, beta) == 1, "padding")
            check(sizes(k+1, beta)[1]*sizes(k+1, beta)[2] <= 16*n, "spacing")
            total = 0
            for i in range(K):
                p = P-1-i
                check(p >= 3*P//4 and (p-1)*p*p >= m, "label capacity")
                j, y = rng.randrange(K), rng.randrange(m)
                if is_prime(p):
                    nu = nonsquare_test(p, k.bit_length()**2)
                    if nu is not None:
                        total += 1
                        check(pow(nu, (p-1)//2, p) == p-1, "good row")
                        for a in (0, m//(k.bit_length()**2)-1):
                            x = (nu-1)+a*k.bit_length()**2
                            check(0 <= x < m, "selected rows")
                            check(uniform_entry(n, i*m+x, j*m+y, beta)
                                  == walsh(i, j)*field_entry(p, nu, x, y),
                                  "minor with fixed nonsquare")
                x = rng.randrange(m)
                z = uniform_entry(n, m*i+x, m*j+y, beta)
                # Independent integer formula including composite moduli.
                nu = 1+x % (k.bit_length()**2)
                a = 1+x//(p*p)
                b = 1+y//(p*p)
                delta = ((x % p)-(y % p))**2-nu*((x//p) % p-(y//p) % p)**2
                target = 1 if (a*b*delta) % p <= (p-1)//2 else -1
                check(z == walsh(i, j)*target and abs(z) == 1, "uniform example")
                rows += 1
            good += total
            if beta == F(21, 40):
                counts.append(total)
        check(uniform_entry(1, 0, 0, beta) == 1, "unit order")
        P, K, m = sizes(127, beta)
        check(uniform_entry(K*m, 2, m+53, beta) == field_entry(P-1, 3, 2, 53),
              "large modular entry")
        huge = 1 << 1024
        k, P, K, m = uniform_parameters(huge, beta)
        check(uniform_entry(huge, m+2, m+53, beta) == -field_entry(P-2, 3, 2, 53),
              "1025-bit input")
    print(f"{rows} candidate blocks with {good} good blocks, plus 1025-bit orders   OK")
    print("good counts at beta=21/40, k from 5 to 18    " + " ".join(map(str, counts)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--entry", nargs=3, type=int, metavar=("N", "ROW", "COL"))
    group.add_argument("--search", nargs=3, type=int, metavar=("N", "ROW", "COL"))
    group.add_argument("--field", nargs=4, type=int, metavar=("P", "NU", "ROW", "COL"))
    args = parser.parse_args()
    for arg, fn in ((args.entry, uniform_entry), (args.search, search_entry),
                    (args.field, field_entry)):
        if arg is not None:
            print(fn(*arg))
            return
    rng = Random(129)
    powers()
    frames()
    affine_planes_3()
    gauss_checks()
    cone_checks(rng)
    walsh_checks(rng)
    algorithms(rng)
    print("All finite checks passed. Asymptotic theorems are not tested by enumeration.")


if __name__ == "__main__":
    main()
