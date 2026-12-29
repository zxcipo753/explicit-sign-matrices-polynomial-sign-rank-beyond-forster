#!/usr/bin/env python3
"""Hereditary sign-rank and rigidity. Exact checks and entry algorithms.

No arguments run all finite checks. Indices start at zero. The field table
uses the shifted interval in --cone and --filled and the unshifted rule in
--entry, --search and --field. The Walsh query is --entry (alias --uniform).
Use --table N for all shifted cone signs at order N.
The tests use integer and rational arithmetic and fixed reproducible samples.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, isqrt
from random import Random
from typing import NamedTuple


def check(ok, context="check failed"):
    if not ok:
        raise ArithmeticError(str(context))


def sign_interval(p, x):
    return 1 if 2 * (x % p) < p else -1


def field_entry(p, nu, x, y):
    """The single-prime formula, also used as a residue rule on arbitrary candidate rows."""
    n = (p - 1) * p * p
    check(0 <= x < n and 0 <= y < n, "field indices")
    a, z = divmod(x, p * p)
    b, w = divmod(y, p * p)
    u2, u1 = divmod(z, p)
    v2, v1 = divmod(w, p)
    q = (u1 - v1) ** 2 - nu * (u2 - v2) ** 2
    return sign_interval(p, (a + 1) * (b + 1) * q)


def is_prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def nonsquare_test(p, limit):
    for v in range(2, min(limit, p - 1) + 1):
        if pow(v, (p - 1) // 2, p) == p - 1:
            return v
    return None


def search_parameters(n):
    check(n > 0, "positive order")
    lo, hi = 1, max(2, n)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 < n:
            lo = mid
        else:
            hi = mid
    p = hi + 1
    while not is_prime(p):
        p += 1
    v = nonsquare_test(p, p - 1)
    check(v is not None and p < 2 * hi, "Bertrand and nonsquare")
    return p, v


def search_entry(n, i, j):
    check(0 <= i < n and 0 <= j < n, "search indices")
    return field_entry(*search_parameters(n), i, j)


def walsh(i, j):
    return 1 - 2 * (bin(i & j).count("1") % 2)


def sizes(k, beta=F(21, 40)):
    P = 1 << k
    K = 1 << ((k * beta.numerator + beta.denominator - 1) // beta.denominator)
    return P, K, (P // 2) ** 3


def uniform_parameters(n, beta=F(21, 40)):
    check(n > 0, "positive order")
    chosen = None
    for k in range(5, n.bit_length() + 6):
        P, K, m = sizes(k, beta)
        if K * m > n:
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
    p = P - 1 - i
    nu = 1 + x % (k.bit_length() ** 2)
    return walsh(i, j) * field_entry(p, nu, x, y)


# Fourth moments and the Walsh construction


def powers():
    half, quarter = F(1, 2), F(1, 4)
    # Generate the eight triples (mu,d,e) from the underlying estimates.
    energy = ((F(5, 2), 0), (F(3), -1))
    table = []
    for (alpha, x), (gamma, y) in product(energy, repeat=2):
        table.append((half + F(x + y, 8), half - alpha / 8, half - gamma / 8))
    for p, h, t in [(2, 0, 2), (2, 2, 0), (F(3, 2), 1, F(3, 2)), (F(3, 2), F(3, 2), 1)]:
        table.append((p * quarter, half - h * quarter, half - t * quarter))
    expected = {
        F(0): "1/60 1/42 1/46 1/36 1/18 1/18 1/18 1/22",
        F(21, 40): "2/141 11/658 33/2162 10/423 19/846 19/846 11/282 3/94",
        F(3, 5): "1/72 1/63 1/69 5/216 1/54 1/54 1/27 1/33",
    }
    for beta, results in expected.items():
        out = []
        for mu, d, e in table:
            theta = min(quarter, half - d)
            a = d + theta
            weights = (half - a, a, half - e, e)
            check(min(weights) >= 0 and sum(weights) == 1, "Holder")
            D = 3 - 3 * a - e - theta
            w = 2 * (1 - 2 * a) + (1 - 2 * e)
            lam = (mu + beta * max(d, e)) / (3 + beta)
            gain = ((d + e) / 2 - lam) / D
            check(D - w == d + e and D > 0 and gain > 0, "rank powers")
            # Put these powers directly back into the undivided moment.
            L = half - gain
            check(3 * L == lam + half * w + (theta + e) * L + a * 3 * L, "moment fixed point")
            check(
                lam - (half + 3 * gain) * d - (half + gain) * e == -(3 - 4 * theta) * gain,
                "two restriction sizes",
            )
            if not beta and not out:
                check(
                    (1 + w) / D == F(3, 2) and half + gain == F(31, 60),
                    "single-prime logarithm",
                )
            out.append(gain)
        check(" ".join(map(str, out)) == results and min(out) == out[0], "table")
        print(f"one-moment gains, short-interval exponent={beta}    {results}")
    check(F(1, 73) < F(1, 72) < F(2, 141) < F("0.017813"), "Walsh gains")
    for c in (F(1, 36), F(1, 14)):
        h, t = half + 3 * c, half + c
        if c == F(1, 36):
            check(
                quarter / 3 - (h + t) / 8 == -2 * c and F(1, 3) < t < h < F(2, 3),
                "strip ceiling",
            )
        else:
            check(-t / 4 == -2 * c, "diagonal ceiling")
    for _, d, e in table:
        if max(d, e) <= quarter:
            beta_power = min(4 * d, 4 * e)
            weights = (1 - 4 * d, beta_power, max(0, 4 * d - 4 * e))
            check(sum(weights) == 1 and min(weights) >= 0, "block Holder powers")
            check(4 * e + weights[2] == 4 * max(d, e), "block loss")
        else:
            check((d, e) in ((0, half), (half, 0)), "block endpoints")
    print("fixed points, losses, block powers and both obstruction scales   OK")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def gram4(rows):
    return sum(dot(x, y) ** 2 for x in rows for y in rows)


def subsets(n):
    for size in range(1, n + 1):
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
    check(all(dot(z, z) == L * scale**2 for z in zip(*X)), "tight column mass")
    check(n * L**3 * scale**4 <= gram4(M) <= gram4(X), "cycle sandwich")
    Y = [[dot(x, y) for y in X] for x in X]
    check(
        sum(dot(y, [dot(r, x) for r in X]) for y, x in zip(Y, X)) == gram4(X),
        "cycle weighted identity",
    )
    count = 0
    for H, T in product(subsets(n), repeat=2):
        D = [[1 if M[i][j] > 0 else -1 for j in T] for i in H]
        h, t = len(H), len(T)
        total = sum(X[i][j] for i in H for j in T)
        sq = sum(X[i][j] ** 2 for i in H for j in T)
        check(total**4 <= gram4(D) * h * t * sq * scale**2, "local nuclear pairing")
        check(sq <= min(h, L) * t * scale**2, "local mass")
        count += 1
    print(f"{count} rational frame restrictions and weighted cycle   OK")


def add(x, y, p):
    return tuple((a + b) % p for a, b in zip(x, y))


def sub(x, y, p):
    return tuple((a - b) % p for a, b in zip(x, y))


def mul(c, x, p):
    return tuple((a * c) % p for a in x)


def norm(z, p, nu):
    return (z[0] ** 2 - nu * z[1] ** 2) % p


def cone(x, p, nu):
    return (x[0] * x[3] - x[1] ** 2 + nu * x[2] ** 2) % p


def pair(x, y, p, nu):
    return (x[0] * y[3] + x[3] * y[0] - 2 * x[1] * y[1] + 2 * nu * x[2] * y[2]) % p


def labels(p, nu):
    return [
        mul(a, (1, i, j, norm((i, j), p, nu)), p)
        for a in range(1, p)
        for j in range(p)
        for i in range(p)
    ]


def ray(x, p):
    return mul(pow(next(z for z in x if z), -1, p), x, p)


def pin(x, y, p, nu):
    a = x[0]
    u, v = ray(x, p)[1:3]
    b, z, w, t = y
    return (
        (t - 2 * (z * u - nu * w * v) + b * norm((u, v), p, nu)) * a % p,
        (z - b * u) % p,
        (w - b * v) % p,
        b * pow(a, -1, p) % p,
    )


def project(y, p, nu):
    v = ray(y, p)[1:3]
    return (*v, (norm(v, p, nu) - pow(y[0], -1, p)) % p)


def pin_tests(p, nu, A, rng):
    zero = (0,) * 4
    full = A + [(0, 0, 0, t) for t in range(1, p)]
    check(len(set(A)) == (p - 1) * p * p and all(not cone(x, p, nu) for x in full), "cone labels")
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
            inc = (c + f - 2 * (a * d - nu * b * e)) % p
            val = cone(sub(add(y, z, p), x, p), p, nu)
            check(val == inc * pin(x, y, p, nu)[0] * pin(x, z, p, nu)[0] % p, "pinned incidence")
            samples += 1
        check(pin(x, zero, p, nu) == zero, "linear map")
    return samples


def affine_planes_3():
    # Exhaust all affine 2-planes of the 4-space over F_3, including those
    # passing through zero, and test the two exceptional counts for plane sections.
    p, nu = 3, 2
    zero = (0,) * 4
    space = list(product(range(p), repeat=4))
    full = [x for x in space if any(x) and cone(x, p, nu) == 0]
    rays = sorted({ray(x, p) for x in space if any(x)})
    directions = set()
    for u, v in combinations(rays, 2):
        directions.add(
            frozenset(add(mul(a, u, p), mul(b, v, p), p) for a, b in product(range(p), repeat=2))
        )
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
            check(len(pts) <= 2 * p, "plane size")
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
    print(
        f"{planes} affine planes over F_3, {rich} rich off-origin sections,"
        f" {exc_a}+{exc_b} exceptional pairs   OK"
    )


def difference_hist(A, p):
    return Counter(sub(x, y, p) for x, y in product(A, repeat=2))


def ray_test(A, C, p, nu):
    h, t = len(A), len(C)
    active = Counter(ray(x, p) for x in A)
    levels = {v: Counter(pair(v, y, p, nu) for y in C) for v in active}
    W = sum(a * sum(z * z for z in levels[v].values()) for v, a in active.items())
    check(W * W <= t * (p * t * W + 2 * p * h * h * t * t), "ray second moment")
    check(max(W - p * t * t, 0) ** 2 <= 2 * p * h * h * t**3, "ray consequence")
    # If f_j = sum_y exp(2pi i j [v,y]/p), then the sum of |f_j|^2
    # over all j is p times the sum of squared level sizes.
    ray_count = 0
    for v, a in active.items():
        hist = Counter()
        for s, ss in product(levels[v], repeat=2):
            wt = levels[v][s] * levels[v][ss]
            for j in range(p):
                hist[j * (s - ss) % p] += wt
        check(len({hist[j] for j in range(1, p)}) == 1, "ray orthogonality")
        ray_count += a * (hist[0] - hist[1])
    check(ray_count == p * W, "ray Parseval")


def phase_check(A, C, p, nu):
    # Integer histograms before evaluating at ANY pth root of unity.
    exps = [[pair(x, y, p, nu) for y in C] for x in A]
    direct = Counter()
    for i, k in product(range(len(A)), repeat=2):
        diff = Counter((x - y) % p for x, y in zip(exps[i], exps[k]))
        for a, b in product(diff, repeat=2):
            direct[(a - b) % p] += diff[a] * diff[b]
    r, s = difference_hist(A, p), difference_hist(C, p)
    parts = defaultdict(Counter)
    for d, e in product(r, s):
        part = (cone(d, p, nu) == 0, cone(e, p, nu) == 0)
        parts[part][pair(d, e, p, nu)] += r[d] * s[e]
    total = sum(parts.values(), Counter())
    check(total == direct, "exact Fourier fourth trace")
    both = parts[True, True]
    check(sum(both.values()) <= p * p * len(A) * len(C), "isotropic intersection")
    check(sum(total.values()) == (len(A) * len(C)) ** 2, "fourth-power mass")
    ray_test(A, C, p, nu)
    ray_test(C, A, p, nu)
    # Sum of squared magnitudes over the p-1 nontrivial frequencies,
    # computed by orthogonality, and compared to the squared Fourier bound.
    hist = parts[False, False]
    mass_sq = p * sum(v * v for v in hist.values()) - sum(hist.values()) ** 2
    e1 = sum(v * v for d, v in r.items() if cone(d, p, nu))
    e2 = sum(v * v for d, v in s.items() if cone(d, p, nu))
    check(0 <= mass_sq <= (p - 1) * p**4 * e1 * e2, "off-ray Fourier norm")


def gauss_checks():
    checks = 0
    for p in (3, 5, 7, 11, 13, 17):
        nu = nonsquare_test(p, p - 1)
        plane = list(product(range(p), repeat=2))
        for c in range(1, p):
            check(sum(sign_interval(p, c * norm(z, p, nu)) for z in plane) == 1, "frequency zero")
            for x, y in plane:
                shifted = -norm((x, y), p, nu) * pow(4 * c, -1, p) % p
                counts = Counter(
                    (c * norm((i, j), p, nu) - x * i + nu * y * j) % p for i, j in plane
                )
                check(
                    all(counts[r] == p + 1 - p * (r == shifted) for r in range(p)),
                    "exact Gauss identity",
                )
                checks += 1
    print(f"{checks} complete Gauss histograms, including zero-frequency tests   OK")


def cone_checks(rng):
    projections, phases, strips, entries = 0, 0, 0, 0
    for p in (3, 5, 7):
        nu = nonsquare_test(p, p - 1)
        L = labels(p, nu)
        projections += pin_tests(p, nu, L, rng)
        for i, x in enumerate(L):
            vals = [field_entry(p, nu, i, j) for j in range(len(L))]
            check(sum(vals) == p - 1, "full matrix row sum")
            check(vals == [sign_interval(p, pair(x, y, p, nu)) for y in L], "label ordering")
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
        check(sum(i * i for i in r.values()) == h * h + h * (h - 1) ** 2, "ray energy")
        phase_check(A, rng.sample(L, min(len(L), 3 * p)), p, nu)
        phases += 1
    for p in (5, 7, 11, 13, 17, 19):
        for n in sorted({2 * p, 2 * p + 1, (p - 1) * p // 2, (p - 1) * p}):
            A = [mul(a, (1, u, 0, u * u), p) for a in range(1, p) for u in range(p)][:n]
            r = difference_hist(A, p)
            nu = nonsquare_test(p, p - 1)
            good = [c for d, c in r.items() if cone(d, p, nu)]
            check(len(r) <= 4 * n * p and sum(good) * 2 >= n * n, "strip support")
            check(16 * p * sum(x * x for x in good) >= n**3, "strip obstruction")
            strips += 1
    print(
        f"{entries} field entries, {projections} pinned incidences,"
        f" {phases} trace decompositions and {strips} strips   OK"
    )


def weighted_gram_square(mat, H, cs):
    return sum(
        sum(mat[x][y] * mat[z][y] * abs(c) for y, c in enumerate(cs)) ** 2 for x in H for z in H
    )


def fourth_root_upper(x, scale=10**9):
    """Rational upper bound to x^(1/4), with directed integer rounding."""
    q = x * scale**4
    k = isqrt(isqrt(q.numerator // q.denominator))
    if k**4 < q:
        k += 1
    check((k == 0 or (k - 1) ** 4 < q) and k**4 >= q, "root enclosure")
    return F(k, scale)


def weighted_blocks(K, active, rows, J, total, Bs, Ps):
    h, t = sum(map(len, rows.values())), sum(map(len, J))
    u = {i: len(rows[i]) + F(h, K) for i in active}
    check(sum(u.values()) <= 2 * h, "weight sum")
    check(
        sum(u[k] / u[i] for i, k in product(active, repeat=2)) <= 2 * K * K,
        "weight reciprocal endpoint",
    )
    check(
        total <= sum(u[k] * Ps[i, k] / u[i] for i, k in product(active, repeat=2)),
        "weighted Gram AM-GM",
    )
    for k in active:
        check(sum(Bs[i, k] for i in active) <= K * t, "Walsh column budget")
        for D, E in [(3, 3), (3, 2), (2, 3), (2, 2), (4, 2), (2, 4)]:
            # D=16d, E=16e. Normalize the weighted sum by its full right side.
            upper = 0
            for i in active:
                q = (u[i] / (2 * h)) ** (4 - D) * F(Bs[i, k], K * t) ** E / K ** max(D - E, 0)
                upper += fourth_root_upper(q)
            check(upper <= 1, "weighted block Holder")


def walsh_checks(rng):
    cases = 0
    # Check the Gram calculation with unrelated inner blocks.
    for K in (1, 2, 4, 8, 16):
        W = [[walsh(i, j) for j in range(K)] for i in range(K)]
        for i, k in product(range(K), repeat=2):
            check(dot(W[i], W[k]) == K * (i == k), "Walsh Gram")
        for rep in range(18):
            m = 7
            active = sorted(rng.sample(range(K), rng.randint(1, K)))
            ps = (3, 5, 7, 11)
            mats, rows = {}, {}
            for i in active:
                p = ps[(i + rep) % len(ps)]
                nu = nonsquare_test(p, p - 1)
                xs = rng.sample(range((p - 1) * p * p), m)
                ys = rng.sample(range((p - 1) * p * p), m)
                mats[i] = [[field_entry(p, nu, x, y) for y in ys] for x in xs]
                rows[i] = rng.sample(range(m), rng.randint(1, m))
            J = [rng.sample(range(K), rng.randint(1, K)) for _ in range(m)]
            direct = [
                [W[i][j] * mats[i][x][y] for y in range(m) for j in J[y]]
                for i in active
                for x in rows[i]
            ]
            grouped = 0
            Bs, Ps = {}, {}
            for i in active:
                coef = [[sum(W[i][j] * W[k][j] for j in J[y]) for y in range(m)] for k in range(K)]
                for y in range(m):
                    check(sum(c[y] ** 2 for c in coef) == K * len(J[y]), "Walsh budget")
                for k in active:
                    cs = coef[k]
                    for x, z in product(rows[i], rows[k]):
                        grouped += sum(mats[i][x][y] * cs[y] * mats[k][z][y] for y in range(m)) ** 2
                    Bs[i, k] = dot(cs, cs)
                    Ps[i, k] = weighted_gram_square(mats[i], rows[i], cs)
            weighted_blocks(K, active, rows, J, grouped, Bs, Ps)
            check(grouped == gram4(direct), "controlled block fourth norm")
            cases += 1
    print(f"{cases} Walsh block tests, Gram weights and Holder estimates   OK")


def algorithms(rng):
    for n in list(range(1, 101)) + [1000, 10000, 99999, 10**6]:
        p, nu = search_parameters(n)
        check(
            p > 2 and n <= (p - 1) * p * p and pow(nu, (p - 1) // 2, p) == p - 1,
            "single-prime parameters",
        )
        check(search_entry(n, 0, n - 1) == search_entry(n, n - 1, 0), "search entry")
    rows = 0
    good = 0
    counts = []
    for beta in (F(21, 40), F(3, 5)):
        for k in range(5, 19):
            P, K, m = sizes(k, beta)
            n = K * m
            check(uniform_parameters(n, beta) == (k, P, K, m), "uniform dimensions")
            check(uniform_entry(n + 1, n, 0, beta) == 1, "padding")
            check(sizes(k + 1, beta)[1] * sizes(k + 1, beta)[2] <= 16 * n, "spacing")
            total = 0
            for i in range(K):
                p = P - 1 - i
                check(p >= 3 * P // 4 and (p - 1) * p * p >= m, "label capacity")
                j, y = rng.randrange(K), rng.randrange(m)
                if is_prime(p):
                    nu = nonsquare_test(p, k.bit_length() ** 2)
                    if nu is not None:
                        total += 1
                        check(pow(nu, (p - 1) // 2, p) == p - 1, "good row")
                        for a in (0, m // (k.bit_length() ** 2) - 1):
                            x = (nu - 1) + a * k.bit_length() ** 2
                            check(0 <= x < m, "selected rows")
                            check(
                                uniform_entry(n, i * m + x, j * m + y, beta)
                                == walsh(i, j) * field_entry(p, nu, x, y),
                                "minor with fixed nonsquare",
                            )
                x = rng.randrange(m)
                z = uniform_entry(n, m * i + x, m * j + y, beta)
                # Independent integer formula including composite moduli.
                nu = 1 + x % (k.bit_length() ** 2)
                a = 1 + x // (p * p)
                b = 1 + y // (p * p)
                delta = ((x % p) - (y % p)) ** 2 - nu * ((x // p) % p - (y // p) % p) ** 2
                target = 1 if (a * b * delta) % p <= (p - 1) // 2 else -1
                check(z == walsh(i, j) * target and abs(z) == 1, "uniform example")
                rows += 1
            good += total
            if beta == F(21, 40):
                counts.append(total)
        check(uniform_entry(1, 0, 0, beta) == 1, "unit order")
        P, K, m = sizes(127, beta)
        check(
            uniform_entry(K * m, 2, m + 53, beta) == field_entry(P - 1, 3, 2, 53),
            "large modular entry",
        )
        huge = 1 << 1024
        k, P, K, m = uniform_parameters(huge, beta)
        check(
            uniform_entry(huge, m + 2, m + 53, beta) == -field_entry(P - 2, 3, 2, 53),
            "1025-bit input",
        )
    print(f"{rows} candidate blocks with {good} good blocks, plus 1025-bit orders   OK")
    print(
        "good counts at short-interval exponent=21/40, k from 5 to 18    "
        + " ".join(map(str, counts))
    )


# The shifted field table, masks, prescriptions and dyadic descriptions


def parameters(n):
    """Least odd prime with sufficient chart order, then least nonsquare."""
    check(n > 0, "positive order")
    lo, hi = 2, max(3, n + 2)
    while hi - lo > 1:
        p = (lo + hi) // 2
        if (p - 1) * p**2 < n:
            lo = p
        else:
            hi = p
    p = hi | 1
    while not is_prime(p):
        p += 2
    return p, nonsquare_test(p, p - 1)


def label(i, p):
    return 1 + i // (p * p), i % p, i // p % p


def scalar(i, j, p, nu):
    a, u, v = label(i, p)
    b, x, y = label(j, p)
    return a * b * ((u - x) ** 2 - nu * (v - y) ** 2) % p


def interval(z, p):
    return 1 if (z + p // 8) % p <= (p - 1) // 2 else -1


def inc(i, j, p, shear):
    a, u, v = label(i, p)
    b, x, y = label(j, p)
    return (1 + a * b * (v - y - shear * x * x + ((p + 1) // 2) * (u - x) ** 2)) % p == 0


def pure_sign_square(n, shear=1):
    """T^shear, its baseline S, and the set of variable positions."""
    p, nu = parameters(n)
    S = [[interval(scalar(i, j, p, nu), p) for j in range(n)] for i in range(n)]
    T = [row[:] for row in S]
    omega = set()
    for i in range(n):
        row = {j for j in range(n) if inc(i, j, p, shear)}
        omega.update((i, j) for j in row)
        if i < n // 2:
            s = sum(S[i]) - sum(S[i][j] for j in row)
            for j in row:
                T[i][j] = 1 if s >= 0 else -1
    return T, S, omega


def group_prime(n):
    q = max(5, (2 * n).bit_length())
    while not is_prime(q):
        q += 1
    return q


def offset(i, j, q):
    a, b = divmod(i % (q * q), q)
    x, y = divmod(j % (q * q), q)
    return (y - a * x - b) % q


def partial_array(n):
    """The deterministic prescriptions of the affine block construction, sparse dictionary."""
    q = group_prime(n)
    p, nu = parameters(n)
    return {
        (i, j): interval(scalar(i, j, p, nu), p)
        for i in range(n)
        for j in range(n)
        if offset(i, j, q) == 0
    }


def triple(request, t, sign):
    result = [0] * 3
    result[t] = sign
    result[(t + 1) % 3] = request
    result[(t + 2) % 3] = -sign
    return result


def assignment(i, j, n, q, p, nu):
    t = offset(i, j, q)
    if t < 3:
        return t, interval(scalar(t * n + i, j, p, nu), p)
    z = scalar(i, j, p, nu)
    phase = [(3 * z - t * p) % (3 * p) for t in range(3)]
    t = min(range(3), key=lambda k: min(phase[k], 3 * p - phase[k]))
    return t, 1 if 2 * phase[t] <= 3 * p else -1


def transfer(A):
    """Three-row decoding including the optional trigonometric prescription."""
    n = len(A)
    p, nu = parameters(3 * n)
    q = group_prime(3 * n)
    T = [[0] * (3 * n) for _ in range(3 * n)]
    for i, j in product(range(n), range(3 * n)):
        t, sign = assignment(i, j, n, q, p, nu)
        for k, value in enumerate(triple(A[i][j % n], t, sign)):
            T[k * n + i][j] = value
    return T


def dyadic_constants(n, m, shorter=False):
    """Parameters for the dyadic specialization. This never constructs 2**K."""
    b = (m + 1).bit_length() if shorter else m + 1
    H = (m + 2) ** b
    R = ((m + 2) * H) ** m
    A0 = 8 * (n + 1) ** 2 * m * H
    return H, 2 + R * (A0 + R), 1 + m // b


def dyadic_descriptions(T, omega, near_unit=True, shorter=False):
    """Each (s,c,E) denotes s*(c + 2**(-E)). E=None omits the power."""
    n, m = len(T), len(omega)
    out = [[(s, 1, None) for s in row] for row in T]
    if m:
        H, E, _ = dyadic_constants(n, m, shorter)
        for i, j in sorted(omega):
            out[i][j] = (T[i][j], int(near_unit), E)
            E *= H
    return out


# Matrix operations for rational trace and pivot examples


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def transpose(A):
    return [list(x) for x in zip(*A)]


def matmul(A, B):
    cols = transpose(B)
    return [[dot(row, col) for col in cols] for row in A]


def gram(A):
    return matmul(A, transpose(A))


def inner(A, B):
    return sum(dot(u, v) for u, v in zip(A, B))


def rank(A):
    X = [list(map(F, row)) for row in A]
    r = 0
    for j in range(len(X[0])):
        i = next((t for t in range(r, len(X)) if X[t][j]), None)
        if i is None:
            continue
        X[i], X[r] = X[r], X[i]
        for k in range(r + 1, len(X)):
            ratio = X[k][j] / X[r][j]
            X[k] = [a - ratio * b for a, b in zip(X[k], X[r])]
        r += 1
    return r


# Projective geometry, the sixth trace and exact power comparisons


def projective_design(p):
    points = [(0,) * i + (1,) + rest for i in range(4) for rest in product(range(p), repeat=3 - i)]
    v, k = p**3 + p * p + p + 1, p * p + p + 1
    rows = [{j for j, y in enumerate(points) if dot(x, y) % p == 0} for x in points]
    check(len(rows) == v and k * k == p * p + (p + 1) * v, "projective design 1")
    check(all(len(row) == k for row in rows), "projective design 2")
    check(all(len(x & y) == p + 1 for x, y in combinations(rows, 2)), "projective design 3")


def finite_chart(p):
    n = (p - 1) * p * p
    check(parameters(n)[0] == p, "finite chart 1")
    nu = parameters(n)[1]
    check(pow(nu, (p - 1) // 2, p) == p - 1, "finite chart 2")
    check(interval(0, p) == 1 and sum(interval(z, p) for z in range(1, p)) == 0, "finite chart 3")
    I = [label(i, p) for i in range(n)]
    points = [(1, a, a * x % p, a * (y + (p + 1) // 2 * x * x) % p) for a, x, y in I]
    check(len(set(points)) == n, "finite chart 4")
    index = {x: i for i, x in enumerate(I)}
    for shear in (0, 1):
        T, S, omega = pure_sign_square(n, shear)
        planes = [
            (1, b * (-v - shear * u * u + (p + 1) // 2 * u * u) % p, -b * u % p, b) for b, u, v in I
        ]
        check(len(set(planes)) == n, "finite chart 5")
        rows = Counter(i for i, j in omega)
        cols = Counter(j for i, j in omega)
        check(all(rows[i] == cols[i] == p * (p - 1) for i in range(n)), "finite chart 6")
        check(sum(abs(sum(row)) for row in T[: n // 2]) >= n // 2 * p * (p - 1), "finite chart 7")
        check(T[n // 2 :] == S[n // 2 :], "finite chart 8")
        seen = {}
        for i, x in enumerate(points):
            check(sum(S[i]) == p - 1, "finite chart 9")
            a, u, v = I[i]
            for j, plane in enumerate(planes):
                check(((i, j) in omega) == (dot(x, plane) % p == 0), "finite chart 14")
                b, w, t = I[j]
                check(
                    ((i, j) in omega) == inc(i, index[b, w, (t + shear * w * w) % p], p, 0),
                    "finite chart 15",
                )
                if (i, j) not in omega:
                    check(S[i][j] == T[i][j], "finite chart 16")
                if not shear:
                    diff = a * b % p, (u - w) % p, (v - t) % p
                    vals = S[i][j], (i, j) in omega
                    check(seen.setdefault(diff, vals) == vals, "finite chart 17")
        if not shear:
            check(len(seen) == n, "finite chart 10")
        else:
            # Two cells with the same common group difference.
            test = [(index[1, t, p - 1], index[1, t, 0]) for t in (0, 1)]
            check([z in omega for z in test] == [True, False], "finite chart 11")
            check(len({S[i][j] for i, j in test}) == 1, "finite chart 12")

    # Complete-square Gauss identity as an equality of exponent histograms:
    # sum of p-th roots with one full constant histogram is zero.
    for z in range(1, p):
        for x, y in product(range(p), repeat=2):
            dist = Counter(
                (z * (u * u - nu * v * v) - u * x + nu * v * y) % p
                for u, v in product(range(p), repeat=2)
            )
            shift = -(x * x - nu * y * y) * pow(4 * z, -1, p) % p
            check(all(dist[t] == p + 1 - p * (t == shift) for t in range(p)), "finite chart 13")


def cone_test(p):
    n = (p - 1) * p * p
    nu = parameters(n)[1]
    I = [label(i, p) for i in range(n)]

    def Q(u, v):
        return (u * u - nu * v * v) % p

    def f(x):
        return (x[0] * x[-1] - Q(*x[1:3])) % p

    def pol(x, y):
        return (x[0] * y[3] + x[3] * y[0] - 2 * (x[1] * y[1] - nu * x[2] * y[2])) % p

    def sub(x, y):
        return tuple((a - b) % p for a, b in zip(x, y))

    X = [(a, a * u % p, a * v % p, a * Q(u, v) % p) for a, u, v in I]
    check(len(set(X)) == n, "cone test 1")
    for idx in (0, n // 3, n - 1):
        a, u, v = I[idx]

        def move(Y, a=a, u=u, v=v):
            b, x, y, z = Y
            return (
                a * (z - 2 * (u * x - nu * v * y) + b * Q(u, v)) % p,
                (x - b * u) % p,
                (y - b * v) % p,
                b * pow(a, -1, p) % p,
            )

        check(move(X[idx]) == (0, 0, 0, 1), "cone test 4")
        for j, Y in enumerate(X):
            check(not f(Y) and not f(move(Y)), "cone test 6")
            check(pol(X[idx], Y) == scalar(idx, j, p, nu), "cone test 7")
            check((f(sub(X[idx], Y)) == 0) == (I[idx][1:] == I[j][1:]), "cone test 8")
            check(f(sub(X[idx], Y)) == f(sub(move(X[idx]), move(Y))), "cone test 9")

    U, V = X[:: max(1, n // 9)][:9], X[1 :: max(1, n // 11)][:11]
    rU = Counter(sub(x, y) for x in U for y in U)
    rV = Counter(sub(x, y) for x in V for y in V)
    hist = Counter()
    for x, h in rU.items():
        for y, t in rV.items():
            hist[pol(x, y)] += h * t
    direct = Counter(
        (pol(x, y) - pol(w, y) - pol(x, z) + pol(w, z)) % p for x, w, y, z in product(U, U, V, V)
    )
    check(hist == direct, "cone test 2")
    check(sum(t for a, t in rU.items() if f(a) == 0) <= p * len(U), "cone test 3")
    for (b, x, y), (c, s, t) in product(I[:: max(1, n // 24)], repeat=2):
        Y = (b, b * x, b * y, b * Q(x, y))
        Z = (c, c * s, c * t, c * Q(s, t) - 1)
        affine = Q(x, y) - pow(b, -1, p) - 2 * (x * s - nu * y * t) + Q(s, t) - pow(c, -1, p)
        check((f(tuple(a + d for a, d in zip(Y, Z))) == 0) == (affine % p == 0), "cone test 5")


def exponent_checks():
    flip_exponent = F(5167, 10000)
    beta = 1 - flip_exponent
    check(flip_exponent - F(31, 60) == F(1, 30000), "exponent checks 1")
    check(flip_exponent < F("0.517813") < F("0.520930"), "exponent comparison")
    main = [(F(5, 2), 0), (F(3), 1)]
    data = [
        ((F(2) - F(i + j, 2)) / 4, F(1, 2) - a / 8, F(1, 2) - b / 8, F(1, 4))
        for (a, i), (b, j) in product(main, repeat=2)
    ]
    data.extend(
        [
            (F(1, 4), F(1, 4), F(0), F(1, 4)),
            (F(1, 4), F(0), F(1, 4), F(1, 4)),
            (F(-1), F(0), F(0), F(0)),
            (F(1), F(1, 2), F(1, 2), F(0)),
        ]
    )
    rows = []
    for mu, d, e, theta in data:
        a = d + theta
        weight = [F(1, 2) - a, a, F(1, 2) - e, e]
        check(min(weight) >= 0 and sum(weight) == 1, "exponent checks 13")
        # Substitute RMS scales B^2, (L^3 v)^.5, B, L^.5 directly.
        w = 2 * (1 - 2 * a) + (1 - 2 * e)
        D = 3 - (theta + 3 * a + e)
        check(D > 0 and D - 2 * e >= 0 and D - w == d + e, "exponent checks 14")
        check(w - 2 * e == 1 + 2 * (1 - 2 * a) + 2 * (1 - 2 * e) - 2, "exponent checks 15")
        check(D - 2 * e == 3 - theta - 3 * (a + e), "exponent checks 16")
        if theta:
            new_weight = [F(1, 4) - d, d, F(1, 2) - e, e, F(1, 4)]
            check(min(new_weight) >= 0 and sum(new_weight) == 1, "exponent checks 17")
            check(2 * (F(1, 2) - 2 * d) + (1 - 2 * e) == w, "exponent checks 18")
            check(3 - (-F(1, 2) + 3 * d + e + F(6, 4)) == D, "exponent checks 19")
        C = 30000 * (mu / 3 + w / 2 - beta * D)
        rows.append((C, a, e, d, theta))
    check(
        [r[0] for r in rows]
        == [
            F(5, 4),
            -F(4479, 16),
            -F(3477, 16),
            -F(997, 2),
            -F(2495, 4),
            -F(1493, 4),
            -8497,
            -4499,
        ],
        "exponent checks 3",
    )

    def cut(b):
        return max((C + (1 - 2 * a) * b) / (1 - a) for C, a, _, _, _ in rows)

    u = cut(0)
    check(u == F(20, 9), "exponent checks 4")
    six = max(C - 1002 * e + u * (a + e) for C, a, e, _, _ in rows)
    bad = cut((u - 24) / 2)
    tail = cut((u + 24) / 2 - 177)
    check(six == -F(13337, 72) and six < -185, "exponent checks 5")
    check(bad == -F(16, 81) and bad < 0, "exponent checks 6")
    check(tail == -F(2770, 81) and tail < -34, "exponent checks 7")
    check(max(six + 177, tail + 24) < -8, "exponent checks 8")
    final = max(C - 2 + u * d if theta else C + u * a for C, a, _, d, theta in rows)
    check(final == -F(1, 3), "exponent checks 9")
    # Arbitrary extra flips contribute a ninth line in the weighted estimates.
    new_C = 30000 * (F(4827, 10000) - beta)
    check(new_C == -18, "exponent checks 10")
    rows.append((new_C, F(1, 2), F(1, 2), F(1, 2), 0))
    check(
        cut(0) == u and cut((u - 24) / 2) == bad and cut((u + 24) / 2 - 177) == tail,
        "exponent checks 11",
    )
    check(new_C - 501 + u < six and new_C + u / 2 < final, "exponent checks 12")
    print(
        "larger flip budget (0.4827), exponent =",
        flip_exponent,
        "sixth =",
        six,
        "bad =",
        bad,
        "tail =",
        tail,
        "closing =",
        final,
    )


def trace_checks():
    # One tight frame with non-tight column vectors. The projection has
    # one large diagonal, so trimming J_* is tested non-vacuously.
    s, L = 12, 6
    U = [[1, 0], [0, 1]] * (s // 2)
    V = [[F(3, 5), F(4, 5)]] * (s - 1) + [[F(4, 5), -F(3, 5)]]
    check(gram(transpose(U)) == [[L, 0], [0, L]], "trace checks 1")
    M = matmul(U, transpose(V))
    X = [[abs(v) for v in row] for row in M]
    check(rank(M) == 2 and all(dot(col, col) == L for col in transpose(M)), "trace checks 2")
    Pi = [[F(i == j) if max(i, j) == s - 1 else F(1, s - 1) for j in range(s)] for i in range(s)]
    check(tr(Pi) == 2 and matmul(Pi, Pi) == Pi and matmul(M, Pi) == M, "trace checks 3")
    J = [j for j in range(s) if L * Pi[j][j] <= 4]
    check(len(J) == s - 1, "trace checks 4")
    Y, Z = gram(X), gram(transpose(X))
    YY = matmul(Y, Y)
    Vrow = [dot(row, row) for row in Y]
    check(tr(YY) == sum(Vrow) == inner(Z, Z) >= s * L**3, "trace checks 5")
    check(tr(matmul(YY, Y)) == inner(X, matmul(matmul(Y, X), Z)), "trace checks 6")
    check(
        tr(matmul(YY, Y))
        == sum(
            X[i][j] * dot(Y[i], [dot(row, Z[j]) for row in X])
            for i, j in product(range(s), repeat=2)
        ),
        "trace checks 7",
    )
    restricted = gram([[row[j] for j in J] for row in X])
    check(inner(restricted, restricted) >= F(9, 16) * s * L**3, "trace checks 8")
    Mgram = gram(M)
    for good in (set(range(s)), {1, 2, 5, 7, 8, 9}):
        ys = [[Y[i][k] if k in good else 0 for k in range(s)] for i in range(s)]
        total = 0
        for y in ys:
            q = sum(y[k] * y[l] * Y[k][l] ** 2 for k, l in product(good, repeat=2))
            check(
                sum(y[k] * y[l] * Mgram[k][l] ** 2 for k, l in product(good, repeat=2)) <= q,
                "trace checks 12",
            )
            total += q
        check(
            total == sum(Y[k][l] ** 2 * YY[k][l] for k, l in product(good, repeat=2)),
            "trace checks 9",
        )
        lhs = inner(ys, restricted)
        check(
            lhs >= inner(restricted, restricted) - sum(Vrow[k] for k in range(s) if k not in good),
            "trace checks 10",
        )
        lam = F(23, 4)
        tail = sum(Y[k][l] ** 2 for k, l in product(good, repeat=2) if Y[k][l] > lam)
        check(
            total <= lam * tr(matmul(YY, Y)) + max(Vrow[k] for k in good) * tail,
            "trace checks 11",
        )


# Transfer, completion and dyadic rigidity


def incidence_blocks():
    for q in (5, 7, 11):
        lines = []
        for t in range(3):
            rows = [{j for j in range(q * q) if offset(i, j, q) == t} for i in range(q * q)]
            check(all(len(row) == q for row in rows), "incidence blocks 3")
            for i, j in combinations(range(q * q), 2):
                check(len(rows[i] & rows[j]) == int(i // q != j // q), "incidence blocks 5")
            lines.append(rows)
        for i in range(q * q):
            check(len(set.union(*(plane[i] for plane in lines))) == 3 * q, "incidence blocks 4")
    for n in (20, 65, 123):
        q, (p, nu) = group_prime(n), parameters(n)
        holes = partial_array(n)
        check(len(holes) <= q**3 * ((n + q * q - 1) // (q * q)) ** 2, "incidence blocks 1")
        check(
            all(
                offset(i, j, q) == 0 and interval(scalar(i, j, p, nu), p) == v
                for (i, j), v in holes.items()
            ),
            "incidence blocks 2",
        )


def encoding_checks():
    for s, t, fixed in product((-1, 1), range(3), (-1, 1)):
        a = triple(s, t, fixed)
        check(set(a) <= {-1, 1} and a[t] == fixed and sum(a) == s, "encoding checks 4")
        check(sum((1 - x) // 2 for x in a) % 2 == (1 + s) // 2, "encoding checks 5")
    for n in (3, 25, 64):
        A = [[1 if (i * j + i + 3 * j) % 7 < 3 else -1 for j in range(n)] for i in range(n)]
        T = transfer(A)
        q = group_prime(3 * n)
        p, nu = parameters(3 * n)
        for i, j in product(range(n), range(3 * n)):
            k = offset(i, j, q)
            vals = [T[i + t * n][j] for t in range(3)]
            check(sum(vals) == A[i][j % n], "encoding checks 6")
            if k < 3:
                check(vals[k] == interval(scalar(k * n + i, j, p, nu), p), "encoding checks 9")
            else:
                t, sign = assignment(i, j, n, q, p, nu)
                dist = (3 * scalar(i, j, p, nu) - t * p) % (3 * p)
                check(2 * min(dist, 3 * p - dist) <= p, "encoding checks 10")
                check(vals[t] == sign, "encoding checks 11")
        E = [row[:] for row in T]
        edits = [(0, 1, 5), (n, 1, -5), (2 * n + 1, 2, -3), (2, n + 1, 7)]
        for i, j, v in edits:
            E[i][j] += v
        for copy in range(3):
            block = [row[copy * n : (copy + 1) * n] for row in E]
            D = [[sum(block[i + t * n][j] for t in range(3)) for j in range(n)] for i in range(n)]
            differences = sum(x != y for u, v in zip(A, D) for x, y in zip(u, v))
            check(differences == (1, 1, 0)[copy], "encoding checks 7")
            check(differences <= sum(j // n == copy for _, j, _ in edits), "encoding checks 8")
            if n <= 25:
                check(rank(D) <= rank(block), "encoding checks 12")
    # two-sided binary digit decoder with one constant correction.
    for bits in (1, 2, 5, 9):
        h = isqrt(bits - 1) + 1
        for value in range(1 << bits):
            blocks = [[2 * ((value >> (h * i + j)) & 1) - 1 for j in range(h)] for i in range(h)]
            T = transfer(blocks)
            for copy in range(3):
                out = sum(
                    (1 << (h * i + j)) * sum(T[i + k * h][j + copy * h] for k in range(3))
                    for i, j in product(range(h), repeat=2)
                )
                check(out == 2 * value - ((1 << (h * h)) - 1), "encoding checks 13")

    # Laurent coefficients, ignoring a common imaginary unit on sin(theta).
    def conv(P, Q):
        C = Counter()
        for i, a in P.items():
            for j, b in Q.items():
                C[i + j] += a * b
        return C

    sine = {-1: -F(1, 2), 1: F(1, 2)}
    bump = {0: F(1, 2), -1: F(1, 4), 1: F(1, 4)}
    f = sine
    for _ in range(32):
        f = conv(f, bump)
    check(f[0] == 0 and max(f) == 33 and min(f) == -33, "encoding checks 1")
    g = conv(f, f)
    c = 4 * (F(comb(130, 65), 4**65) - F(comb(132, 66), 4**66))
    check(-g[0] == c > 2 * F(3, 4) ** 32, "encoding checks 2")
    check(sum(a for i, a in g.items() if i % 67 == 0) == -c, "encoding checks 3")


def pivot_and_count_checks():
    # R = U V with first two rows/columns a pivot. Test the pivot equations directly.
    U = [[1, 0], [0, 1], [2, 1], [5, -3], [-2, 4]]
    V = [[3, 1, 2, 6, -1], [2, 4, 0, -3, 2]]
    R = matmul(U, V)
    A, B = [r[:2] for r in R[:2]], [r[2:] for r in R[:2]]
    C, D = [r[:2] for r in R[2:]], [r[2:] for r in R[2:]]
    inv = [[F(4, 10), -F(1, 10)], [-F(2, 10), F(3, 10)]]
    Y = matmul(inv, B)
    check(rank(R) == 2 and matmul(A, Y) == B and matmul(C, Y) == D, "pivot and count checks 1")

    # A 1-parameter graph with a degree-3 generic affine slice.
    # y1=1/(x+1), y2=1/(x+3), and x-1-6*y1-2*y2=0.
    # Count roots of the cleared cubic exactly over the reals via disjoint
    # rational sign intervals. No zeros of the denominator are roots.
    def cubic(x):
        return (x - 1) * (x + 1) * (x + 3) - 6 * (x + 3) - 2 * (x + 1)

    check(
        all(cubic(a) * cubic(b) < 0 for a, b in [(-10, -3), (-3, -1), (-1, 10)]),
        "pivot and count checks 2",
    )
    for t in range(1, 13):
        check(3 * t**2 <= (t + 1) ** 2 * t, "pivot and count checks 3")
    # For k=1 and one unknown pivot all rows of the predicted off-cross
    # square are products (column times row) divided by x.
    for w in (2, 3):
        strings = set()
        for a in product((-1, 1), repeat=w):
            for b in product((-1, 1), repeat=w):
                got = {tuple(i * j * x for i in a for j in b) for x in (1, -1)}
                check(
                    len(got) == 2 and len(got) <= 2 * w * (1 + F(1, w)) ** (w * w + w),
                    "pivot and count checks 6",
                )
                strings.update(got)
        check(len(strings) == 2 ** (2 * w - 1), "pivot and count checks 4")
    # Binary entropy budget via H_2(2^-b) <= 2^-b (b+2) and
    # log2(1+2^-b) <= 2*2^-b. These inequalities follow from ln(2)>1/2.
    for c, b in ((F(1, 2), 10), (F(9, 10), 14), (F(99, 100), 21), (F(999, 1000), 28)):
        d = F(1, 2**b)
        cost = d + d * (b + 2) + d * (1 + b) + 2 * d
        check(cost < (1 - c) ** 2 / 2, "pivot and count checks 5")


# A sparse polynomial {e: a_e} denotes sum a_e*(2^-K)^e.
def pplus(a, b, sign=1):
    out = Counter(a)
    for k, v in b.items():
        out[k] += sign * v
    return {k: v for k, v in out.items() if v}


def ptimes(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] += x * y
    return {k: v for k, v in out.items() if v}


def pprod(polys):
    out = {0: 1}
    for poly in polys:
        out = ptimes(out, poly)
    return out


def parity(perm):
    return (-1) ** sum(x > y for x, y in combinations(perm, 2))


def cert_nonzero(poly, K):
    # Clear through the highest term, then take its coefficient mod 2^K.
    check(poly, "cert nonzero 1")
    check(all(0 < abs(v).bit_length() <= K for v in poly.values()), "cert nonzero 2")
    check(poly[max(poly)] != 0, "cert nonzero 3")


def exact_small_rigidity(near):
    n = 3
    cells = set(product(range(n), repeat=2))
    T = [[1, 1, -1], [-1, 1, -1], [1, -1, -1]]
    desc = dyadic_descriptions(T, cells, near)
    H, K, g = dyadic_constants(n, len(cells))
    check(g == 1, "exact small rigidity 1")
    entries = {}
    for i, j in cells:
        s, c, E = desc[i][j]
        check(s == T[i][j] and E == K * H ** (n * i + j), "exact small rigidity 4")
        entries[i, j] = pplus({0: s} if c else {}, {E // K: s})
    det = {}
    perms = list(permutations(range(n)))
    for perm in perms:
        det = pplus(det, pprod(entries[i, j] for i, j in enumerate(perm)), parity(perm))
    cert_nonzero(det, K)
    # Every candidate rank-one matrix with <=3 modified entries would
    # have equal alternating products around every untouched 4/6-cycle.
    cycles = []
    for i, j in combinations(range(n), 2):
        for a, b in combinations(range(n), 2):
            cycles.append(([(i, a), (j, b)], [(i, b), (j, a)]))
    for u, v in combinations(perms, 2):
        if all(i != j for i, j in zip(u, v)):
            cycles.append((list(enumerate(u)), list(enumerate(v))))
    supports = []
    for a, b in cycles:
        diff = pplus(pprod(entries[k] for k in a), pprod(entries[k] for k in b), -1)
        cert_nonzero(diff, K)
        supports.append(set(a + b))
    check(len(supports) == 15, "exact small rigidity 2")
    tested = 0
    for k in range(4):
        for changes in combinations(cells, k):
            check(any(s.isdisjoint(changes) for s in supports), "exact small rigidity 5")
            tested += 1
    check(tested == 130, "exact small rigidity 3")
    # Every entry is nonzero and every 2x2 minor is nonzero. Pivot
    # completion gives the matching upper bounds R(0),R(1),R(2)=9,4,1.
    for poly in entries.values():
        cert_nonzero(poly, K)


def specialization_checks():
    for m in (1, 2, 5, 9, 13, 32):
        n = max(2, isqrt(m - 1) + 1)
        for shorter in (False, True):
            H, K, g = dyadic_constants(n, m, shorter)
            check(H**g > (m + 2) ** m and K >= 3 * n.bit_length(), "specialization checks 6")
            R = ((m + 2) * H) ** m
            A0 = 8 * (n + 1) ** 2 * m * H
            check(K > R * (A0 + R.bit_length()), "specialization checks 7")
            # Largest admissible number of cross edits is ell-g.
            for ell in range(g, m + 1):
                f = m - ell
                check(((m + 2) * H) ** (f + ell - g) < H ** (f + ell), "specialization checks 8")
            for nvar in range(1, min(m, 5) + 1):
                powers = [H**i for i in range(nvar)]
                degrees = range(min(5, H))
                vals = {dot(a, powers) for a in product(degrees, repeat=nvar)}
                check(len(vals) == len(degrees) ** nvar, "specialization checks 9")
    for near in (False, True):
        exact_small_rigidity(near)
    # A known relation in the graph x*y1=1, x*y2=2 after clearing x:
    # 2*y1-y2 is killed formally but cannot hold after specialization.
    H, K, _ = dyadic_constants(2, 2)
    check(pplus({0: 2}, {0: 2}, -1) == {}, "specialization checks 1")
    cert_nonzero({1: 2, H: -1}, K)
    T, S, omega = pure_sign_square(18)
    D = dyadic_descriptions(T, omega, near_unit=True, shorter=True)
    check(
        all((D[i][j][2] is not None) == ((i, j) in omega) for i, j in product(range(18), repeat=2)),
        "specialization checks 2",
    )
    check(
        all(T[i][j] == S[i][j] for i, j in product(range(18), repeat=2) if (i, j) not in omega),
        "specialization checks 3",
    )
    # Pigeonhole obstruction on the full exponent box.
    m, H, L = 8, 2, 8
    check(2 ** (H**m) > 1 + 2 * H**m * 2 ** (L * m * (H - 1)), "specialization checks 4")
    check(2**64 > (2 * 64 + 1) ** 8, "specialization checks 5")


def cone_entry(n, i, j, filled=False):
    """Shifted chart S, or the specified sheared filling T^1."""
    check(0 <= i < n and 0 <= j < n, "indices outside chart restriction")
    p, nu = parameters(n)
    if filled and i < n // 2 and inc(i, j, p, 1):
        total = sum(interval(scalar(i, k, p, nu), p) for k in range(n) if not inc(i, k, p, 1))
        return 1 if total >= 0 else -1
    return interval(scalar(i, j, p, nu), p)


def dyadic_entry(n, i, j):
    """Exact near-unit magnitude at a dense position, encoded as (sign,1,E)."""
    sign = cone_entry(n, i, j)
    H, K, _ = dyadic_constants(n, n * n)
    return sign, 1, K * H ** (i * n + j)


def trimming_checks():
    """Enumerate small supports, including concentrated row and column errors."""
    tests = 0
    for s, cap in ((3, 2), (4, 2), (4, 3), (5, 3), (6, 2)):
        for count in range(1 + s * cap // 4):
            for support in combinations(product(range(s), repeat=2), count):
                rows = Counter(i for i, j in support)
                cols = Counter(j for i, j in support)
                I = [i for i in range(s) if rows[i] <= cap]
                J = [j for j in range(s) if cols[j] <= cap]
                h = min(len(I), len(J))
                check(4 * h >= 3 * s, "retained side length")
                retained = [(i, j) for i, j in support if i in I[:h] and j in J[:h]]
                for axis in (0, 1):
                    counts = Counter(a[axis] for a in retained)
                    check(max(counts.values(), default=0) <= cap, "retained line bound")
                for h1, h2 in ((h, 1), (1, h), (h // 2, h), (h, h // 2)):
                    e = sum(i in I[:h1] and j in J[:h2] for i, j in retained)
                    check(e <= cap * min(h1, h2), "shorter side flip bound")
                tests += 1
    print(tests, "small flip supports and line trimming OK")


def shifted_examples():
    for n in (1, 2, 17, 18, 19, 43, 100, 101, 294, 295, 1221):
        p, nu = parameters(n)
        check((p - 1) * p * p >= n and p % 2 and is_prime(p), "prime capacity")
        check(not any(is_prime(q) and (q - 1) * q * q >= n for q in range(3, p, 2)), "least prime")
        check(nu == nonsquare_test(p, p - 1), "least nonsquare")
        if n <= 101:
            T, S, omega = pure_sign_square(n)
            for i, j in product(range(n), repeat=2):
                check(cone_entry(n, i, j) == S[i][j], "shifted chart entry")
                check(cone_entry(n, i, j, True) == T[i][j], "sheared filling")
                check((i, j) in omega or T[i][j] == S[i][j], "mask containment")
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        nu = nonsquare_test(p, p - 1)
        counts = Counter(
            b * norm((x, y), p, nu) % p for b in range(1, p) for x, y in product(range(p), repeat=2)
        )
        check(
            counts[0] == p - 1 and all(counts[z] == p * p - 1 for z in range(1, p)),
            "sine test residue multiplicities",
        )
        # Each additive frequency with the specified translation, plus
        # its constant correction, has a constant exponent histogram.
        for t in (1, p - 1):
            hist = Counter(
                (t * (norm((i, j), p, nu) + p // 8)) % p for i, j in product(range(p), repeat=2)
            )
            hist[(t * (p // 8)) % p] += p
            check(all(hist[z] == p + 1 for z in range(p)), "corrected plane frequency")
    for n in (1, 2, 3, 4):
        S = pure_sign_square(n)[1]
        full = dyadic_descriptions(S, set(product(range(n), repeat=2)))
        check(
            all(full[i][j] == dyadic_entry(n, i, j) for i, j in product(range(n), repeat=2)),
            "dense exponent random access",
        )
    print("truncated orders, shifted entries, corrected frequencies and dense exponents OK")


# Balanced realizations, level tests, field geometry and Walsh exponents


class Quad(NamedTuple):
    """x + y sqrt(817), with rational coefficients."""

    x: F
    y: F = F(0)

    def __add__(self, b):
        b = quad(b)
        return Quad(self.x + b.x, self.y + b.y)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-quad(b))

    def __rsub__(self, b):
        return quad(b) - self

    def __mul__(self, b):
        b = quad(b)
        return Quad(self.x * b.x + 817 * self.y * b.y, self.x * b.y + self.y * b.x)

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = quad(b)
        v = b.x * b.x - 817 * b.y * b.y
        w = self * Quad(b.x, -b.y)
        return Quad(w.x / v, w.y / v)

    def __rtruediv__(self, b):
        return quad(b) / self

    def pos(self):
        if self.y == 0:
            return self.x > 0
        if self.y > 0:
            return self.x >= 0 or self.x * self.x < 817 * self.y * self.y
        return self.x > 0 and self.x * self.x > 817 * self.y * self.y


def quad(x):
    return x if isinstance(x, Quad) else Quad(F(x))


def equal(x, y):
    check(quad(x) == quad(y), (x, y))


def lt(*xs):
    for index in range(1, len(xs)):
        x, y = xs[index - 1], xs[index]
        check((quad(y) - x).pos(), (x, y))


def endpoint_checks():
    u = (41 + Quad(F(0), F(1))) / 18
    a = 4 * (u - 1) / (3 * u - 2)
    b = 1 / (3 * u - 2)
    c = 3 * a / 16
    equal(9 * u * u - 41 * u + 24, 0)
    equal(u * (2 + c + b), 9)
    lt(F("3.86573"), u, F("3.86574"))
    # Interpolation on entry moments followed by Schatten interpolation.
    interp = 1 - (u - 2) / (4 * (u - 1))
    equal(a * interp, 1)
    equal(b * interp, 1 / (4 * (u - 1)))
    lt(0, c, F(1, 4), c + b)
    lt(0, 2 * (F(3, 4) - 2 * c - b))
    lt(0, F(1, 4) - b / (2 + c))
    equal(1 - 4 * c, b)
    equal(1 - c - b, 3 * c)
    lt(F("28.58321185"), Quad(F(0), F(1)), F("28.58321186"))
    lt(-F("2.01"), -2, -(u - 2), 0, 2, F(10, 3), F(18, 5))
    equal((4 * 2 + 2) * F(1, 3), F(10, 3))
    equal((F(-2) - F(10, 3)) / 4, -F(4, 3))
    # Tensor-square lower bound. Powers of s,L,H,beta,R.
    lower = [4 * x - y - z for x, y, z in zip((1, 1, 1, 2, 0), (1, 1, 0, 0, 1), (2, 1, 1, 0, 0))]
    check(lower == [1, 2, 3, 8, -1], "projection lower bound")
    # The first two local ranges have max(H,J) >= tau^(-1/4).
    lt(0, 1 - 2 * c - b)
    lt(a * F("0.62036") + b * (u - 2) + (1 - 2 * c - b) / 4, F("1.048"), F("1.10"))
    print("OK  exact interpolation, aggregate Gram scales, projection and flip costs")


class Interval:
    """Rational endpoints. Each operation rounds outwards to a fixed grid."""

    grid = 10**26

    def __init__(self, l, h=None):
        h = l if h is None else h
        check(l <= h)
        self.l = F((l * self.grid) // 1, self.grid)
        self.h = F(-((-h * self.grid) // 1), self.grid)

    def __add__(self, t):
        t = box(t)
        return Interval(self.l + t.l, self.h + t.h)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.h, -self.l)

    def __sub__(self, t):
        return self + (-box(t))

    def __rsub__(self, t):
        return box(t) + (-self)

    def __mul__(self, t):
        t = box(t)
        z = [x * y for x in (self.l, self.h) for y in (t.l, t.h)]
        return Interval(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, t):
        t = box(t)
        check(t.l * t.h > 0)
        return self * Interval(1 / t.h, 1 / t.l)

    def __rtruediv__(self, t):
        return box(t) / self

    def __lt__(self, t):
        return self.h < box(t).l

    def __gt__(self, t):
        return self.l > box(t).h

    def encloses_zero(self):
        check(self.l <= 0 <= self.h and self.h - self.l < F("0.00001"))

    def bounds(self):
        return (float(self.l), float(self.h))  # display only


def box(x):
    if isinstance(x, Interval):
        return x
    check(not isinstance(x, float))
    return Interval(F(x))


def shared_exponents():
    base = 10**8
    j = isqrt(817 * base**2)
    check(j * j < 817 * base**2 < (j + 1) ** 2)
    u = (41 + Interval(F(j, base), F(j + 1, base))) / 18
    a = 4 * (u - 1) / (3 * u - 2)
    b = 1 / (3 * u - 2)
    c = 3 * a / 16
    omega = F(1, 2) - c - b
    k = F("0.62036")
    check(F("3.86573") < u < F("3.86574") and 0 < c < F(1, 4) and omega > 0)

    # The moment identities themselves are checked exactly in endpoint_checks.
    # Interval residuals below test consistency with the isolated root.
    def pars(g):
        m = 2 - (1 + c) * g
        w = u * m + g - 4
        n = 8 + 3 * w
        xi = 1 / (2 * n)
        return m, w, n, xi

    def phi(g):
        return g * (1 - c - b) - F(1, 4) - pars(g)[3]

    l, h = F("0.42359937"), F("0.42359939")
    check(phi(l) < 0 < phi(h))
    g = Interval(l, h)
    m, w, n, xi = pars(g)
    deriv = 1 - c - b + 3 * (1 - u * (1 + c)) / (2 * n * n)
    check(deriv > 0 and m > 1 and w > 0 and n > 4)
    check(F("0.03459") < xi < F("0.03460"))
    C = F(1, 4) + xi
    (C - g * (1 - c - b)).encloses_zero()
    (C * n - 1 - F(3, 4) * (2 + w)).encloses_zero()
    (n / 2 - 1 - F(3, 4) * (2 + w) - (F(3, 2) + 3 * w / 4)).encloses_zero()
    lam = xi / (F(1, 4) - c)
    p = (-2 - a * k) / (2 + c)
    z = -a * k + b * p
    f = -(1 + lam) / 2 - lam * (z + 2 * omega)
    check((1 + lam) / 4 - (b * lam + 1) / (2 + c) > 0)
    check(F("-0.4660") < f < F("-0.4658"))
    check(f - (m - 1) / 4 - g * (a * k + b * (u - 2)) > -F(6, 5))
    check(1 + 2 * c + a * k + b * (u - 2) < F(18, 5) * (1 - c - b))
    tail = -4 * k / 3 + F(1, 6) + F(18, 5) * xi
    light = -k + p / (2 * u) + 2 * (F(1, 8) + xi) - (1 - 2 / u) / 16
    check(0 < 1 / (2 * u) < 1 and xi < F(3, 16))
    check(tail < F("-0.53") < f and light < F("-0.49") < f)
    v = (m + b * g) / (n - 1)
    check(0 < v < 1)
    final = (3 + 3 * w / 2 - 4 * k * (2 + w) + g * z + m * p) / (n - 1)
    check(final < F("-0.46593") < F("-0.46591") < f)
    print(
        "OK  shared-column exponent. Upper",
        final.bounds(),
        "lower",
        f.bounds(),
        "strict gap",
        (f - final).bounds(),
    )
    # Local sign bound, Walsh summation and deletion losses.
    field_delta, walsh_delta = F("0.0209301"), F("0.01781305")
    check(F("0.520930") == 1 - F("0.479070") < F(1, 2) + field_delta)
    check(F("0.517813") < F(1, 2) + walsh_delta)
    check(F("0.456") < F("0.4827") < F(1, 2))
    check(F("0.035") + F(1, 4) + F(1, 2) < 1)
    for theta, delta in [(F(0), field_delta), (F(21, 40), walsh_delta)]:
        check(0 < delta <= F("0.021"))
        check(F(1, 2) + F(18, 5) * delta < F("0.6"))
        check(F("5.61") == F("2.01") + F(18, 5))

        check(F(1, 2) + F(18, 5) * delta < 2 / (3 + theta))
        check(3 * theta + F("5.61") * (3 + theta) * delta < 2)
        check(F(1, 2) - F("3.01") * delta > 0)
        decay = 1 / (16 * (3 + theta) * delta) - F(3, 8)
        ray = (1 - theta) / (4 * (3 + theta) * delta) - F(1, 2)
        check(decay > k and ray > F("1.39"))
        if theta:
            check(2 * F("1.39") > 1, "Walsh removal threshold")
        else:
            # Contribution of mask density, mixing error and trimmed flips.
            mask = 1 / (3 * delta) - F(18, 5)
            mixing = 1 / (6 * delta) - 1 - F("5.61") / 2
            flips = (F(1, 2) - F("0.456")) / delta - 1
            check(min(mask, mixing, flips) > F("1.10"))
            check(ray > 3 and F(5, 16) * F("2.01") + F(3, 16) * F("3.6") < 3 - k)
        check(5 * (u - 2) / 16 < F("1.39") - k)
        check(max(F(5, 64) + F(3 * 18, 5 * 16), F(5 * 6, 5 * 16) + F(6, 16)) < F("1.39") - k)
        for loss in (
            F(1, 2) + F(18, 5) * F("0.035"),
            F("2.01") / 4 + F(1, 2) - F(1, 8),
            F(1, 4) + F("2.01") / 4,
            F(1, 2),
        ):
            check(loss - F("1.39") < -F(".51"))
        name = "Walsh" if theta else "field"
        print("OK ", name, "leading decay", decay, "ray decay", ray)
    print(
        "OK  single field 0.520930, hereditary s N^(-0.479070), Walsh 0.517813 without logarithmic loss"
    )
    # Entries of a power vector use the order sigma, s, L, H, J, beta, P, Z, Phi.
    gram = [1, 1, 1, 1, 0, 0, 0, 0, 0]
    shared = [0, 1, 3, 0, 1, -u * m - g, m, g, 1]
    den = [1, 1, 2, 1, 1, -2, 0, 0, 0]
    expected = [-1, 0, 0, -1, -1, -w, m, g, 1]
    for x, y, z0, t in zip(gram, shared, den, expected):
        box(x + y - 2 * z0 - t).encloses_zero()


def shared_columns():
    """Verify the two orientations, sorting and capacity inequalities before
    substituting estimates for signs. All computations use rational inputs."""
    curves = ranks = families = 0
    for n in range(3, 10):
        for flip in (False, True):
            a = [
                [F(1 + (7 * i * i + 3 * i * j + 5 * j * j + n) % 29, 32) for j in range(n)]
                for i in range(n)
            ]
            if flip:
                a = transpose(a)
            for rho in map(F, ("1/2", "1/4", "1/8")):
                f = [[min(F(1), x / rho) if x < 2 * rho else F(0) for x in row] for row in a]
                for beta in map(F, ("1/2", "1/4", "1/8")):
                    b = [[int(beta <= x < 2 * beta) for x in row] for row in a]
                    u, v = gram(transpose(f)), gram(transpose(b))
                    uv = matmul(f, transpose(b))
                    check(normsq(uv) == inner(u, v))
                    sorted_sum = 0
                    for j in range(n):
                        cu = sorted(range(n), key=u[j].__getitem__, reverse=True)
                        cv = sorted(range(n), key=v[j].__getitem__, reverse=True)
                        sorted_sum += sum(u[j][x] * v[j][y] for x, y in zip(cu, cv))
                        check(sum(v[j]) <= max(map(sum, b)) * sum(transpose(b)[j]))
                        for r in range(1, n + 1):
                            top_u = sum(f[i][j] * a[i][l] for i in range(n) for l in cu[:r])
                            top_v = sum(b[i][j] * a[i][l] for i in range(n) for l in cv[:r])
                            check(r * rho * u[j][cu[r - 1]] <= top_u)
                            check(r * beta * v[j][cv[r - 1]] <= top_v)
                            ranks += 1
                    check(inner(u, v) <= sorted_sum)
                    curves += 1
                    for size in (1, n // 2, n):
                        G = [
                            [int(i < size and (i - j) % n < size) for j in range(n)]
                            for i in range(n)
                        ]
                        t = sum(
                            f[i][j] * b[k][j]
                            for i in range(n)
                            for k in range(n)
                            if G[i][k]
                            for j in range(n)
                        )
                        check(t == inner(G, uv))
                        check(t * t <= total(G) * inner(u, v))
                        q = inner(
                            G,
                            matmul(
                                f,
                                transpose(
                                    [[x * x * e for x, e in zip(row, br)] for row, br in zip(a, b)]
                                ),
                            ),
                        )
                        d = inner(G, matmul(f, transpose(a)))
                        check(q <= 4 * beta**2 * t and q <= 2 * beta * d)
                        families += 1
    print(
        "OK  common-column products, paired top-rank tests, centered families",
        curves,
        ranks,
        families,
    )


def weighted_rays():
    """Both orientations of the weighted ray estimate after removing levels."""
    count = removed = 0
    for p in (5, 7, 11, 13, 17):
        nu = parameters(p * p * (p - 1))[1]
        reps = [lift((1, i, j), nu, p) for i in range(p) for j in range(p)]
        for k in (1, 2, 3, 4):
            W = k + 1
            r = reps[: p * 2 + k]
            # Concentrate the column multiset on a level of one chosen ray.
            cols = [lift(label(i, p), nu, p) for i in range(p * p * (p - 1))]
            cols = [
                y
                for j, y in enumerate(cols)
                if j % (2 * p + 1) == 0 or pairing(r[0], y, nu, p) == k % p
            ]
            mult = [1 + j % W for j in range(len(cols))]
            t = sum(mult)
            hist = [Counter() for v in r]
            for h, v in zip(hist, r):
                for y, d in zip(cols, mult):
                    h[pairing(v, y, nu, p)] += d
            for cap in (1, 2, 4, 8):
                keep = [i for i, h in enumerate(hist) if max(h.values()) * cap <= t]
                removed += len(keep) < len(r)
                # Test the coverage count before applying a size condition.
                bad = [(i, max(hist[i], key=hist[i].get)) for i in range(len(r)) if i not in keep]
                B = sum(hist[i][s] for i, s in bad)
                check(B**2 <= t * (B + 2 * p * W * len(bad) ** 2))
                if t >= 10 * p * W * cap**2:
                    check(len(bad) <= 2 * cap)
                cut = [1 + (3 * i + k) % (p - 1) for i in range(len(r))]
                # A Walsh absolute coefficient may be below its available mass.
                z = [d if j % 3 else d // 2 for j, d in enumerate(mult)]
                H = {i: Counter() for i in keep}
                for i in keep:
                    for y, d in zip(cols, z):
                        H[i][pairing(r[i], y, nu, p)] += d
                mass = sum(cut[i] * dot(h.values(), h.values()) for i, h in H.items())
                h0 = sum(cut[i] for i in keep)
                T = sum(z)
                check(mass**2 * cap <= T * (p * t * mass + 2 * p * W * h0**2 * T**2 * cap))
                check(all(max(h.values(), default=0) * cap <= t for h in H.values()))
                # Reverse the roles. The level measure now has unit weights,
                # and a column ray can have total weight as large as p*W.
                rows = [y for j, y in enumerate(cols) if j % 4]
                sizes = [Counter(pairing(v, y, nu, p) for y in rows) for v in r]
                good = [i for i, h in enumerate(sizes) if max(h.values()) * cap <= len(rows)]
                weights = [W * cut[i] for i in good]
                mass3 = sum(
                    d * dot(sizes[i].values(), sizes[i].values()) for i, d in zip(good, weights)
                )
                h0 = len(rows)
                check(
                    mass3**2 * cap
                    <= h0 * (p * W * h0 * mass3 + 2 * p * sum(weights) ** 2 * h0**2 * cap)
                )
                count += 1
    check(removed > 0)
    print("OK  weighted ray cuts", count, "with removals", removed)


def value(p, nu, i, j):
    return interval(scalar(i, j, p, nu), p)


def table(n):
    p, nu = parameters(n)
    for i in range(n):
        yield [value(p, nu, i, j) for j in range(n)]


def masked(p, i, j):
    d, x, y = label(i, p)
    e, v, w = label(j, p)
    return (2 + d * e * (2 * (y - w - v * v) + (x - v) ** 2)) % p == 0


def uniform_checks():
    for k in range(5, 201):
        q, w, m = sizes(k)
        check(w <= q // 4 and (q - w - 1) * (q - w) ** 2 >= m)
        _, b, c = sizes(k + 1)
        check(b * c in (8 * w * m, 16 * w * m))
        check(uniform_entry(w * m + 1, w * m, 0) == 1)
    # In the unshifted interval for p=31, 3^2 is positive and 5^2 negative.
    for n, i, j, sign in (
        (1, 0, 0, 1),
        (32768, 0, 5, -1),
        (32768, 0, 3, 1),
        (32768, 0, 4, -1),
        (32768, 4096, 4096, -1),
        (32769, 32768, 32768, 1),
    ):
        check(uniform_entry(n, i, j) == sign)
    # Verify Walsh budgets and block-Gram inequalities with different inner
    # tables on the active rows. No roots or numerical SVDs are needed.
    cases = 0
    for w in (2, 4, 8):
        for cut, mode in product(range(1, 8), ("full", "rows", "columns")):
            inner = [
                [
                    [walsh(i + 3 * x, y + cut) * value(7, 3, i + x, 2 * y + cut) for y in range(7)]
                    for x in range(1 + (i + cut) % 5)
                ]
                for i in range(w)
            ]
            # Suppression depends on the row block, and is constant across
            # all Walsh copies of each retained inner column.
            if mode == "rows":
                for i, rows in enumerate(inner):
                    for x in range(len(rows)):
                        if (i + 2 * x + cut) % 3 == 0:
                            rows[x] = [0] * 7
            if mode == "columns":
                for i, rows in enumerate(inner):
                    for row in rows:
                        for y in range(7):
                            if (i + y + cut) % 3 == 0 or (i + cut) % 5 == 0:
                                row[y] = 0
            js = [[j for j in range(w) if (2 * j + 3 * y + cut) % 7 < cut] for y in range(7)]
            t = sum(map(len, js))
            active = [i for i in range(w) if (i + cut) % 3]
            h = sum(len(inner[i]) for i in active)
            u = {i: len(inner[i]) + F(h, w) for i in active}
            measured = bound = 0
            for k in active:
                budget = 0
                for i in active:
                    coeff = [sum(walsh(i, j) * walsh(k, j) for j in jobs) for jobs in js]
                    budget += dot(coeff, coeff)
                    check(sum(map(abs, coeff)) <= t)

                    def block(rows, cols, weight, inner=inner):
                        return [
                            [sum(x * y * z for x, y, z in zip(r, s, weight)) for s in inner[cols]]
                            for r in inner[rows]
                        ]

                    z = list(map(abs, coeff))
                    actual = normsq(block(i, k, coeff))
                    pi2, pk2 = normsq(block(i, i, z)), normsq(block(k, k, z))
                    check(actual**2 <= pi2 * pk2)
                    bound += u[k] * pi2 / u[i]
                    measured += actual
                    cases += 1
                check(budget <= w * t)
            arr = [
                [walsh(i, j) * row[y] for y in range(7) for j in js[y]]
                for i in active
                for row in inner[i]
            ]
            check(normsq(gram(arr)) == measured <= bound)
    print("OK  196 uniform layouts, weighted Walsh block pairs with and without removals:", cases)


def mask_tests():
    pairs = design = 0
    for p in (3, 5, 7):
        n = p * p * (p - 1)
        half = (p + 1) // 2
        pts, planes = [], []
        for i in range(n):
            d, x, y = label(i, p)
            pts.append((1, d, d * x % p, d * (y + half * x * x) % p))
            planes.append((1, d * (-y - x * x + half * x * x) % p, -d * x % p, d))
        check(len(set(pts)) == len(set(planes)) == n)
        col = [0] * n
        for i, pt in enumerate(pts):
            row = 0
            for j, plane in enumerate(planes):
                hit = not dot(pt, plane) % p
                check(masked(p, i, j) == hit == inc(i, j, p, 1))
                row += hit
                col[j] += hit
                pairs += 1
            check(row == p * (p - 1))
        check(set(col) == {p * (p - 1)})
        # Each projective address is normalized at its first nonzero entry.
        proj3 = [
            (0,) * k + (1,) + tail for k in range(4) for tail in product(range(p), repeat=3 - k)
        ]
        check(len(proj3) == p**3 + p**2 + p + 1)
        bits = [sum(1 << j for j, y in enumerate(proj3) if dot(x, y) % p == 0) for x in proj3]
        for i, x in enumerate(bits):
            for j, y in enumerate(bits):
                check(bin(x & y).count("1") == p + 1 + (i == j) * p * p)
                design += 1
    print("OK  mask entries and projective Gram entries:", pairs, design)


def form(x, nu, p):
    a, v, w, b = x
    return (a * b - v * v + nu * w * w) % p


def pairing(x, y, nu, p):
    return (x[0] * y[3] + x[3] * y[0] - 2 * x[1] * y[1] + 2 * nu * x[2] * y[2]) % p


def lift(q, nu, p):
    a, v, w = q
    return a, a * v % p, a * w % p, a * (v * v - nu * w * w) % p


def pin_isometry(x, addr, nu, p):
    a, v, w = addr
    s, y, z, t = x
    return (
        a * (t - 2 * (v * y - nu * w * z) + s * (v * v - nu * w * w)) % p,
        (y - s * v) % p,
        (z - s * w) % p,
        s * pow(a, -1, p) % p,
    )


def pinned_point(y, p):
    a, u, v, t = y
    inv = pow(a, -1, p)
    return u * inv % p, v * inv % p, (t - 1) * inv % p


def difference_histogram(x, y, p, nu):
    # The fourth trace of the complex phase table in the group ring of F_p.
    r = Counter(sub(a, b, p) for a in x for b in x)
    s = Counter(sub(a, b, p) for a in y for b in y)
    full, off, ray = (Counter() for _ in range(3))
    for a, m in r.items():
        for b, n in s.items():
            pos = pairing(a, b, nu, p)
            full[pos] += m * n
            dest = off if form(a, nu, p) and form(b, nu, p) else ray
            dest[pos] += m * n
    direct = Counter()
    for a, b in product(x, repeat=2):
        gram = Counter((pairing(a, j, nu, p) - pairing(b, j, nu, p)) % p for j in y)
        for i, m in gram.items():
            for j, n in gram.items():
                direct[(i - j) % p] += m * n
    check(full == direct == off + ray)
    h, t = len(x), len(y)
    check(sum(ray.values()) <= p * (h * t * t + h * h * t))
    for hist, size in ((r, h), (s, t)):
        cost = sum(m * m for a, m in hist.items() if form(a, nu, p))
        check(cost <= 8 * (size * size * isqrt(size) + size**3 // p))
    for rows, cols in ((x, y), (y, x)):
        reps = Counter(tuple(t * pow(v[0], -1, p) % p for t in v) for v in rows)
        histograms = {v: Counter(pairing(v, c, nu, p) for c in cols) for v in reps}
        mass = sum(reps[v] * sum(i * i for i in histograms[v].values()) for v in reps)
        m, n = len(rows), len(cols)
        check(mass**2 <= n * (p * n * mass + 2 * p * m * m * n * n))
        check(max(0, p * mass - p * p * n * n) ** 2 <= 2 * p**3 * m * m * n**3)
        for u, v in combinations(reps, 2):
            levels = Counter((pairing(u, c, nu, p), pairing(v, c, nu, p)) for c in cols)
            check(max(levels.values()) <= 2 * p)
    return sum(full.values())


def geometry():
    total = [0] * 5
    for p in (3, 5, 7, 11, 13, 17):
        n = p * p * (p - 1)
        pp, nu = parameters(n)
        check(p == pp and parameters(n + 1)[0] > p)
        check(interval(0, p) == 1 and sum(interval(z, p) for z in range(p)) == 1)
        plane = list(product(range(p), repeat=2))
        norm = [(x * x - nu * y * y) % p for x, y in plane]
        counts = Counter(norm)
        check([counts[z] for z in range(p)] == [1] + [p + 1] * (p - 1))
        # The completed-square identity as equality of integer coefficients
        # modulo 1+z+...+z^(p-1), rather than floating complex phases.
        for z in range(1, p):
            for (r, s), q in zip(plane, norm):
                hist = Counter((z * w - r * x + nu * s * y) % p for (x, y), w in zip(plane, norm))
                hist[-q * pow(4 * z, -1, p) % p] += p
                check(all(hist[i] == p + 1 for i in range(p)))
                total[0] += 1
        if p > 11:
            continue
        labels = [label(i, p) for i in range(n)]
        chart = [lift(q, nu, p) for q in labels]
        check(len(set(chart)) == n and all(not form(y, nu, p) for y in chart))
        take = range(n) if p <= 7 else range(0, n, 17)
        for i in take:
            for j in take:
                pair = pairing(chart[i], chart[j], nu, p)
                same_ray = labels[i][1:] == labels[j][1:]
                check((pair == 0) == same_ray)
                check(form(sub(chart[i], chart[j], p), nu, p) == -pair % p)
                check(interval(pair, p) == value(p, nu, i, j))
                total[1] += 1
        for i in (0, n // 3, n - 1):
            x = pin_isometry(chart[i], labels[i], nu, p)
            check(x == (0, 0, 0, 1))
            ys = [pin_isometry(y, labels[i], nu, p) for y in chart]
            check(all(not form(y, nu, p) for y in ys))
            yz = [y for y in ys if y[0]]
            pts = [pinned_point(y, p) for y in yz]
            check(len(set(pts)) == len(pts) == n - (p - 1))
            sel = range(0, len(yz), max(1, len(yz) // 43))
            for j, k in product(sel, repeat=2):
                y, z = yz[j], yz[k]
                w = tuple((a + b - c) % p for a, b, c in zip(y, z, x))
                v1, v2, vt = pts[j]
                w1, w2, wt = pts[k]
                inc = (vt + wt - 2 * (v1 * w1 - nu * v2 * w2)) % p == 0
                check(inc == (form(w, nu, p) == 0))
                total[2] += 1
        for step in (1, 2, 5):
            ix = list(dict.fromkeys((step * j + n // 4) % n for j in range(min(n, 2 * p + 1))))
            iy = list(dict.fromkeys(((step + 2) * j + p) % n for j in range(min(n, p + 4))))
            total[3] += difference_histogram([chart[j] for j in ix], [chart[j] for j in iy], p, nu)
        # Direct incidence variance on a point set from the pinned chart.
        dirs = [(1, x, y) for x, y in plane] + [(0, 1, y) for y in range(p)] + [(0, 0, 1)]
        pt = pts[: min(len(pts), 2 * p + 3)]
        m = len(pt)
        variance = 0
        for a, b, c in dirs:
            hist = Counter((a * u + b * v + c * w) % p for u, v, w in pt)
            variance += sum((p * hist[t] - m) ** 2 for t in range(p))
            total[4] += p
        check(variance == p**4 * m - p * m * m)
    for n in (1, 2, 18, 19, 100, 101):
        z = list(table(n))
        for i in range(n):
            check(sum(1 for x in z[i] if x in (-1, 1)) == n)
            check(z[i] == [z[j][i] for j in range(n)])
        check(z[-1][0] == cone_entry(n, n - 1, 0))
    print("OK  Gauss histograms, pairings, pinned incidences, trace terms, planes:", *total)


def scale(a, c):
    return [[c * x for x in row] for row in a]


def epow(a, k):
    return [[x**k for x in row] for row in a]


def total(a):
    return sum(map(sum, a))


def normsq(a):
    return inner(a, a)


def inv(a):
    m = len(a)
    b = [list(map(F, row)) + [F(i == j) for j in range(m)] for i, row in enumerate(a)]
    for j in range(m):
        k = next(k for k in range(j, m) if b[k][j])
        b[j], b[k] = b[k], b[j]
        b[j] = [z / b[j][j] for z in b[j]]
        for k in range(m):
            if k != j:
                b[k] = [x - b[k][j] * y for x, y in zip(b[k], b[j])]
    return [row[m:] for row in b]


def det(a):
    n = len(a)
    out = 0
    for perm in permutations(range(n)):
        term = 1
        for i, j in enumerate(perm):
            term *= a[i][j] * (-1) ** sum(k > j for k in perm[:i])
        out += term
    return out


def proj(a):
    g = gram(transpose(a))
    q = matmul(matmul(a, inv(g)), transpose(a))
    check(q == transpose(q) and matmul(q, q) == q)
    n, r = len(a), len(a[0])
    check(sum(q[i][i] for i in range(n)) == r)
    # The Cauchy-Binet probabilities have leverage scores as their marginals.
    weights = {ix: det([a[i] for i in ix]) ** 2 for ix in combinations(range(n), r)}
    check(det(g) == sum(weights.values()) and min(weights.values()) > 0)
    for i in range(n):
        check(sum(w for ix, w in weights.items() if i in ix) == q[i][i] * det(g))
    return q


def tsq(a):
    return [[x * y for x in r for y in r] for r in a]


def rectangle_check(m, q, k2, L):
    # M = sqrt(k2)*m. Test the fourth-power version of the local pairing
    # with the actual norms from the two projection factors, before interpolation.
    n = len(m)
    cases = 0
    for size1, size2 in product(range(1, min(n, 4) + 1), repeat=2):
        for start in range(n):
            rows = [(start + j) % n for j in range(size1)]
            cols = [(2 * start - j) % n for j in range(size2)]
            restriction = [[m[i][j] for j in cols] for i in rows]
            s1 = [[1 if x > 0 else -1 for x in row] for row in restriction]
            u2 = sum(dot(m[i], m[i]) for i in rows) * k2 / L
            v2 = L * sum(q[j][j] for j in cols)
            z = k2**2 * inner(s1, restriction) ** 4
            check(z <= normsq(gram(s1)) * normsq(restriction) * k2 * u2 * v2)
            cases += 1
    return cases


def projection_check(u, v):
    n, r = len(u), len(u[0])
    L = F(n, r)
    q = proj(v)
    m = matmul(u, transpose(v))
    check(matmul(m, q) == m and all(x for row in m for x in row))
    k2 = n * L / normsq(m)
    a = scale(gram(m), k2 / L)
    b0 = scale(q, L)
    u2 = scale(tsq(m), k2 / L)
    v2 = scale(tsq(q), L)
    check(gram(u2) == epow(a, 2) and gram(v2) == epow(b0, 2))
    x2 = scale(epow(m, 2), k2)
    check(matmul(u2, transpose(v2)) == x2)
    check(total(x2) == n * L)
    rectangles = rectangle_check(m, q, k2, L)
    # The upper bound before inserting the aggregate fourth moment or constants.
    aw = total(epow(a, 4))
    # Fourth-entry moment of the realization versus the two squared Gram factors.
    check(total(epow(x2, 2)) ** 2 <= aw * total(epow(b0, 4)))
    f2 = normsq(v2)
    w = epow(b0, 2)
    cap = max(max(max(row), sum(row) / L) for row in w)
    for j, row in enumerate(w):
        check(sum(row) == L * b0[j][j])
    levels = []
    for j in range(-24, 5):
        t = F(4) ** j
        e = [[int(t <= z < 4 * t) for z in row] for row in x2]
        if total(e):
            levels.append((t, e))
    check(sum(total(e) for _, e in levels) == n * n)
    cases = 0
    for t, e in levels:
        ev = matmul(e, v2)
        Z = normsq(ev)
        check(Z == inner(gram(transpose(e)), w))
        check(inner(e, x2) == inner(u2, ev))
        check((t * total(e)) ** 4 <= inner(e, x2) ** 4 <= aw * total(e) * f2 * Z)
        # Integer column sums for |m| and the projection weights for the level test.
        ceil_L = (n + r - 1) // r
        for j in range(n):
            rows = [i for i in range(n) if e[i][j]]
            col = [sum(abs(m[i][k]) for i in rows) for k in range(n)]
            top = sum(sorted(col, reverse=True)[:ceil_L])
            lhs = sum(e[i][k] * w[j][k] for i in rows for k in range(n))
            check(lhs * lhs * t <= k2 * dot(col, w[j]) ** 2)
            check(dot(col, w[j]) <= 2 * cap * top)
            cases += 1
    return rectangles, cases


def rational_tests():
    count = nc = nz = 0
    for n, r in ((3, 1), (4, 2), (5, 3), (6, 2), (7, 3), (8, 4), (9, 4)):
        u = [[(i + 1) ** j for j in range(r)] for i in range(n)]
        v = [[(-1) ** (i + j) * (2 * i + 3) ** j for j in range(r)] for i in range(n)]
        for a, b in ((u, v), (v, u)):
            x, y = projection_check(a, b)
            count += 1
            nc += x
            nz += y
    print("OK  rational projection orientations, local rectangles, level columns:", count, nc, nz)


def cutoff():
    # Unnormalized Walsh vectors, rational singular-value ratios. Actual
    # singular values equal lambda times the ratios, with lambda^2 known.
    h = [[1]]
    for i in range(3):
        h = [r + r for r in h] + [r + [-x for x in r] for r in h]
    n = len(h)
    check(gram(h) == [[n * int(i == j) for j in range(n)] for i in range(n)])
    cases = 0
    for ratios in (
        [8, 2, 1],
        [16, 7, 3, 1],
        [16, 12, 4, 2, 1],
        [32, 17, 9, 5, 2, 1],
        [64, 32, 16, 8, 4, 2, 1],
        [128, 64, 32, 16, 8, 4, 2, 1],
    ):
        r = len(ratios)
        L = F(n, r)
        lam2 = n * L / dot(ratios, ratios)
        v = [h[(3 * i + 1) % n] for i in range(n)]
        keep = [int(16 * lam2 * x * x >= L * L) for x in ratios]
        check(0 < sum(keep) < r)

        def make(left, right, multipliers, r=r):
            return [
                [F(sum(a[j] * b[j] * multipliers[j] for j in range(r)), n) for b in right]
                for a in left
            ]

        main = [x * b for x, b in zip(ratios, keep)]
        m = make(h, v, ratios)
        plus = make(h, v, main)
        ff, gg = make(h, h, main), make(v, v, main)
        check(all(x for row in m for x in row))
        check(lam2 * normsq(m) == n * L)
        check(16 * lam2 * (normsq(m) - normsq(plus)) <= n * L)
        base = sum(abs(x) for row in m for x in row)
        mask = [[int(4 * abs(x) * lam2 * base >= n * L) for x in row] for row in m]
        check(4 * lam2 * inner(epow(m, 2), mask) >= 3 * n * L)
        check(4 * lam2 * inner(epow(plus, 2), mask) >= n * L)
        check(total(epow(plus, 4)) ** 2 <= total(epow(ff, 4)) * total(epow(gg, 4)))
        for g, vec in ((ff, h), (gg, v)):
            a = scale(make(vec, vec, [x * x for x in ratios]), lam2 / L)
            check(256 * total(epow(a, 4)) >= lam2**2 * total(epow(g, 4)))
        cases += 1
    print("OK  exact singular-value cutoff examples:", cases)


def circuits():
    # Literal lists include negations and repetitions. A shifted tie has
    # the same sign convention as the original non-strict comparison.
    words = list(product((0, 1), repeat=2))
    choices = [(), (1,), (-2,), (1, 2), (1, -1, 2), (2, 2, 2, -1)]

    def score(x, literals):
        return sum(x[abs(j) - 1] == int(j > 0) for j in literals)

    n = 0
    for f, g in product(choices, repeat=2):
        for cut in range(2 + len(f) + len(g)):
            grid = [[score(x, f) + score(y, g) - cut for y in words] for x in words]
            z = [[int(w >= 0) for w in row] for row in grid]
            check(len(set(map(tuple, z))) <= len(f) + 1)
            check(len(set(map(tuple, transpose(z)))) <= len(g) + 1)
            check(
                all(
                    (2 * v - 1) * (2 * w + 1) > 0 for rr, ss in zip(z, grid) for v, w in zip(rr, ss)
                )
            )
            n += 1
    print("OK  literal-count tables and strict tie shifts:", n)


def run_checks():
    endpoint_checks()
    shared_exponents()
    shared_columns()
    weighted_rays()
    uniform_checks()
    rational_tests()
    cutoff()
    circuits()
    mask_tests()
    geometry()
    rng = Random(129)
    powers()
    frames()
    affine_planes_3()
    gauss_checks()
    cone_checks(rng)
    walsh_checks(rng)
    algorithms(rng)
    for p in (3, 5):
        projective_design(p)
    for p in (3, 5, 7):
        finite_chart(p)
    for p in (3, 5, 7, 11):
        cone_test(p)
    print("projective design, chart, shear, Gauss histograms and cone identities OK")
    shifted_examples()
    exponent_checks()
    trimming_checks()
    trace_checks()
    print("projection, fourth/sixth traces and restricted overlaps OK")
    incidence_blocks()
    encoding_checks()
    print("three-layer encoding, digit sandwich and trigonometric certificate OK")
    pivot_and_count_checks()
    print("pivot system, example graph and entropy budgets OK")
    specialization_checks()
    print("dyadic exponents, height budgets and 3x3 rigidity (9,4,1,0) OK")
    print("All finite checks passed. Asymptotic theorems are not tested by enumeration.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    commands = [
        ("cone", cone_entry, "shifted field table S with prime search"),
        ("filled", lambda n, i, j: cone_entry(n, i, j, True), "sheared filling T^1"),
        ("entry", uniform_entry, "advice-free Walsh algorithm"),
        ("search", search_entry, "unshifted single-prime table with Bertrand search"),
        ("field", field_entry, "unshifted table with supplied odd prime and nonsquare"),
        (
            "dyadic",
            dyadic_entry,
            "dense near-unit dyadic for S as sign, 1, exponent in hexadecimal",
        ),
    ]
    for name, _, description in commands:
        labels = ("P", "NU", "ROW", "COL") if name == "field" else ("N", "ROW", "COL")
        group.add_argument(
            *(["--entry", "--uniform"] if name == "entry" else ["--" + name]),
            nargs=len(labels),
            type=int,
            metavar=labels,
            help=description,
        )
    group.add_argument("--table", type=int, metavar="N", help="print the shifted field table")
    args = parser.parse_args()
    if args.table is not None:
        if args.table < 1:
            parser.error("order must be positive")
        for row in table(args.table):
            print(" ".join(map(str, row)))
        return
    for name, fn, _ in commands:
        values = getattr(args, name)
        if values is not None:
            try:
                result = fn(*values)
            except ArithmeticError as exc:
                parser.error(str(exc))
            if name == "dyadic":
                print(result[0], result[1], hex(result[2]))
            else:
                print(result)
            return
    run_checks()


if __name__ == "__main__":
    main()
