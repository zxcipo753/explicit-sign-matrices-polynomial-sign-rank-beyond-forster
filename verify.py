#!/usr/bin/env python3
"""Exact finite checks for the sign-rank construction.

Run with python3 -I -B verify.py or python3 -I -B -O verify.py.
The tests use the standard library and selected small fields. The asymptotic
bounds and the running time of the uniform algorithm are proved in the paper.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def sign(b):
    return 1 - 2 * (b & 1)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def check_indices():
    """Check the field-size jumps and the one-based binary label convention."""
    for n in range(1, 10001):
        q, m = 3, 1
        while q <= n:
            q *= 9
            m += 2
        check(q == pow(3, m) and m % 2 == 1, "odd extension degree")
        check(q // 9 <= n < q <= 9 * n, "minimal admissible field size")
        k = isqrt(n - 1) + 1
        check(q <= 9 * k * k and k * k <= 4 * n and k <= n, "rectangle size")
        if n > 1 and (n & (n - 1)) == 0:
            bits = n.bit_length() - 1
            for value in range(n):
                label = f"{value:0{bits}b}"
                index = 1 + int(label, 2)
                check(len(label) == bits and 1 <= index <= n, "binary label")
                digits = [(index // pow(3, j)) % 3 for j in range(m)]
                check(
                    any(digits) and sum(d * pow(3, j) for j, d in enumerate(digits)) == index,
                    "nonzero field coordinate vector",
                )
    print("Indexing | orders 1 through 10000 and binary labels through 13 bits")


def sign_cut(H, k):
    """Exact D_k by enumerating the signed row support and optimizing columns."""
    n = len(H)
    best = 0
    for rows in combinations(range(n), k):
        for signs in product((-1, 0, 1), repeat=k):
            vals = [abs(sum(a * H[i][j] for i, a in zip(rows, signs))) for j in range(n)]
            best = max(best, sum(sorted(vals, reverse=True)[:k]))
    return best


def sign_fourth():
    # Stacks of orthogonal pairs give isotropic frames without numerical scaling.
    for n in (2, 4, 6, 8):
        k = isqrt(n - 1) + 1
        u = [
            w
            for x, y in [(5, 0), (3, 4), (4, 3), (3, -4)][: n // 2]
            for w in ((x, y), (-y, x))
        ]
        v = [(5, 12), (-12, 5), (12, 5), (5, -12), (12, -5), (5, 12), (-5, -12), (-12, 5)][:n]
        check(
            all(dot(x, x) == 25 for x in u) and all(dot(y, y) == 169 for y in v),
            "unit frames",
        )
        check(
            [sum(x[i] * x[j] for x in u) for i, j in product(range(2), repeat=2)]
            == [25 * n // 2, 0, 0, 25 * n // 2],
            "radial normalization",
        )
        M = [[dot(x, y) for y in v] for x in u]  # denominator 65
        X = [list(map(abs, row)) for row in M]
        check(min(map(min, X)) > 0 and max(map(max, X)) <= 65, "strict signs")
        H = [
            [(1 if M[i][j] > 0 else -1) * (1 + (i * j + j) % 2) for j in range(n)]
            for i in range(n)
        ]
        D = sign_cut(H, k)
        b2 = max(sum(abs(dot(row, col)) for col in H) for row in H)
        b = isqrt(b2 - 1) + 1  # upper bound from the Gram row sums
        for I in combinations(range(n), k):
            for J in combinations(range(n), k):
                check(
                    3 * sum(X[i][j] for i in I for j in J) <= 7 * 65 * D,
                    "local mass, using sinh(pi/2) < 7/3",
                )
        d = list(map(sum, X))
        e = list(map(sum, zip(*X)))
        signed = sum(pow(dot(x, y), 2) for x in M for y in M)
        unsigned = sum(pow(dot(x, y), 2) for x in X for y in X)
        check(
            pow(n, 4) * pow(65, 4) <= 8 * signed <= 8 * unsigned, "fourth moment from rank 2"
        )
        total = 0
        for i, j in product(range(n), repeat=2):
            t = sum(X[a][j] * X[i][c] * X[a][c] for a, c in product(range(n), repeat=2))
            check(
                3 * k * k * t <= 7 * D * 65 * (65 * k + d[i]) * (65 * k + e[j]),
                "weighted neighborhoods",
            )
            total += X[i][j] * t
        check(
            total == unsigned
            and 3 * k * k * total <= 7 * D * n * b * pow(b + k, 2) * pow(65, 4),
            "closing the four-cycle",
        )
    print("Frames | exact signed cuts and fourth moments, orders 2, 4, 6, 8")


class TernaryField:
    """Small fields only. Exhaustive primitive-polynomial search is a test fixture."""

    def __init__(self, m):
        self.m = m
        q = self.q = pow(3, m)
        digits = [[(x // pow(3, i)) % 3 for i in range(m)] for x in range(q)]
        add = self.add = [
            [
                sum(
                    (a + b) % 3 * pow(3, i)
                    for i, (a, b) in enumerate(zip(digits[x], digits[y]))
                )
                for y in range(q)
            ]
            for x in range(q)
        ]
        self.neg = [add[x][x] for x in range(q)]
        for tail in range(1, q):
            # T^m = tail in the quotient of the polynomial ring.
            seen = set()
            powers = []
            x = 1
            while x and x not in seen:
                seen.add(x)
                powers.append(x)
                x = add[3 * x % q][(0, tail, self.neg[tail])[3 * x // q]]
            if x == 1 and len(powers) == q - 1:
                break
        else:
            raise AssertionError("no primitive polynomial")
        # Every nonzero residue is a power of a unit, so this is a field.
        self.powers = powers
        self.log = {x: i for i, x in enumerate(powers)}
        mul = self.mul = [
            [
                0 if not x * y else powers[(self.log[x] + self.log[y]) % (q - 1)]
                for y in range(q)
            ]
            for x in range(q)
        ]
        tr = self.tr = []
        for x in range(q):
            a, y = 0, x
            for _ in range(m):
                a = add[a][y]
                y = mul[mul[y][y]][y]
            check(y == x and 0 <= a <= 2, "trace target and Frobenius")
            tr.append(a)
        check([tr.count(i) for i in range(3)] == [q // 3] * 3, "nonzero trace functional")
        self.sq = [mul[x][x] for x in range(q)]
        self.phase = [tr[add[self.sq[x]][x]] for x in range(q)]


def sign_walks():
    # Every nonempty bipartite graph on two labelled sets of size three.
    # Work with the slope 2 in F_3. Walks are allowed to repeat vertices.
    R = 3
    for mask in range(1, 1 << (R * R)):
        edges = {(i, j) for i, j in product(range(R), repeat=2) if mask >> (R * i + j) & 1}
        Z = {(x + 2 * y) % 3 for x, y in edges}
        delta = F(len(edges), R * R)
        theta = pow(delta, 6) / 10000
        nbr = {x: {y for a, y in edges if a == x} for x in range(R)}
        left = {x for x in range(R) if len(nbr[x]) >= delta * R / 2}
        poor = {
            (x, y) for x, y in product(left, repeat=2) if len(nbr[x] & nbr[y]) < theta * R
        }
        opts = [{x for x in left if y in nbr[x]} for y in range(R)]
        good = [
            U
            for U in opts
            if len(U) >= delta * R / 4
            and sum((x, y) in poor for x, y in product(U, repeat=2))
            <= 4 * theta * R * R / delta
        ]
        check(good, "popular neighborhood")
        for U in good:
            B = {y for y in range(R) if sum(y in nbr[x] for x in U) >= pow(delta, 2) * R / 16}
            A = {x for x in U if sum((x, z) in poor for z in U) <= pow(delta, 2) * R / 32}
            check(
                len(A) >= delta * R / 8 and len(B) >= pow(delta, 2) * R / 16, "large subsets"
            )
            union = set()
            chosen = set()
            for a, b in product(A, B):
                walks = [(x, y) for x in U if b in nbr[x] for y in nbr[x] & nbr[a]]
                vals = {((a + 2 * y) % 3, (x + 2 * y) % 3, (x + 2 * b) % 3) for x, y in walks}
                t = (a + 2 * b) % 3
                check(
                    len(vals) == len(walks) >= pow(delta, 2) * theta * pow(R, 2) / 32,
                    "endpoint walk encoding",
                )
                check(
                    all({i, j, k} <= Z and (i - j + k) % 3 == t for i, j, k in vals),
                    "alternating sum",
                )
                if t not in chosen:
                    check(vals.isdisjoint(union), "disjoint sum witnesses")
                    union.update(vals)
                    chosen.add(t)
            check(
                len(chosen) * pow(delta, 2) * theta * pow(R, 2) / 32
                <= len(union)
                <= pow(len(Z), 3),
                "walk counting",
            )
    print("Incidences | three-step walk encoding on 511 nonempty 3 by 3 graphs")


def sign_subfields(L):
    # In this loop g[t] is the numerator |A - tA| before division by |A|.
    q, add, mul, neg = L.q, L.add, L.mul, L.neg
    if q == 9:
        # At even extension degree the 3 by 3 subplane gives q^(3/2) incidences.
        inc = sum(add[mul[m][x]][c] == y for m, c, x, y in product(range(3), repeat=4))
        check(inc == 27, "subplane saturates incidence estimate")
    subsets = 0
    for size in range(2, min(5, q) + 1):
        for A in combinations(range(q), size):
            g = [
                len({add[x][neg[mul[t][y]]] for x, y in product(A, repeat=2)})
                for t in range(q)
            ]
            diff = {add[x][neg[y]] for x, y in product(A, repeat=2)}
            ratios = {mul[x][L.powers[-L.log[y]]] for x in diff for y in diff if y}
            for t in range(q):
                if t:
                    check(g[t] == g[L.powers[-L.log[t]]], "inverse rule")
                if t not in ratios:
                    check(g[t] == size * size, "ratio-set injectivity")
                if 2 * g[t] <= pow(size, 2):
                    check(sum(v <= g[t] for v in g) <= 2 * g[t], "scalar count")
                for z in range(q):
                    check(g[mul[t][z]] * size <= g[t] * g[z], "multiplication rule")
                    for w in (z, neg[z]):
                        check(
                            g[add[t][w]] * pow(size, 6) <= g[t] * g[z] * pow(g[1], 5),
                            "sum and difference rules",
                        )
            subsets += 1
    print("Scalars | field", q, "| scalar and collision tests on subsets", subsets)


def sign_line_counts(L, A):
    add, neg, sq, q, k = L.add, L.neg, L.sq, L.q, len(A)
    r = Counter(
        (add[add[x][y]][z], add[add[sq[x]][sq[y]]][sq[z]]) for x, y, z in product(A, repeat=3)
    )
    # The slope -2s is s in characteristic three.
    lines = Counter(
        (add[x][y], add[sq[add[x][y]]][add[sq[x]][sq[y]]]) for x, y in product(A, repeat=2)
    )
    check(max(lines.values()) <= 2 and max(r.values()) <= 2 * k, "pair multiplicities")
    r2 = Counter()
    for (s, t), mult in lines.items():
        for u in range(q):
            if add[u][neg[s]] in A:
                v = add[sq[u]][add[L.mul[s][u]][t]]
                r2[u, v] += mult
    check(r == r2 and sum(r.values()) == pow(k, 3), "sheared line counts")
    head = r.most_common(q)
    top = sum(n for _, n in head)
    top_squares = sum(n * n for _, n in head)
    ss = sum(n * n for n in r.values())
    check(top_squares <= 2 * k * top, "sum of squares of the largest counts")
    check(
        q * (ss - top_squares) <= top * (pow(k, 3) - top),
        "sum of squares of the remaining counts",
    )
    check(q * ss <= (q * 2 * k + pow(k, 3)) * top, "top and tail")
    pairs = Counter((add[x][y], add[sq[x]][sq[y]]) for x, y in product(A, repeat=2))
    nu = Counter()
    for (x, y), a in pairs.items():
        for (u, v), b in pairs.items():
            nu[add[x][neg[u]], add[y][neg[v]]] += a * b
    energy = sum(n * n for n in nu.values())
    check(sum(nu.values()) == pow(k, 4) and energy <= k * k * ss, "normalized convolution")
    return nu, energy


def sign_moment(L, A, B):
    add, mul, tr, sq, q, k = L.add, L.mul, L.tr, L.sq, L.q, len(A)
    nu, ea = sign_line_counts(L, A)
    rho, eb = sign_line_counts(L, B)

    # Squared modulus of a + b*omega + c*omega^2 for a primitive cube root.
    def norm(a, b, c):
        return pow(a - c, 2) - (a - c) * (b - c) + pow(b - c, 2)

    moment = 0
    for (u, v), count in rho.items():
        coeff = [0] * 3
        for x in A:
            coeff[tr[add[mul[x][u]][mul[sq[x]][v]]]] += 1
        moment += count * pow(norm(*coeff), 2)
    if q <= 27:
        coeff = [0] * 3
        for (x, y), a in nu.items():
            for (u, v), b in rho.items():
                coeff[tr[add[mul[x][u]][mul[y][v]]]] += a * b
        check(
            coeff[1] == coeff[2] and coeff[0] - coeff[1] == moment,
            "exact character expansion",
        )
    check(pow(moment, 2) <= q * q * ea * eb, "plane Fourier bound")
    for a, b in [
        (lambda i: 1, lambda j: 1),
        (sign, lambda j: (j % 3) - 1),
        (lambda i: (i % 3) - 1, lambda j: sign(j // 2)),
    ]:
        coeff = [0] * 3
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                h = L.phase[mul[x][y]]
                check(h == tr[add[mul[x][y]][mul[sq[x]][sq[y]]]], "parabola phase")
                coeff[h] += a(i) * b(j)
        check(pow(norm(*coeff), 8) <= pow(k, 24) * moment, "two fourth powers with weights")


def sign_spectral(L):
    q, n = L.q, L.q - 1
    g = [2 if L.phase[x] == 0 else -1 for x in L.powers]
    # trace((H H^T)^k) = n times the constant term of the k-fold
    # cyclic convolution of g's autocorrelation. No approximate eigenvalues.
    c = [sum(g[i] * g[(i + h) % n] for i in range(n)) for h in range(n)]
    k = 1
    while n * c[0] > pow(16 * q, k) and k < 64:
        c = [sum(c[i] * c[(h - i) % n] for i in range(n)) for h in range(n)]
        k *= 2
    check(0 < n * c[0] <= pow(16 * q, k), "full operator bound")
    print(
        "Phase and spectrum | field", q, "| spectral trace power", k, "| exact phase checks"
    )


def sign_euler(L):
    # For base F_3 the two multiplicative characters are real. Work exactly
    # in Z[omega] with omega^2 + omega + 1 = 0.
    def plus(x, y):
        return x[0] + y[0], x[1] + y[1]

    def times(x, y):
        a, b = x
        c, d = y
        return a * c - b * d, a * d + b * c - b * d

    def scale(k, x):
        return k * x[0], k * x[1]

    def root(h):
        return [(1, 0), (0, 1), (-1, -1)][h % 3]

    for parity_chi, eps in product((0, 1), (-1, 1)):
        coeffs = [(1, 0)]
        for k in range(1, 5):
            acc = (0, 0)
            for a in product(range(3), repeat=k):
                if a[-1] == 0:
                    continue
                weight = sign(parity_chi * ((pow(-1, k) * a[-1]) % 3 == 2))
                phase = eps * (pow(a[0], 2) - 2 * (a[1] if k >= 2 else 0) - a[0])
                acc = plus(acc, scale(weight, root(phase)))
            coeffs.append(acc)
        check(coeffs[3:] == [(0, 0)] * 2, "Euler coefficients")
        sums = [(0, 0)]
        for j in range(1, L.m + 1):
            z = scale(j, coeffs[j])
            for i in range(1, j):
                z = plus(z, scale(-1, times(sums[i], coeffs[j - i])))
            sums.append(z)
        actual = (0, 0)
        for i, x in enumerate(L.powers):
            # Norm of a generator to F_3 is -1.
            actual = plus(actual, scale(sign(parity_chi * i), root(eps * L.phase[x])))
        check(actual == sums[L.m], "Euler logarithm vs extension sum")


def test_signrank():
    check_indices()
    sign_fourth()
    sign_walks()
    sign_exponents()
    for m in (1, 2, 3, 5):
        L = TernaryField(m)
        if m == 3:
            sign_rectangles(L)
        if m <= 2:
            sign_subfields(L)
        if m <= 3:
            sign_euler(L)
        if m % 2:
            k = isqrt(L.q - 2) + 1
            for A, B in [
                (list(range(1, k + 1)), L.powers[:k]),
                (L.powers[-k:], L.powers[::2][:k] if L.q > 3 else L.powers),
            ]:
                check(len(set(A)) == len(set(B)) == k, "supports")
                sign_moment(L, A, B)
            sign_spectral(L)
    h = F(1, pow(10, 6))
    check(
        2 - 246 * h > 1 + 19201 * h
        and 1 - 123 * h > F(2, 3)
        and 1 + 7081 * h < 2
        and 19200 * h < 1 - 27 * h,
        "subfield contradictions",
    )
    gain = h / 2 / 16 / 3
    check(gain == F(1, 96000000), "exponent budget")
    check(gain - F(1, 100000000) == F(1, 2400000000), "absorption of the constant")
    print("Character sums | Euler recurrence over F_3 through degree 3")
    print("Exponents | gain", gain, "| stated gain", F(1, 100000000))


def sign_rectangles(L):
    # Exhaustive signed cuts for initial principal submatrices of the
    # actual witness. Columns are optimized exactly after fixing the rows.
    results = []
    for n in (3, 5, 9, 10, 16):
        k = isqrt(n - 1) + 1
        H = [
            [2 if L.phase[L.mul[x][y]] == 0 else -1 for y in range(1, n + 1)]
            for x in range(1, n + 1)
        ]
        d = sign_cut(H, k)
        if n <= 5:
            # Independent two-sided enumeration.
            vecs = [v for v in product((-1, 0, 1), repeat=n) if sum(map(abs, v)) <= k]
            check(
                d
                == max(
                    dot(a, [dot(row, b) for row in H]) for a, b in product(vecs, repeat=2)
                ),
                "cut optimization",
            )
        results.append((n, k, d))
    check(
        results == [(3, 2, 8), (5, 3, 14), (9, 3, 14), (10, 4, 24), (16, 4, 24)],
        "field 27 signed cuts",
    )
    print("Rectangles | (order, side, signed cut norm) over F_27", results)


def sign_exponents():
    # Losses are in units of h on the sqrt(q) scale. A size lower bound
    # s^(1-b*h) is encoded by a positive loss b.
    grid = 3 * 3 + 2
    pairs = grid + 1
    density = pairs + 2
    subset = 2 * density - 1
    sums = 8 * density + 1
    differences = 2 * sums + subset
    joint = 4 * subset + 2
    slopes = grid + joint + 2
    overlap = joint + 1
    base = 2 * differences + sums + 2 * overlap
    ratio = base + sums + subset
    check(
        (density, subset, sums, differences, slopes, base, ratio)
        == (14, 27, 113, 253, 123, 841, 981),
        "incidence loss propagation",
    )
    check(differences + subset <= 300 and ratio + subset <= 1020, "scalar losses")
    quotient = 2 * (2 * 1020 + 5 * 300)
    double = 2 * quotient + 5 * 300
    final = 2 * 1020 + double + 5 * 300
    check((quotient, double, final) == (7080, 15660, 19200), "ring growth losses")


if __name__ == "__main__":
    test_signrank()
    print("PASS | finite checks only")
