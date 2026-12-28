# Explicit Matrices with Sign-Rank $\Omega(N^{1/2+1/71})$ via Elliptic Cones

Qian Peng and Peiwei Wu · December 28, 2026 · v3.0.0  
Corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Entry algorithms and finite checks](verify.py)

## Theorem 1

A single deterministic algorithm without advice computes, for every integer $N\ge1$, the entries of an $N\times N$ sign matrix $U_N$ of real sign-rank at least $cN^{1/2+1/71}$, for an absolute constant $c>0$, in time polynomial in $\log(2N)$ per entry. On binary inputs $N,i,j$ with $0\le i,j<N$ it uses $O(\log(2N))$ work bits. For some absolute $C>0$,

$$
\operatorname{sr}(U_N)\gtrsim \frac{N^{1/2+2/141}}{(\log(2N))^C}.
$$

Real sign-rank minimizes rank over all real matrices with the prescribed strict signs. The entries of a realization have no precision or margin constraint.

| Entry model at every order | Bound with logarithmic loss | Log-free lower bound |
| --- | --- | --- |
| Deterministic, no advice, polynomial time in $\log(2N)$ | $\Omega(N^{1/2+2/141}/(\log(2N))^C)$ | $\Omega(N^{1/2+1/71})$ |
| Prime and nonsquare supplied, polynomial time in $\log(2N)$ | $\Omega(N^{31/60}/(\log(2N))^{3/2})$ | $\Omega(N^{1/2+1/61})$ |
| Uniform search in polynomial time in $N$ | $\Omega(N^{31/60}/(\log(2N))^{3/2})$ | $\Omega(N^{1/2+1/61})$ |

Theorem 2 uses the sign of a half-interval test on $abQ(u-v)$ for $Q(u)=u_1^2-\nu u_2^2$ over an odd prime field. The uniform algorithm uses a Walsh matrix to combine candidate moduli. Row indices specify both the modulus and the coefficient. The proof selects a large square of valid field rows, while entry evaluation requires only integer arithmetic and parity.

For $N=2^n$ the uniform function on two $n$-bit inputs lies in P-uniform $\mathrm{TC}^0$. Corollary 3 gives a lower bound of $2^{(1/2+2/141-o(1))n}$ bottom gates for $\mathrm{THR}\circ\mathrm{MAJ}$ with ordinary majorities of polynomial fan-in. Arbitrary real weights are allowed at the top.

## How v3.0.0 supersedes the earlier bounds

The elliptic-cone family improves the sign-rank exponents of v1.0.0 and v2.0.0. The v1.0.0 uniform exponent was $1/2+10^{-8}$. The v2.0.0 exponent $91/180=1/2+1/180$ applied at the specified prime orders or with advice at arbitrary orders. Its uniform all-order exponent was $1/2+1/6300$. The new uniform exponent $1/2+1/71$ exceeds even $91/180$ and holds with an absolute prefactor for every order. These bounds concern new matrices. The uniform rule can be made symmetric and balanced by a fourfold enlargement.

## Reproduction

Use Python 3.9 or later with the standard library. From the release directory, run

~~~sh
OMP_NUM_THREADS=1 python3 -I -B verify.py
shasum -a 256 -c SHA256SUMS.txt
~~~

The verifier recomputes all three columns of gains using exact fractions. It checks a rational frame, affine planes over the field of order three, finite incidence and character identities, strips, weighted Walsh blocks and entry algorithms. The asymptotic sign-rank bounds are analytic. A successful run exits with status zero and ends with

~~~text
All finite checks passed. Asymptotic theorems are not tested by enumeration.
~~~

The following zero-based examples return $-1$, $1$ and $1$, respectively.

~~~sh
python3 -I -B verify.py --entry 32768 4096 4096
python3 -I -B verify.py --search 32768 2 4101
python3 -I -B verify.py --field 31 3 2 5
~~~

The first command uses Theorem 1. The second finds the single-prime parameters for the requested order. The third takes an odd prime, a nonsquare and two indices below $(p-1)p^2$. It assumes the supplied field parameters are valid.

To rebuild the self-contained paper separately from the checksummed PDF, run

~~~sh
mkdir -p ../build
tectonic --outdir ../build main.tex
~~~

[Citation metadata](CITATION.cff) · [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
