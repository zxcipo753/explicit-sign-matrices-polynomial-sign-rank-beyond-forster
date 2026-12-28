# Hereditary Sign-Rank and Rigidity of Explicit Sign Matrices

Qian Peng and Peiwei Wu · December 28, 2026 · v3.1.0  
Corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Entry algorithms and finite checks](verify.py) · [Zenodo concept](https://doi.org/10.5281/zenodo.25706751)

## What the construction guarantees

Theorem 1 gives a deterministic sign matrix of every sufficiently large order $N$. Fix $0<\eta\le1$ and select any $s$ rows and any $s$ columns with $s\ge\eta N$. All the bounds below hold simultaneously over these restrictions. The exponent is exactly

$$
\alpha=\frac{31}{60}+\frac{1}{30000}=\frac{5167}{10000}=0.5167.
$$

The construction leaves $(1+o(1))N^{5/3}$ prescribed incidence positions free. Every assignment of signs to them gives the following guarantees.

| Question on the selected square | Guarantee |
| --- | --- |
| What rank is necessary to realize all strict signs? | At least $sN^{-0.4833}$, hence at least $\eta N^\alpha$. |
| What if a further $sN^{0.4827}/4$ signs are flipped arbitrarily? | Sign-rank at least $(3s/4)N^{-0.4833}$. |
| How many values must be changed to reduce ordinary rank to $r$ before the additional flips? | At least $C_\eta s^2/(r+1)$ for $0\le r\le c_\eta s$, even with arbitrary complex replacements. |

Both sign-rank inequalities also apply for $1\le s<\eta N$ with the displayed dependence on $s$. A sixth trace estimate and a projection onto the realization's row space give the gain over the fourth-moment exponent $31/60$.

**The fixed-linear-rank problem for deterministic pure signs remains open here.** The ordinary rigidity bound is superlinear for $r=o(N)$ and only linear at a fixed positive fraction in its range. Theorem 3 transfers any sign input's rigidity to an output of triple the order at the same numerical rank. The quadratic bound at a fixed rank fraction for dense completions requires random free signs.

## Entry models

| Construction | Cost per entry | Sign-rank scope |
| --- | --- | --- |
| Single field, with prime search | Polynomial in $N$ | Theorem 1 on every large square |
| Same field table with prime and nonsquare supplied | Polynomial in $\log(2N)$ | Same bound for the table |
| Walsh construction without advice | Polynomial in $\log(2N)$ | Theorem 4 gives $\Omega(N^{1/2+1/71})$ for the whole matrix at every order |

The explicit sheared filling uses a row sum. The baseline field table and mask membership test only need arithmetic once the field parameters are known. The separate Walsh family on two $n$-bit inputs belongs to P-uniform $\mathrm{TC}^0$. Corollary 5 requires at least $2^{(1/2+2/141-o(1))n}$ ordinary majorities of polynomial fan-in under one real threshold.

## Dyadic magnitudes

Theorem 2 preserves any prescribed signs. With all magnitudes variable, every square of every order $s$ has real and complex rigidity exactly $(s-r)^2$ for all $0\le r\le s$. The two magnitude choices are $2^{-E}$ and $1+2^{-E}$. For $m$ variable entries the exact construction uses $O(m^2\log(2m)+\log(2N))$ bits per exponent. The expanded denominator has $E+1$ bits, which can be exponentially many. With only the incidence positions variable one instead obtains $\Theta_{\eta,c}(N^{5/3})$ rigidity at rank $\lfloor cs\rfloor$ on every large square for fixed $0<c<1$.

## Reproduction

Use Tectonic and Python 3.8 or later. The verifier needs only the standard library. Run from this directory.

~~~sh
tectonic main.tex
OMP_NUM_THREADS=1 python3 -I -B verify.py
~~~

The script uses exact fractions, integer histograms, sparse polynomials and reproducible finite samples. It recomputes the moment exponents, tests the projection on a non-tight column example, enumerates 11,277 small flip supports, and checks examples of the incidence masks, Walsh blocks, entry rules, three-row decoding and pivot systems. For each dyadic convention it checks a three-by-three determinant and all 130 supports of at most three edits against untouched cycles. These tests give the example rigidity sequence $(9,4,1,0)$. The proofs establish the general inequalities and asymptotic probability estimates.

A successful run exits with status zero and ends with

~~~text
All finite checks passed. Asymptotic theorems are not tested by enumeration.
~~~

## Evaluating entries

Indices are zero-based. At order 100 the first two commands show a single incidence at which the sheared filling changes the sign from $-1$ to $+1$.

~~~sh
python3 -I -B verify.py --cone 100 0 5
python3 -I -B verify.py --filled 100 0 5
python3 -I -B verify.py --entry 32768 4096 4096
python3 -I -B verify.py --search 32768 2 4101
python3 -I -B verify.py --field 31 3 2 5
python3 -I -B verify.py --dyadic 2 0 1
~~~

The first two commands use the shifted interval. The next three retain the unshifted Walsh, prime-search and supplied-field interfaces and return $-1$, $+1$ and $+1$. The supplied-field command assumes a valid odd prime and nonsquare. The last command returns the sign, the constant 1 and the exponent $E$ in hexadecimal for a dense entry of magnitude $1+2^{-E}$ with the baseline cone signs.

The functions `pure_sign_square`, `partial_array`, `transfer` and `dyadic_descriptions` generate full finite examples. Use small orders for dense rational descriptions.

[Citation metadata](CITATION.cff) · [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
