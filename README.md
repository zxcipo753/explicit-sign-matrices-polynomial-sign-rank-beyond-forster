# Explicit Sign-Rank via Rectangles and Opposite Corners

**Qian Peng and Peiwei Wu**  
Version 2.0.0 · December 28, 2026  
Corresponding author — Qian Peng, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Verification code](verify.py)

The paper constructs symmetric regular sign matrices with real sign-rank above the square root of their order by a fixed power. A realization must have the prescribed strict signs at every entry. Its magnitudes and precision are unrestricted.

## Results

The table gives the gain $c$ in the exponent $1/2+c$. The middle column allows constant factors and a fixed power of $\log(2N)$ in the denominator. The last column gives selected gains for the inequality $\mathrm{sr}(S_N)\ge N^{1/2+c}$ at all sufficiently large admissible orders.

| Family and entry computation | Gain up to logarithms | Gain without losses |
| --- | ---: | ---: |
| All orders, deterministic | $1/6260$ | $1/6300$ |
| $N=p^2-1$ for primes $p\equiv3\pmod4$, deterministic | $1/176$ | $1/180$ |
| All orders with $O(\log N)$ bits of advice | $1/176$ | $1/180$ |
| Earlier one-dimensional quadratic phase, Appendix A | $1/21978$ | $1/22000$ |

In the first three rows an entry takes time polynomial in $\log(2N)$ with the indicated information. The unweighted operator norm is $O(\sqrt N\log(2N))$. All row and column sums are zero for even $N$ and equal to a common sign for odd $N$. The larger gain at arbitrary orders uses a supplied prime and nonsquare.

- **Sections 2–4** derive the moment inequality and count rectangles by covering the grid at each end of a diagonal.
- **Sections 5–7** prove the character bounds, evaluate every ordered pair of energy terms and give the entry and bordering algorithms.
- **Section 8** gives a P-uniform polynomial-size MOD₃ of ANDs of literals with sign-rank at least $2^{(1/2+1/6260-o(1))n}$ for $n$ bits per party. Exact balance uses additional constant depth. The threshold-of-majority gate bound assumes ordinary majorities of polynomial fan-in.
- **Section 9** proves that the single-scale and multiscale estimates can certify exponents up to $7/12$ and $3/5$, respectively. The actual sign-ranks can be larger.

## Verify the release

Run these commands from the release directory. The verifier uses only the Python standard library and was tested with Python 3.9.6. It reads no input files and requires no network access.

~~~sh
python3 -I -B verify.py
python3 -I -B -O verify.py
shasum -a 256 -c SHA256SUMS.txt
~~~

Both Python runs should exit with status 0 and produce identical output ending in

~~~text
PASS: finite controls and exact loss arithmetic only.
~~~

The verifier checks the rational exponents, all 511 nonempty three-by-three bipartite graphs, 531 energy and opposite-point examples, 64 regular extensions and the binary encoding lengths through 199 bits. It also checks exact Gram powers 2 and 32 for the trace character at field orders 3 and 27, respectively.

**Grid coverage (P2-01).** The direct comparison now includes five-element sets. For each grid the verifier compares the count from the ratio histogram with a determinant test on every unordered triple of distinct grid points, weighted by six. It counts a case only after the comparison passes and requires exactly 142 comparisons. The field orders 3, 5 and 7 contribute 4, 26 and 112 cases respectively, including all 22 five-element sets.

The finite examples test identities and calculations. The proofs of the asymptotic statements are in the paper. The checksum manifest covers the citation file, this guide, the PDF, the LaTeX source and the verifier.

## Rebuild the paper

The bibliography and diagram are embedded in the source. To reproduce the offline build with Tectonic 0.17.0 and a populated TeX cache, write to a separate directory so that the release PDF remains available for comparison.

~~~sh
mkdir -p ../build
SOURCE_DATE_EPOCH=1798459200 tectonic --only-cached --outdir ../build main.tex
~~~

## Citation and license

[CITATION.cff](CITATION.cff) describes the software release. [Zenodo metadata](.zenodo.json) describes the accompanying preprint. This release uses the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).
