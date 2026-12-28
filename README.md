# Explicit Matrices with Sign-Rank a Fixed Power Above the Square Root

Qian Peng and Peiwei Wu  
December 28, 2026 · Version 1.0.0

For every sufficiently large integer $N$, the paper constructs an $N \times N$ sign matrix $S_N$ with $\operatorname{signrank}_{\mathbb R}(S_N) \ge N^{1/2 + 10^{-8}}$. A single deterministic algorithm computes an entry in time polynomial in $\log N$. The lower bound allows arbitrary real realizations with strict signs. A linear lower bound for explicit matrices remains open.

## Reading the paper

[The preprint](main.pdf) states the result in Theorem 1. Section 2 proves the fourth-moment inequality. Section 3 gives the entry algorithm and the operator norm estimate. Sections 4 and 5 bound the signed rectangle sums using point-line incidences. Section 6 combines the estimates and derives the exponent.

For two $n$-bit labels $x,y$, take $N=2^n$, $i=1+\operatorname{val}(x)$ and $j=1+\operatorname{val}(y)$. Here $\operatorname{val}$ is the unsigned binary value.

## Running the finite checks

Run both commands from this directory with Python 3.9 or later. The script uses only the standard library.

```sh
python3 -I -B verify.py
python3 -I -B -O verify.py
```

Both runs should exit with status zero and print the same output, ending in `PASS | finite checks only`. The checks use explicit exceptions so they remain active under optimization.

- The index tests cover orders 1 through 10,000 and binary labels through 13 bits.
- Rational frames of orders 2, 4, 6 and 8 test the fourth-moment argument using a Gram matrix norm bound and the relaxed constant $7/3$.
- The script checks the walk encoding on all 511 nonempty labelled three-by-three bipartite graphs. It tests scalar growth on small subsets of fields of orders 3 and 9, including the even-degree subplane example.
- Fields of orders 3, 27 and 243 supply triple-sum, convolution, character and spectral tests. The script also checks the generating series recurrence over the field of order 3 and the rational arithmetic of the exponents.

In the test basis for the field of order 27, the exact signed rectangle maxima for the weighted matrix are

| Matrix order | Side limit | Maximum |
| ---: | ---: | ---: |
| 3 | 2 | 8 |
| 5 | 3 | 14 |
| 9 | 3 | 14 |
| 10 | 4 | 24 |
| 16 | 4 | 24 |

The script searches exhaustively for primitive polynomials in its small examples. The uniform entry algorithm in Section 3 uses deterministic irreducible-polynomial construction. The finite checks do not establish the asymptotic bound or the running time of that algorithm.

## Rebuilding the PDF

[The LaTeX source](main.tex) includes its bibliography. The supplied PDF was built with Tectonic 0.17.0. To rebuild without changing the distributed PDF, run

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1798459200 tectonic --outdir build main.tex
```

## Checking file integrity

Run `shasum -a 256 -c SHA256SUMS.txt` on macOS or `sha256sum -c SHA256SUMS.txt` on Linux. The manifest covers `CITATION.cff`, `README.md`, `main.pdf`, `main.tex` and `verify.py`.

## Citation and license

See [CITATION.cff](CITATION.cff) for the software citation. The preprint metadata is in `.zenodo.json`. This release uses the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).
