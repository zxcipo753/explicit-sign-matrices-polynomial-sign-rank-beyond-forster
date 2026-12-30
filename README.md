# Hereditary Sign-Rank and Rigidity of Explicit Sign Matrices

Qian Peng and Peiwei Wu · December 28, 2026  
Corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Entry algorithms and checks](verify.py) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25706751) · [Citation](CITATION.cff)

This revision improves both exponents, gives advice-free entries with a rank guarantee on every large square, and extends ordinary rigidity to a constant fraction of sign flips. The [archived preprint](https://doi.org/10.5281/zenodo.25734477) contains the earlier bounds. A PDF for the revised source has yet to be built. The first release was titled *Explicit Matrices with Sign-Rank a Fixed Power Above the Square Root*.

To build the manuscript, run `tectonic main.tex` in this directory. The bibliography is part of the source.

## Two ways to compute the signs

The sign-rank of a sign matrix is the least rank of a real matrix realizing every sign strictly. The constructions work at every sufficiently large order $N$. The powers in the last column have **no logarithmic loss**.

| Family | Deterministic computation | Sign-rank lower bound |
| --- | --- | --- |
| Single-field elliptic cone, Theorem 1 | Polynomial time in $N$ for the table | $\Omega(N^{0.523020})$ on the whole matrix |
| Walsh blocks $U_N$, Theorem 4 | Polynomial time in $\log(2N)$ per entry, without advice | $\Omega(N^{0.519591})$ on the whole matrix |
| Affine Walsh family $V_N$, Theorem 4 | Polynomial time in $\log(2N)$ per entry, without advice | $\Omega(N^{0.519591})$ on **every** square of side at least $N/\log(2N)$ |

The single-field lower bound is hereditary. Every choice of $s$ rows and $s$ columns gives sign-rank at least $sN^{-0.476980}$, for every $1\le s\le N$. The single-field entry rule and incidence test take time polynomial in $\log(2N)$ given a prime and nonsquare totaling $O(\log(2N))$ bits.

In $U_N$ the address selects candidate moduli and coefficients. The proof extracts a large square of good rows. Padding can leave a large constant square elsewhere. The variant $V_N$ uses a different affine permutation of the row addresses in each column block. Its second-moment bound forces one block to retain many distinct good rows and columns in every large square. The same argument works at threshold $N/\log^h(2N)$ for each fixed integer $h\ge 1$ with a family depending on $h$.

### Free incidences and further flips

The $U_N$ bound allows a total of $N^{1.463}$ flips in the whole matrix. The $V_N$ bound allows the same total in the selected square. These are adversarial edits. The entry algorithms evaluate the original signs.

For the single-field table, fill any of the $(1+o(1))N^{5/3}$ prescribed incidences with arbitrary signs. Then choose any $s$ rows and any $s$ columns. The following alternatives hold simultaneously over all fillings and restrictions.

| Additional flips in the selected square | Sign-rank after the flips |
| --- | --- |
| At most $sN^{248/543}/4$ | At least $sN^{-0.476980}$ |
| At most $sN^{0.4827}/4$ | At least $sN^{-0.483153}$ |

For fixed $0<\eta\le 1$ and $s\ge\eta N$, the second row gives $\Omega_\eta(N^{0.516847})$. The larger flip allowance belongs to this second estimate. Arbitrary fillings need not be efficiently computable.

For fixed $0<\zeta<1/2$ and $s\ge N^{1/2+\zeta}$, up to $(1/2-\zeta)s^2$ flips still leave sign-rank $\Omega_\zeta(\log N)$.

### Where the exponents come from

Positive row and column scalings balance four moments of a strict realization and the diagonals of its two projections. For the entry magnitudes $X$ and a symmetric set $C$ of row pairs, the key identity is

$$
\sum_{(i,k)\in C,j} X_{ij} X_{kj}^2 =
\sum_{(i,k)\in C,j} X_{ij}^2 X_{kj}.
$$

Selecting columns by the size of the first entry now controls a second moment by the same mixed sum. A singular-value cutoff lets the argument run again on pairs of columns. The eighth entry moment controls the contribution from extra flips. In the Walsh array, removing individual heavy levels on a ray keeps the cost of the removed cells small.

Up to powers of $\log(2N)$ the whole-matrix exponents are $1/2+25/1086$ and $1/2+500/25521$. Their strict gaps above the displayed decimal powers absorb the losses, including the cost of extracting good Walsh blocks. For the single field the same proof gives a lower bound of $sN^{-1/2+\delta}$ up to logarithms for $0<\delta\le 25/1086$ and at most $sN^\gamma/4$ extra flips when $\gamma\le\min(7/12-11\delta/2,1/2-4\delta/3)$. The second row of the flip table uses a separate sixth-moment estimate at a single column of the Gram matrix.

## Communication and circuits

For $N=2^n$ the two parties each receive $n$ bits. Corollary 5 gives the following lower bounds.

| Family | Private-coin unbounded-error communication | Wires in a real threshold of ordinary majorities |
| --- | --- | --- |
| Single field | $0.523020 n-O(1)$ bits | $\Omega(2^{0.523020 n})$ |
| Either Walsh family | $0.519591 n-O(1)$ bits | $\Omega(2^{0.519591 n})$ |

The single-field bounds allow the first flip budget at $s=N$. Repetitions count toward fan-in. With polynomial bottom fan-in the same lower bounds as for wires hold for the number of bottom gates. With unrestricted repetitions the argument counts wires. The lower bounds for both Walsh families also allow the stated flips. The unaltered families are in P-uniform $\mathrm{TC}^0$.

## Ordinary rigidity

Even after up to $c_\eta s^2$ additional sign flips, reducing the rank of a filled single-field square of side $s\ge\eta N$ to $r\le c_\eta s$ requires $\Omega_\eta(s^2/(r+1))$ arbitrary complex edits. At a fixed positive rank fraction in this range the guarantee is linear. A deterministic pure-sign construction forcing a fixed power gain over linear rigidity at such a fraction remains open here.

Theorem 2 preserves any prescribed signs. With dyadic magnitudes at all positions, every square of every order $s$ has real and complex rigidity exactly $(s-r)^2$ at all $0\le r\le s$. The magnitudes are $2^{-E}$ or $1+2^{-E}$. For $m$ variable entries each exponent takes $O(m^2\log(2m)+\log(2N))$ bits, although writing the denominator in binary takes $E+1$ bits. Varying only incidence magnitudes gives $\Theta_{\eta,c}(N^{5/3})$ rigidity at rank $\lfloor cs\rfloor$ on large squares for fixed $0<c<1$.

Theorem 3 transfers the rigidity of an arbitrary sign input to triple the order at the same numerical rank, multiplying the lower bound by three. The output retains the large-square ordinary rigidity estimate under a small constant fraction of flips. The transfer inequality itself is for the unflipped output.

Separately, for fixed rational $0\le\sigma<1$, one can prescribe $O(N^{2-\sigma}/\log(2N))$ signs. Every completion has sign-rank at least $N^{(1-\sigma)\alpha}$ up to logarithmic factors on each square of side at least $\eta N$, where $\alpha=1/2+25/1086$. Thus $\sigma=1/24$ still gives $\Omega_\eta(N^{0.50122})$. An advice-free prescription computable in polynomial time in $\log(2N)$ uses $\alpha_{\rm W}=1/2+500/25521$ in place of $\alpha$.

For either prescription, independent fair signs at free positions give probability at least $1-2^{-\Omega_{\eta,c}(N^2)}$ that all these squares have quadratic rigidity at rank $\lfloor cs\rfloor$ over the complex numbers and for the binary encoding over $\mathbb F_2$.

## Running the verifier

Use Python 3.8 or later. Only the standard library is required.

~~~sh
python3 verify.py
~~~

A successful run exits with status zero and ends with

~~~text
All finite checks passed. Asymptotic theorems are not tested by enumeration.
~~~

The verifier uses exact rational arithmetic for the mixed-moment identities, the field and Walsh scales, the flip tradeoff and the sixth-moment estimates. Finite examples test pair reversal in both orientations, weighted levels and joint fibers, projections, singular-value cutoffs, incidence masks, character sums, Walsh blocks, affine addresses, intersection variances, sparse prescriptions and circuit counts. The rigidity checks include three-row decoding, pivot systems and the sequence $(9,4,1,0)$ for both dyadic conventions.

The program does not compute minimum sign-ranks. The scaling argument, general rectangle inequalities, incidence and prime estimates, and asymptotic conclusions rely on the proof and cited results.

### Entry queries

Indices start at zero. These commands return $-1,+1,-1,-1$ in order.

~~~sh
python3 verify.py --cone 100 0 5
python3 verify.py --filled 100 0 5
python3 verify.py --entry 32768 4096 4096
python3 verify.py --uniform 32768 0 5
~~~

The first two commands use the shifted single-field interval. The second evaluates a specific sheared filling using a row sum. The last two commands use the same advice-free Walsh rule with unshifted inner tables.

~~~sh
python3 verify.py --table 18
python3 verify.py --search 32768 2 4101
python3 verify.py --field 31 3 2 5
python3 verify.py --dyadic 2 0 1
~~~

The first command prints the full shifted table. The next two return $+1$ using unshifted single-field rules with a prime search and supplied parameters, respectively. The search takes the first prime strictly above the larger of 2 and the rounded-up cube root of the order. It can select a different prime from the shifted construction. The supplied parameters must be an odd prime and a nonsquare. The last command prints the sign, the constant 1 and the hexadecimal exponent $E$ for a near-unit dyadic entry.

### Large squares and partial tables

~~~sh
python3 verify.py --hereditary 18889465931478580854784 2 4101
python3 verify.py --prescribed 1073741841 1 24 268435461 134217732
python3 verify.py --prescribed-uniform 1073741841 1 24 268435461 134217732
python3 verify.py --prescribed 1073741841 1 24 0 1024
~~~

The first command evaluates $V_N$ at $N=2^{74}$, the first complete affine layout for $h=1$. At smaller orders this function uses the $U_N$ fallback. This is a layout threshold only. The proofs give asymptotic rank bounds.

The remaining commands take the order, numerator and denominator of $\sigma$, row and column. They return a prescribed sign or zero for a free position. The two variants use the single-field and affine Walsh tables within marked blocks. When the order is too small for the group partition the program leaves every cell free. The four examples return $+1,+1,+1,0$.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
