# Hereditary Sign-Rank and Rigidity of Explicit Sign Matrices

Qian Peng and Peiwei Wu · December 28, 2026 · v3.3.0  
Corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [Source](main.tex) · [Entry algorithms and checks](verify.py) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25706751) · [Citation](CITATION.cff)

## Two ways to compute the signs

The sign-rank of a sign matrix is the least rank of a real matrix realizing every sign strictly. Both constructions work at every sufficiently large order $N$. The powers in the last column have **no logarithmic loss**.

| Family | Deterministic computation | Sign-rank lower bound |
| --- | --- | --- |
| Single-field elliptic cone, Theorem 1 | Polynomial time in $N$ for the table | $\Omega(N^{0.520930})$ on the whole matrix |
| Walsh blocks, Theorem 4 | Polynomial time in $\log(2N)$ per entry, without advice | $\Omega(N^{0.517813})$ on the whole matrix |

The single-field lower bound is hereditary. Every choice of $s$ rows and $s$ columns gives sign-rank at least $sN^{-0.479070}$, for every $1\le s\le N$. The single-field entry rule and incidence test take time polynomial in $\log(2N)$ given a prime and nonsquare totaling $O(\log(2N))$ bits.

The Walsh algorithm uses the address itself to select candidate moduli and coefficients. Its proof extracts a large square of good rows. Padding can leave a large constant square elsewhere.

### Free incidences and further flips

For the single-field table, fill any of the $(1+o(1))N^{5/3}$ prescribed incidences with arbitrary signs. Then choose any $s$ rows and any $s$ columns. The following alternatives hold simultaneously over all fillings and restrictions.

| Additional flips in the selected square | Sign-rank after the flips |
| --- | --- |
| At most $sN^{0.456}/4$ | At least $sN^{-0.479070}$ |
| At most $sN^{0.4827}/4$ | At least $(3s/4)N^{-0.4833}$ |

For fixed $0<\eta\le 1$ and $s\ge\eta N$, the second row gives $\Omega_\eta(N^{0.5167})$. The larger flip allowance belongs to this second estimate. Arbitrary fillings need not be efficiently computable.

### Where the exponents come from

A realization can concentrate its squared mass on a few entries of a rectangle. Theorem 10 controls this possibility by counting how often the same columns occur in two magnitude ranges. If $F$ is a weighted layer and $D$ indicates the second range, then

$$
\|FD^{\mathsf T}\|_F^2
=\langle F^{\mathsf T}F,D^{\mathsf T}D\rangle .
$$

The left side measures overlaps between rows. Sorting the column overlaps on the right produces a family of rectangles in the opposite orientation. A common supremum bounds both families. This argument uses the average fourth moment of the Gram matrices and a tensor square of a projection to control the entry moment of order $(41+\sqrt{817})/18$.

For the single field, trimming the rows and columns with too many flips bounds the number of extra flips on each remaining rectangle by its shorter side times $N^{0.456}$. For Walsh blocks, a few rays can concentrate the weight of the selected columns. The proof removes these rays from the reference signs and charges the omitted cells against the mean square of the realization.

The proof uses powers $0.5209301$ for the single field and $0.51781305$ for the square extracted from the Walsh array. The strict gaps above the six-decimal bounds absorb the costs of restriction, including the logarithmic loss in the number of good Walsh blocks. The larger flip budget uses a separate sixth-moment argument.

## Communication and circuits

For $N=2^n$ the two parties each receive $n$ bits. Corollary 5 gives the following lower bounds.

| Family | Private-coin unbounded-error communication | Wires in a real threshold of ordinary majorities |
| --- | --- | --- |
| Single field | $0.520930 n-O(1)$ bits | $\Omega(2^{0.520930 n})$ |
| Walsh blocks | $0.517813 n-O(1)$ bits | $\Omega(2^{0.517813 n})$ |

The single-field bounds allow the first flip budget at $s=N$. Repetitions count toward fan-in. With polynomial bottom fan-in the same lower bounds as for wires hold for the number of bottom gates. With unrestricted repetitions the argument counts wires. The Walsh family is in P-uniform $\mathrm{TC}^0$.

## Ordinary rigidity

Before the extra flips, reducing the rank of a filled single-field square of side $s\ge\eta N$ to $r\le c_\eta s$ requires $\Omega_\eta(s^2/(r+1))$ arbitrary complex edits. At a fixed positive rank fraction in this range the guarantee is linear. A deterministic pure-sign construction forcing a fixed power gain over linear rigidity at such a fraction remains open here.

Theorem 2 preserves any prescribed signs. With dyadic magnitudes at all positions, every square of every order $s$ has real and complex rigidity exactly $(s-r)^2$ at all $0\le r\le s$. The magnitudes are $2^{-E}$ or $1+2^{-E}$. For $m$ variable entries each exponent takes $O(m^2\log(2m)+\log(2N))$ bits, although writing the denominator in binary takes $E+1$ bits. Varying only incidence magnitudes gives $\Theta_{\eta,c}(N^{5/3})$ rigidity at rank $\lfloor cs\rfloor$ on large squares for fixed $0<c<1$.

Theorem 3 transfers the rigidity of an arbitrary sign input to triple the order at the same numerical rank. A separate quadratic rigidity result for dense completions uses random free signs.

## Running the verifier

Use Python 3.8 or later. Only the standard library is required.

~~~sh
python3 verify.py
~~~

A successful run exits with status zero and ends with

~~~text
All finite checks passed. Asymptotic theorems are not tested by enumeration.
~~~

The verifier checks the moment identities in $\mathbb Q(\sqrt{817})$ and uses outward-rounded rational intervals to isolate the interpolation parameter and certify the strict inequalities. It also checks the field and Walsh scale ranges, flip costs, ray removal bounds and sixth-moment estimates. Finite examples test the shared-column identity in both orientations, sorting, weighted ray counts, projections, singular-value cutoffs, incidence masks, character sums, Walsh blocks and circuit counts. The rigidity checks include three-row decoding, pivot systems and the sequence $(9,4,1,0)$ for both dyadic conventions.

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

The first command prints the full shifted table. The next two return $+1$ using unshifted single-field rules with a prime search and supplied parameters, respectively. The supplied parameters must be an odd prime and a nonsquare. The last command prints the sign, the constant 1 and the hexadecimal exponent $E$ for a near-unit dyadic entry.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
