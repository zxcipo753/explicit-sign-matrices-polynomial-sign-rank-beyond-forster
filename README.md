# Hereditary Sign-Rank and Rigidity of Explicit Sign Matrices

Qian Peng and Peiwei Wu · December 28, 2026 · v3.2.0  
Corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Entry algorithms and checks](verify.py) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25706751) · [Citation](CITATION.cff)

## Two ways to compute the signs

The sign-rank of a sign matrix is the least rank of a real matrix realizing every sign strictly. Both constructions work at every sufficiently large order $N$. The powers in the last column have **no logarithmic loss**.

| Family | Deterministic computation | Sign-rank lower bound |
| --- | --- | --- |
| Single-field elliptic cone, Theorem 1 | Polynomial time in $N$ for the table | $\Omega_\eta(N^{0.520495})$ on every square of side $s\ge\eta N$ |
| Walsh blocks, Theorem 4 | Polynomial time in $\log(2N)$ per entry, without advice | $\Omega(N^{0.516843})$ on the whole matrix |

The single-field entry rule and incidence test take time polynomial in $\log(2N)$ given a prime and nonsquare totaling $O(\log(2N))$ bits. The Walsh algorithm uses the address itself to select candidate moduli and coefficients. Its proof extracts a large square of good rows. Padding can leave a large constant square elsewhere.

### Free incidences and further flips

For the single-field table, fill any of the $(1+o(1))N^{5/3}$ prescribed incidences with arbitrary signs. Then choose any $s$ rows and any $s$ columns. The following alternatives hold simultaneously over all fillings and restrictions.

| Additional flips in the selected square | Sign-rank after the flips |
| --- | --- |
| At most $sN^{0.456}/4$ | $\Omega(sN^{-0.479505})$ |
| At most $sN^{0.4827}/4$ | At least $(3s/4)N^{-0.4833}$ |

For fixed $0<\eta\le 1$ and $s\ge\eta N$, the second row gives $\Omega_\eta(N^{0.5167})$. The larger flip allowance belongs to this second estimate. Arbitrary fillings need not be efficiently computable.

### Where the exponents come from

With $\ell=\log(2N)$ and an absolute constant $C$, the stronger single-field estimate is $\Omega(sN^{\alpha-1}/\ell^C)$ and the Walsh estimate is $\Omega(N^{\alpha_{\rm W}}/\ell^C)$, where

$$
\alpha=\frac{1055-\sqrt{817}}{1972}=0.5204953286\ldots,\qquad
\alpha_{\rm W}=\frac12+\frac{19}{1128}=0.5168439716\ldots .
$$

Both exact exponents exceed their six-decimal bounds strictly. This gap absorbs the fixed logarithmic powers.

The proof scales a strict realization to control three entry moments and both sets of leverage scores. Interpolating its nuclear and Frobenius norms on rectangles retains the high entry moment. A Gram row supplies one rectangle. A tensor square of the row-space projection factorization bounds weighted pairs of large entries and supplies the second test. With $u=(41+\sqrt{817})/18$ the size of the chosen entry level cancels. The Walsh proof uses $u=4$ and treats the diagonal contribution of pairs on a common ray separately. A sixth-moment argument gives the larger flip allowance.

## Communication and circuits

For $N=2^n$ the two parties each receive $n$ bits. Corollary 5 gives the following lower bounds.

| Family | Private-coin unbounded-error communication | Wires in a real threshold of ordinary majorities |
| --- | --- | --- |
| Single field | $0.520495 n-O(1)$ bits | $\Omega(2^{0.520495 n})$ |
| Walsh blocks | $0.516843 n-O(1)$ bits | $\Omega(2^{0.516843 n})$ |

The single-field bounds allow the first flip budget at $s=N$. Repetitions count toward fan-in. With polynomial bottom fan-in the same lower bounds as for wires hold for the number of bottom gates. With unrestricted repetitions the argument counts wires. The Walsh family is in P-uniform $\mathrm{TC}^0$.

## Ordinary rigidity

Before the extra flips, reducing the rank of a filled single-field square of side $s\ge\eta N$ to $r\le c_\eta s$ requires $\Omega_\eta(s^2/(r+1))$ arbitrary complex edits. At a fixed positive rank fraction in this range the guarantee is linear. A deterministic pure-sign construction forcing a fixed power gain over linear rigidity at such a fraction remains open here.

Theorem 2 preserves any prescribed signs. With dyadic magnitudes at all positions, every square of every order $s$ has real and complex rigidity exactly $(s-r)^2$ at all $0\le r\le s$. The magnitudes are $2^{-E}$ or $1+2^{-E}$. For $m$ variable entries each exponent takes $O(m^2\log(2m)+\log(2N))$ bits, although the expanded denominator needs $E+1$ bits. Varying only incidence magnitudes gives $\Theta_{\eta,c}(N^{5/3})$ rigidity at rank $\lfloor cs\rfloor$ on large squares for fixed $0<c<1$.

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

The script checks the exponents in $\mathbb Q(\sqrt{817})$ and the rationals, including the rectangle ranges, flip inequalities, Walsh powers and sixth-moment estimates. It tests projection and level identities on rational examples, singular-value cutoffs, literal counts, finite-field character sums, incidence masks, line trimming and weighted Walsh blocks. The rigidity checks include three-row decoding, pivot systems and the example sequence $(9,4,1,0)$ for both dyadic conventions. The script does not compute minimum sign-ranks. The existence of the scaling, incidence and prime estimates, and asymptotic conclusions rely on the mathematical arguments and cited theorems.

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
