# Independent exact replay with the multiplier as a variable

The six-pole collision follows from a separate six-variable polynomial system. It uses the same five height centers as the original certificate and adds the proportionality constant as a sixth coordinate. Directly testing the requested orientation also gives an exact **positive** interval for the multiplier.

## Polynomial map and box

Let $x=(b_1,b_2,b_3,d_2,d_3,\sigma)$ and set $d_1=3b_1/2$. The pole lists $S,T$ consist of the successive pairs $a_j+ib_j,a_j-ib_j$ and $a_j+id_j,a_j-id_j$, respectively, for $a=(-1,-17/16,-5/4)$. Index from 0 and write

$$
C_i(U)=u_i\prod_{j\ne i}(u_j-u_i)(u_j+u_i),\qquad
D_i(x)=C_i(S)-\sigma C_i(T).
$$

Use the polynomial map $F:\mathbb R^6\to\mathbb R^6$ that takes the real and imaginary parts of $D_0,D_2,D_4$, in that order. Its rational center is

$$
\begin{gathered}
c=(2.9941049733048,\ 1.2711307977864,\ 2.7827626941724,\\
4.1755423650449,\ 1.3091124514345,\ 6096646619/125000000000).
\end{gathered}
$$

Take the closed sup-norm box of radius $r=10^{-9}$ around $c$. The last center is the real part of the exact first-upper ratio $C_0(S)/C_0(T)$, at the other five centers, rounded to the nearest multiple of $10^{-14}$. The exact interval for $\sigma$ is $[3048323247/62500000000,\ 762080843/15625000000]$.

## Independent derivative bound

Each term in a complex $D_i$ is a product of 11 or 12 affine factors. For a factor written about the center as $f_\ell(c+h)=v_\ell+\sum_j w_{\ell j}h_j$, use the submultiplicative complex norm $|z|_1=|\operatorname{Re}z|+|\operatorname{Im}z|$ and define

$$
P(t)=\prod_\ell\left(|v_\ell|_1+t\sum_j|w_{\ell j}|_1\right).
$$

For every $k$, the sum of complex $1$-norms of the degree-$k$ coefficients of the product is at most $[t^k]P(t)$. This follows by expanding the products and using submultiplicativity and the triangle inequality, including when multiple factor choices give the same monomial. On the box, the sum of the absolute values of the partial derivatives of the real or imaginary component of the degree-$k$ part is bounded by $k r^{k-1}[t^k]P(t)$. The degree-zero part has no derivative and the degree-one part has constant derivative. Thus $P'(r)-P'(0)$ bounds the row-sum variation of either Jacobian row for this term. Add the two product bounds for each $D_i$.

Compute $J=J_F(c)$ by the product rule at the rational center and $A=J^{-1}$ by exact Gauss–Jordan elimination. The script checks both matrix identities and bounds the row sums of $I-AJ_F(x)=A(J-J_F(x))$ by multiplying the row-sum variation bounds of $J_F(x)$ by the entries of $|A|$. It verifies

$$
\|A F(c)\|_\infty<3\cdot10^{-13},
\qquad
\sup_{\|x-c\|_\infty\le r}\|I-AJ_F(x)\|_\infty<1/20000.
$$

These are strict rational comparisons. For any two points in the box, the connecting segment lies in the box. The bound on the norm of the derivative gives a Lipschitz constant less than $1/20000$ for $x\mapsto x-AF(x)$. Its displacement at $c$ plus $r/20000$ is less than $r$, so it takes the box into itself. The box is complete. Banach's theorem gives a fixed point and the invertibility of $A$ gives $F(x)=0$ there.

## Original question and Lean target

The exact multiplier inequality is $\sigma>0$, so the multiplier is nonzero. At an exact zero of $F$, the even-index inverse coefficients satisfy $C_i(S)=\sigma C_i(T)$. The odd-index coefficients are their complex conjugates because conjugation permutes the complete six-pole lists by exchanging the entries of each pair. Since $\sigma$ is real, all six satisfy the equation.

Both lists have positive upper heights on the entire box, and the three distinct negative real parts occur in the same blocks in both lists. The first upper heights are unequal since $d_1=3b_1/2$ and $b_1>0$. Distinct blocks have different real parts, and the two entries within each block have imaginary parts of opposite signs. Thus each list uses distinct poles. No pole is zero and no two can be negatives of one another, since all real parts are negative. It follows that their squared poles are distinct and all inverse coefficients are nonzero. In the original partial-fraction question, writing the original and replacement normalized coefficients as $c_i^{\rm pf}=C_i(S)^{-1}$ and $d_i^{\rm pf}=C_i(T)^{-1}$ gives $c_i^{\rm pf}=\sigma^{-1}d_i^{\rm pf}$. Therefore the polynomial $Q$ from its first formulation is the nonzero constant $\sigma^{-1}$.

For the platform take $p=6,m=3$. The real-part block function agrees with zero-based blocks $\{0,1\},\{2,3\},\{4,5\}$. The clause about indices at least $2m$ is vacuous, and the conjugacy and positivity clause for each even index agrees with the pair order. The complex product is exactly the Lean inverse-coefficient product by factoring each difference of squares. In the platform's orientation the witness is $\sigma$ itself. This contradicts precisely the negated existence statement, with matching indexed real parts and unequal lists.

The original MathOverflow post and its Update 1 were independently read from its Stack Exchange API response. A Git fetch pinned the exact Lean source to upstream commit `e8c17d4f4cc0c658d7a01f050a63b1711bdb75ee`, blob `f86717b7d59444c5eed44ed3e39cb42ae4d71976` and SHA-256 `cc52f51e1f021bcd3fdda097671b6b206a074c030319b3ff6916f234ad1c4ba2`. Its definition bodies and top-level theorem agree with the captured statement and original formulation. [Original question](https://mathoverflow.net/questions/178616) · [API record](https://api.stackexchange.com/2.3/questions/178616?site=mathoverflow&filter=withbody) · [Pinned Lean source](https://github.com/lefttosolve2/open-math-agents/blob/e8c17d4f4cc0c658d7a01f050a63b1711bdb75ee/statements/mo-178616.lean) · [Captured statement definitions](../MO178616_STATEMENT_MATCH.md)

## Reproduce

Run the following command in this directory.

    python3 replay_direct_multiplier.py

The program imports only the Python standard library. The archived output reports decimal displays of the bounds. The certificates and assertions use exact rational arithmetic. This is a paper proof with a rational replay. Lean formalization of the concrete witness remains in progress.
