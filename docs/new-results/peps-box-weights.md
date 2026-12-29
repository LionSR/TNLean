# The dimension cost of a box test for parent Hamiltonians

For a nearest-neighbour frustration-free projector Hamiltonian in spatial
dimension $D$, how small can the local spectral gap threshold be in a
weighted comparison of squares? [Lemm and Xiang, Proposition 3.1](https://arxiv.org/abs/2112.07756)
use products of longitudinal and transverse profiles on translated boxes.
[Tan, Zhang and Liao, Theorem 1 and Section V](https://arxiv.org/abs/2612.35848)
obtain the sharp high-dimensional slope $e/2$ for that product class and
ask whether weights depending jointly on all coordinates can give a
threshold $C/\ell^2$ with $C$ independent of $D$.

**For the same coefficient comparison, the answer is no.** Set
$n=\ell+1$, the number of sites along a box edge. For $D\ge2$,
$n\ge6(D+2)$ the threshold satisfies
$$
 \boxed{\displaystyle
 t_\ell\ \ge\ \frac{(D+1)(D+2)}{D\,(\ell+6(D+2))^2}.} \tag{1}
$$
This holds for arbitrary signed arrays and has a version for multiple
squares. The proof uses only *incident* coefficients. There is no symmetry,
positivity, product, or separability assumption on the weights.

This concerns the numerical threshold of the comparison. It says nothing
against different decompositions, operator inequalities that use more
than pair coefficients, or criteria based on additional properties of a
specific Hamiltonian. It is not a lower bound on a physical spectral gap.

## Comparison with the product result

At fixed $D$, take the lower limit of $\ell^2 t_\ell$ as $\ell$ grows.
The right side of (1), after multiplying by $\ell^2$, tends to
$(D+1)(D+2)/D$. The estimate holds uniformly in the weights and hence after
optimizing separately at each $\ell$. The following compares **lower**
bounds, with (1) applied to the product subclass as well.

| Dimension | Tan, Zhang and Liao, Eq. (6) | Eq. (1) allowing joint weights |
| --- | ---: | ---: |
| 2 | 3.375000 | 6.000000 |
| 3 | 4.740741 | 6.666667 |
| 4 | 6.103516 | 7.500000 |
| 5 | 7.464960 | 8.400000 |
| 6 | 8.825692 | 9.333333 |
| 7 | 10.185999 | 10.285714 |
| 8 | 11.546030 | 11.250000 |

The product bound $(D+1)^{D+1}/(2D^D)$ is stronger within its class
from $D=8$ onward. The product upper construction remains available to
joint weights. Thus the leading cost of the extended comparison is of
order $D$ as $D$ tends to infinity after the large-box limit. The finite
inequality (1) does not identify the optimal slope.

## What is being compared?

On $Q=\{0,\ldots,\ell\}^D$ write $w_i(x)$ for the weight of the
oriented bond from $x-e_i$ to $x$. Set it to zero at $x_i=0$.
Write $T_i$ for a cyclic unit shift. Because of the zero padding,
$\langle w_i,T_i w_i\rangle$ counts exactly the open-box pairs.
Use counting inner products and put
$$
 Q_i=\|w_i\|_2^2,\quad A_i=\langle w_i,T_i w_i\rangle,\quad
 C_{ij}=\langle w_i,w_j\rangle,\quad
 M_i=\frac{\big(\sum_x w_i(x)\big)^2}{\ell n^{D-1}}.
$$
These are the coefficients of a bond with itself, successive collinear
bonds, bonds entering one vertex, and the mean-weight coefficient in the
lower estimate on a sum of translated squares.

In the notation of [Tan, Zhang and Liao, Eqs. (1)–(3)](https://arxiv.org/abs/2612.35848),
$Q_i=K_0$, $A_i=K_1$, $C_{ij}=K_3$ for $i\ne j$, $M_i=K_4$.
The threshold is $(K_0+K_3-2K_1)/K_4$. One can relax the first three
equalities to $Q_i\le K_0$, $A_i\ge K_1$ and $C_{ij}\ge K_3$,
and take any $M_i>0$ in the denominator. As in that comparison,
$K_1\le K_3$. These conditions imply the following bounds with
$B=K_0-K_1\le K_0+K_3-2K_1$,
$$
       Q_i-A_i\le B,\qquad Q_i+Q_j-2C_{ij}\le 2B. \tag{2}
$$
The proof of (1) needs only (2), with $t_\ell=B/M_i$. In particular,
the disjoint-pair constraint $K_2\le K_3$ is immaterial for the obstruction.
No assertion that (2) alone proves a gap is intended.

This covers a further common extension. Compare the sum of squares with
$kH^2$, where $H$ is the full Hamiltonian. Pay the absolute mismatch on
each incident pair using
$-(h_e+h_f)\le h_e h_f+h_f h_e\le h_e+h_f$ for projections. If the
total diagonal cost per bond is bounded by $B$, then it is at least
$Q_i-k+|A_i-k|$ and at least $Q_i-k+|C_{ij}-k|$. The first gives the
first inequality of (2). Add the common-head estimates for the two
orientations to get the second. The same argument applies to direction-
dependent costs bounded above by $t_\ell M_i$, taking $B$ to be their
maximum and choosing an orientation maximizing $M_i$.

## The finite obstruction

Let $r(x)=\min_j\{x_j,n-x_j\}$. At each $x$ choose an axis $j(x)$
attaining this minimum. The first fact from (2) is
$$
 \sum_j\sum_x |w_j(x+e_j)-w_j(x)|^2 \le 2DB.
$$
The second gives $\sum_j\|w_i-w_j\|_2^2\le2DB$, so replacing $w_i(x)$
by $w_{j(x)}(x)$ in a sum of absolute values costs at most
$\sqrt{2DB n^D}$.

Telescope the new entry along its chosen axis to the nearer zero face,
counting the wrap to $0$ as one step. Let $m(y)$ count the number of such
segments containing a given oriented step $y$. The sum $\sum_y m(y)^2$
counts intersections of ordered pairs of segments with multiplicity.
Among segments meeting one fixed segment, at most one has any prescribed
length. Indeed they have to use its axis, its other coordinates and its
side of the box. A tie at the midpoint always goes to the lower face.
Charging each pair to its longer segment, a length-$r$ segment pays at
most $r+2\sum_{s<r}s=r^2$. Hence
$$
 \sum_y m(y)^2\le\sum_x r(x)^2
 = M := \sum_{k=0}^{n-1}(2k+1)(n-2k-1)_+^D,
$$
where the equality counts sites strictly deeper than $k$.
Cauchy–Schwarz gives the sharper all-size estimate
$$
 \sum_x |w_i(x)|\le \sqrt{2DB}\big(\sqrt{M}+\sqrt{n^D}\big). \tag{3}
$$

Two telescoping estimates from $(a+2)^{s+1}-a^{s+1}\ge2(s+1)a^s$
give $2(D+1)(D+2)M\le(n+3)^{D+2}$. Write $p=D+2$. For $n\ge6p$,
induction gives $n(n+3)^p\le n^p(n+6p)$. It follows that
$2(D+1)(D+2)(\sqrt M+\sqrt{n^D})^2\le(n+5p)^2n^D$.
Use $n(n+5p)^2\le\ell(\ell+6p)^2$ in (3) to get (1).

**Multiple squares.** Give the weights a real channel index, summing
$Q_i,A_i,C_{ij},M_i$ over the channels before imposing (2). For each
fixed orientation $i$ project all the vector weights onto the unit vector
in the direction $\sum_x w_i(x)$, which preserves $M_i$. The two squared
difference energies in (2) can only decrease. This proves the same
bound for summed coefficients, even if individual channels would not
meet any common comparison constraint.

## Verification

[BoxWeights.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxWeights.lean)
proves (3), the moment estimate, (1), and the extension to summed coefficients.
In namespace `TNLean.PEPS.BoxWeights`, see `Weights.mass_le`, `moment_le`,
`Weights.Budget.scaled`, `Weights.threshold_lower_bound` and
`Weights.scaled_family`. The lower-limit comparison, translation from
a Hamiltonian coefficient budget, and numerical table are interpretations
of the finite inequalities.

Run the independent [finite checks](check-peps-box-weights.py) from the
repository root with `OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-box-weights.py`.
They count segment multiplicities, test signed channel arrays, and compare
the two lower bounds.
