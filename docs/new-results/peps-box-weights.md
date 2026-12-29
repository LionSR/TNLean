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

A second finite inequality, (4) below, replaces the distance estimate by
the Dirichlet torsion of the box. Together with a matching construction
it leads to the fixed-dimension optimum (5) and high-dimensional slope
$4/\pi$ for joint weights. The finite lower bounds have Lean proofs.
The limiting arguments and matching construction are given on paper.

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

## From the finite obstruction to the optimal leading constant

Here is a sharper finite inequality and a matching large-box argument.
**The finite inequality is formalized.** The analysis of the limit and
the trial construction below are mathematical arguments outside Lean.

Let $L=\sum_j L_j$ be the Dirichlet Laplacian on $Q$, with diagonal
$2D$, nearest-neighbour entries $-1$, and exterior values zero. Solve
$Lu=1$ and write $T_n=\sum_xu(x)$. For every $\ell\ge1$,
$$
 \boxed{\displaystyle
 \ell^2\frac{B}{M_i}\ \ge\
 \frac{\ell^3 n^{D-1}}{2D(\sqrt{T_n}+\sqrt{n^D})^2}.} \tag{4}
$$
Indeed $z_j=L_j u$ satisfy $Lz_j=L_j 1\ge0$ by commutation. Thus they
are nonnegative by the discrete maximum principle and sum pointwise to
one. In particular $\sum_j\|z_j\|^2\le n^D$. Split the total weight as
$$
  \sum_xw_i(x) = \sum_j\langle L_j u,w_j\rangle
       +\sum_j\langle z_j,w_i-w_j\rangle.
$$
Sum by parts in the first term. The sum of squared differences of $u$,
including the exterior steps, is $\langle u,Lu\rangle=T_n$. For $w_j$
the step at the lower $j$-face costs zero and the step beyond the upper
face goes to zero just as in the cyclic sum. Cauchy–Schwarz and (2)
bound the two terms by $\sqrt{2DBT_n}$ and $\sqrt{2DBn^D}$ respectively.
The channel projection above works unchanged.

### The joint-weight optimum

Consider the scalar comparison with identical coefficients $K_0,K_1,K_3,K_4$
for every orientation and choice of touching endpoints. Require
$K_1\le K_3$, all disjoint coefficients at most $K_3$, and $K_3,K_4>0$.
Let $b^{\rm joint}_{D,\ell}$ be the infimum of $\ell^2 t_\ell$ with these
constraints. Then for every fixed $D\ge2$,
$$
 \lim_{\ell\to\infty} b^{\rm joint}_{D,\ell}
 = \frac1{2D\tau_D},\qquad
 \tau_D=\int_{(0,1)^D}(-\Delta_{\rm Dir})^{-1}1. \tag{5}
$$
The lower bound applies even with summed coefficients. The upper bound
uses one strictly positive array, symmetric and unimodal in each direction,
with the directions related by coordinate permutations. Thus (5) holds
for either of these variants as well. The construction handles the
shifted bond and site grids and the disjoint coefficients. Merely sampling
a continuum optimizer need not meet those constraints.

**Lower bound.** The sine basis diagonalizes $L$. For $k=1,\ldots,n$
put $\alpha_k=\pi k/(2(n+1))$,
$e_n(k)=4(n+1)^2\sin^2\alpha_k$, and
$p_n(k)=2\cot^2\alpha_k/(n+1)^2$ for odd $k$, zero for even $k$.
The squared sum of a normalized sine vector is $(n+1)p_n(k)$.
Consequently
$$
 \frac{T_n}{(n+1)^{D+2}}
  =\sum_{k\in\{1,\ldots,n\}^D}
       \frac{\prod_j p_n(k_j)}{\sum_j e_n(k_j)}
 \longrightarrow
 \sum_{k\in(2\mathbb N+1)^D}
       \frac{\prod_j 8/(\pi k_j)^2}{\pi^2\sum_j k_j^2}
 =\tau_D .
$$
Here $\mathbb N$ includes zero. Dominated convergence follows from
$p_n(k)\le 8/(\pi k)^2$ and $e_n(k)\ge4k^2$. The last equality follows
by expanding the constant function in the continuum sine basis.
Equation (4) gives the lower bound in (5).

**Upper bound.** Take a smooth function $f$ on the closed unit cube,
positive in the interior, zero on the boundary, invariant under reflections
and permutations and nondecreasing up to the midpoint of each section.
Write $S=\int f$, $E=\int|\partial_i f|^2$ (independent of $i$).
Let $\chi$ indicate the middle half of the interval and write
$H=\int(\chi(x_i)-\chi(x_j))^2=1/2$ for $i\ne j$. At the center
$y=(x-e_i/2)/\ell$ of each *internal* bond put
$$
 w_i(x)=f(y)+\ell^{-2} + t\ell^{-1}\chi(y_i),\qquad t\ge0.
$$
All other entries are zero. These profiles have the stated symmetries
and shape. Write $K_2$ for the coefficient at unit transverse displacement
of two parallel bonds. A disjoint pair has coefficient at most
$\max(K_1,K_2,K_3)$. Indeed along any one coordinate, at fixed remaining
coordinates, the nonnegative superlevel sets of both profiles are
intervals with a common center or centers offset by half a step.
Their intersection is largest at the nearest alignment and decreases
with distance. Integrate over levels and sum the sections. For parallel
distinct bonds keep one nonzero displacement of size one and minimize
all others. For perpendicular bonds the nearest alignments are precisely
the four endpoint choices at a common vertex.

Uniformly on bounded intervals of $t$, as $\ell$ tends to infinity,
$$
 \begin{aligned}
  \ell^{2-D}(K_0-K_1),\ \ell^{2-D}(K_0-K_2)&\longrightarrow E/2,\\
  \ell^{2-D}(K_0-K_3)&= E/4+t^2H/2+o(1),\\
  \ell^{-D}K_4&\longrightarrow S^2 .
 \end{aligned}
$$
For the first line take half the sum of squared first differences of
the zero extensions. The added slab term changes across only
$O(\ell^{D-1})$ steps. For the second line take half the sum of
$(w_i-w_j)^2$. After multiplication by $\ell$ the difference in the
interior equals
$(\partial_j f-\partial_i f)/2+t(\chi_i-\chi_j)+O(1/\ell)$
at $x/\ell$ outside the slab transition layers. All mixed integrals
vanish by the independent reflections. On the exceptional layers and
the boundary, rescaled differences stay bounded, so the discarded
contribution is $O(1/\ell)$. The last line is a Riemann sum.

Thus $K_3-\max(K_1,K_2)$ is positive at zero and negative at a sufficiently
large fixed $t$ for all sufficiently large $\ell$. Choose a root by
continuity. This enforces admissibility at each such size and gives
$\ell^2 t_\ell\to E/(2S^2)$. The parameter $t$ only adjusts the weights,
and is distinct from the threshold $t_\ell$.

To approximate torsion take
$f_\epsilon=\int_\epsilon^\infty e^{s\Delta_{\rm Dir}}1\,ds$.
The positive-time heat solution is a product of one-variable solutions.
Each is symmetric and increases up to the center by reflection and the
parabolic maximum principle. Specifically, on $(0,a)$ for $a<1/2$ compare
the value at $x$ to the value at $2a-x$ using the ordered boundary
values and equal initial data. Equivalently one can start with smooth
symmetric unimodal cutoffs converging to one in the interior.
The sine series gives smoothness up to the faces for $\epsilon>0$ and
convergence to the torsion function in $H^1_0$ as $\epsilon\downarrow0$.
Then $S\to\tau_D$ and $DE\to\tau_D$, proving (5) in the order of limits
claimed.

### High dimensions

The sine series gives
$$
 \tau_D=\int_0^\infty h(t)^D\,dt,\qquad
 h(t)=\sum_{k\ {\rm odd},\ k>0}\frac8{(\pi k)^2}e^{-(\pi k)^2t}.
$$
Here $h(0)=1$ and $-\sqrt{t}\,h'(t)\to2/\sqrt{\pi}$ by the midpoint
Riemann sum with mesh $2\sqrt{t}$ for the Gaussian on the positive
half-line. Thus $1-h(t)\sim4\sqrt{t/\pi}$. Together with exponential
decay at infinity this implies $h(t)\le e^{-c\sqrt{t}}$ for some $c>0$.
Set $s=D\sqrt{t}$ and apply dominated convergence to get
$$
 D^2\tau_D\longrightarrow\int_0^\infty 2s e^{-4s/\sqrt{\pi}}\,ds
 =\frac{\pi}{8}.
$$
Hence the limiting slope in (5) is **$4/\pi$**, compared with **$e/2$**
in the product class, a reduction of about 6.3%. This is an iterated
limit, with large boxes first. It gives no uniform estimate on the box
size needed to approach the limiting coefficient.

| Dimension | Product trial in Tan et al., Eq. (26) | Joint limit (5), numerical |
| --- | ---: | ---: |
| 2 | 7.12130–7.12132 | 7.11354 |
| 3 | 8.29272–8.29274 | 8.26371 |

The last column uses numerical quadrature. It is not an interval enclosure.
The identification of the continuum product trial with a torsion quotient
is already in [Tan et al., Section V and Eq. (29)](https://arxiv.org/abs/2612.35848).
The steps carrying the result to joint weights here are the discrete
positive partition of the source and the adjustment at the bond centers.


## Verification

[BoxWeights.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxWeights.lean)
proves (3), the moment estimate, (1), and the extension to summed coefficients.
In namespace `TNLean.PEPS.BoxWeights`, see `Weights.mass_le`, `moment_le`,
`Weights.Budget.scaled`, `Weights.threshold_lower_bound` and
`Weights.scaled_family`. The lower-limit comparison, translation from
a Hamiltonian coefficient budget, and numerical table are interpretations
of the finite inequalities.

[BoxTorsion.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxTorsion.lean)
proves the maximum principle, positive partition, and (4). See
`part_nonneg`, `Weights.Budget.torsion_bound` and
`Weights.torsion_bound_family`. The sine series, passage to the limit,
admissible trials and high-dimensional slope are outside the Lean proof.

Run the independent [finite checks](check-peps-box-weights.py) from the
repository root with `OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-box-weights.py`.
The script uses NumPy and SciPy. It checks multiplicities, signed arrays,
the discrete Poisson equation, and the full displacement table for small
trials. For the numerical examples only, the smooth profile is replaced
by discrete torsion on a refined grid and the central slab is slightly
narrower. The integral uses a small-time approximation and truncation.
