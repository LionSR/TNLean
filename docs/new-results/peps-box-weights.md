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
$4/\pi$ for joint weights. **Lean proves both bounds and convergence of
the infimum for the sum-of-squares test**, including the spectral
comparison on the torus. The strictly positive scalar joint construction
and high-dimensional slope are proved on paper. For the original product
class, the uniform limiting lower bound in (8) is also formalized. The
published upper trials match it exactly.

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
**The finite inequality and its fixed-dimension limit are formalized.**
Lean uses a supremum of finite sine sums for the continuum constant.
The PDE interpretation, scalar trial construction and high-dimensional
asymptotic below are mathematical arguments outside Lean.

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
Here $\mathbb N$ includes zero. The last equality follows by expanding
the constant function in the continuum sine basis.

There is a finite comparison **in both directions**. Write $\tau_{D,m}$
for the continuum series cut off at $k_j\le m$. For $m\le n$,
$$
 \cos^{2D}\!\left(\frac{m\pi}{2(n+1)}\right)\tau_{D,m}
 \le \frac{T_n}{(n+1)^{D+2}}\le\tau_{D,n}\le\tau_D .
$$
Relative to a nonzero continuum summand the source probabilities
gain factors $(x\cot x)^2$ at $x=\alpha_{k_i}$, while the individual
energies gain factors $(\sin x/x)^2$. On $(0,\pi/2)$,
$$
 \cos x\le x\cot x\le\sin x/x\le1,
$$
where the middle inequality follows from
$\sin x/x\ge(1+\cos x)/2\ge\sqrt{\cos x}$ by $x\le2\tan(x/2)$.
Thus the product of the probability factors is at most each energy
factor, while on the smaller grid it is bounded below by the cosine
power shown. Taking $n\to\infty$ at fixed $m$ proves convergence to
the supremum. Equation (4) now gives the explicit lower bound
$$
 \ell^2 B/M_i\ge
 \frac{(\ell/(\ell+2))^{D+2}}{2D(\sqrt{\tau_D}+1/(\ell+2))^2}
 \longrightarrow\frac1{2D\tau_D}.
$$

**A discrete upper bound with $D+1$ squares.** This gives a particularly
short matching construction for the wider class. Set $m=\ell-1\ge1$.
Extend the torsion function $u$ on $\{1,\ldots,m\}^D$ by zero to the
lattice. Its autocorrelation $R(z)=\sum_x u(x)u(x+z)$ is invariant under
sign changes and coordinate permutations. Put $U=R(0)$, $V=R(e_i)$,
$W=R(e_i+e_j)$ with $i\ne j$. Then
$$
 \max_{z\ne0}R(z)=V,\quad U-V=\frac{T_m}{2D},\qquad
 0\le E:=\frac{U-2V+W}4=\frac{\langle L_i u,L_j u\rangle}{16}
 \le \frac{m^D}{16D^2}.
$$
Indeed, the nonnegative directional Laplacians imply unimodality along
each coordinate. Pairing reflected sites shows $R$ decreases outwards
on every coordinate line. Expand the differences for the two identities.
The last inequality follows by summing
$\sum_{i\ne j}z_i z_j=1-\sum_i z_i^2\le 1-1/D$ over sites and using
symmetry. It is sharp at $m=1$.

For the bond entering $x$ in direction $i$ use
$$
 w_i^0(x)=\tfrac12(u(x)+u(x-e_i)),\qquad
 w_i^j(x)=\tfrac12\mathbf1_{i=j}(u(x)-u(x-e_i)),\quad 1\le j\le D .
$$
Only the first component has nonzero sum, namely $T_m$.
For two parallel bonds the summed overlap is exactly $R$ of the
displacement. For perpendicular ones it is the average of $R$ on the
four endpoint differences. This is $K_3=(U+2V+W)/4=V+E>0$ at a corner
and at most $V$ on disjoint pairs. With $K_0=U$, $K_1=V$ one gets
$$
 \ell^2 t_\ell =
 \frac{\ell^3(\ell+1)^{D-1}}{T_m^2}
 \left(\frac{T_m}{2D}+E\right) \longrightarrow \frac1{2D\tau_D}.
$$
The proof uses no smooth approximation. The auxiliary squares work
because the directions may be averaged independently at a corner but
must use the same endpoint choice on two parallel bonds.

Here is the precise optimization in Lean. For $L>2\ell$ suppose every open
box has nonzero spectrum at least $\gamma$ and disjoint projections commute.
The torus test allows any finite number of real components. Require one
component with mass at least $S>0$ in each direction, self coefficients at
most $q$, perpendicular touching coefficients exactly $k>0$, collinear
touching coefficients within $\varepsilon\ge0$ of $k$, and disjoint ones at
most $k$. Put $M=S^2/(\ell(\ell+1)^{D-1})$. The bulk lower bound is
$$
   \frac M k\left(\gamma-\frac{q-k+2\varepsilon}{M}\right).
$$
No homogeneity or common zero vector is assumed for this spectral
statement. For the endpoint weights take $q=U$, $k=V+E$, $\varepsilon=E$,
$S=T_m$. Conversely $B=q-k+2\varepsilon$ meets (2) for the summed overlaps,
and the sum of mean coefficients dominates $M$. Therefore (4) applies.
The infimum of $\ell^2(q-k+2\varepsilon)/M$ converges to the value in (5).
The scalar constraint $K_1\le K_3$ holds for the explicit endpoint test.
The lower bound also covers criteria using the full sum of the mean
coefficients instead of a distinguished component.

**Upper bound with one positive array.** Take a smooth function $f$ on the closed unit cube,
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


## A finite comparison and certificates for the square and cube

### From windows to the spectrum

For any orthogonal projections $P_i$ in finite dimension let
$H=\sum_i P_i$. Take **arbitrary** windows $D_b$, also allowing repeats,
and suppose $H_b=\sum_{i\in D_b}P_i$ has nonzero spectrum above or at
$\gamma_b\ge0$. Let $w_{bi}$ be real and zero off $D_b$, write
$T_b=\sum_i w_{bi}P_i$ and choose any real shifts $s_b$. Completing the
square against the projection $R_b$ off $\ker H_b$ gives
$$
 T_b^2\ge\gamma_b(2s_bT_b-s_b^2H_b)
$$
because $T_b R_b=T_b$ and $\gamma_b R_b\le H_b$. In particular we can
set $s_b=0$ on auxiliary squares with signed weights.

Set $C_{ij}=\sum_b w_{bi}w_{bj}$ and fix $k>0$. On the diagonal pay
$a_{ii}=C_{ii}-k$. For $i\ne j$ pay zero when $P_i,P_j$ commute and
$C_{ij}\le k$, and $a_{ij}=|C_{ij}-k|$ otherwise. Using
$\pm\{P_i,P_j\}\le P_i+P_j$ gives
$\sum_b T_b^2\le kH^2+\sum_i(\sum_j a_{ij})P_i$. Hence every nonzero
eigenvalue of $H$ is at least $\delta$ if
$$
   k\delta+\sum_j a_{ij}\le
       \sum_b\gamma_b(2s_bw_{bi}-s_b^2\mathbf{1}_{i\in D_b})
       \quad\text{for every }i. \tag{6}
$$
This formulation works on nonperiodic domains as well.

For translated boxes on a torus of side $L>2\ell$, take $k=K_3$ and a
common $\gamma_\ell$. Each bond is in $r=\ell n^{D-1}$ boxes. Use
$s_b=S/r$ where $S$ is the common sum of weights per orientation.
Then the right hand side is $\gamma_\ell S^2/r=\gamma_\ell K_4$.
For each bond there are two collinear neighbours at cost $K_3-K_1$
and no further off-diagonal payments. (A translated displacement within
the box has a unique lift since $L>2\ell$.) Thus (6) gives exactly
$$
 \delta=p_\ell(\gamma_\ell-t_\ell),\qquad
 p_\ell=K_4/K_3,\qquad t_\ell=(K_0+K_3-2K_1)/K_4 .
$$
No symmetry of the Hamiltonian is necessary if the local gap is uniform.

### Finite optima at the sizes in the literature

The following are rational bounds for the infimum of the **unscaled**
$t_\ell$ in the joint comparison in (5), with equal weight sums per
orientation. The positive profiles need not be unimodal. Every translated
overlap was checked, including disjoint pairs. The first two numerical
columns bracket the infimum, with both endpoints strict. The last
column reports the prefactor of the supplied feasible profile.

| $D$ | $\ell$ | Lower | Upper | $p_\ell$ (rounded) |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 9 | 0.058311606 | 0.058311608 | 0.910250346 |
| 2 | 10 | 0.048934849 | 0.048934850 | 0.891006773 |
| 3 | 6 | 0.114847932 | 0.114847933 | 0.997358440 |

[Tan, Zhang and Liao, Section IV.D, Eq. (28), Fig. 6 and Appendix F](https://arxiv.org/abs/2612.35848)
give shifted Helmholtz trial thresholds below $0.05456211$ on the
$11\times11$ square and $0.136081212$ on the $7^3$ cube. For their
one-species PVBS model, use their published lower endpoints for the
local gaps. At $\lambda=3/4$ the square input is $0.05473796$,
at $\lambda=0.57$ the cube input is $0.13743112$.
With those same local inputs and system sizes the reported bulk gap
certificates change as follows.

| Box | Published bulk lower bound | Joint profile lower bound |
| --- | ---: | ---: |
| $11\times11$, $L>20$ | 0.000155 | **0.00517061** |
| $7^3$, $L>12$ | 0.001313 | **0.02252353** |

These are improvements in what the criterion certifies. The exact
torus gap of the square example is already known to be $2/25$.
The certificates take the local spectral intervals from the paper as
inputs. No optimality claim for the bulk lower bound or prefactor is
intended.

### How to check the lower endpoints

Index vectors by all $N=D\ell n^{D-1}$ bonds in one box.
Let $A$ average the two collinear neighbours, $B$ the $2(D-1)$ parallel
unit transverse neighbours, and $C$ the $4(D-1)$ perpendicular neighbours
that share an endpoint. Use the given divisors even at a boundary and set
missing values to zero. For $\theta\ge-1$, $\mu\ge0$ test the matrix
$$
 I-(1-\theta)A+\mu B-(\theta+\mu)C
       -\frac{t}{N}\mathbf{1}\mathbf{1}^{\mathsf T}. \tag{7}
$$
If it is positive definite, its quadratic form on any feasible profile,
divided by $D$, gives
$$
 tK_4 < K_0-(1-\theta)K_1+\mu K_2-(\theta+\mu)K_3
 \le K_0+K_3-2K_1 .
$$
Here $K_2$ can be the average over ordered transverse displacements.
The second step uses $(1+\theta)(K_3-K_1)+\mu(K_3-K_2)\ge0$.
Positive definiteness leaves room to increase $t$ by a common positive
amount, so it gives a strict bound on the infimum too. The test also
works with any number of square channels when the total overlap
inequalities hold and $K_4$ uses the squared norm of the
orientation-averaged vector of sums divided by $r$. The lower endpoints
do not require positivity, symmetry or unimodality of the entries.

For the upper endpoints, the search minimized the quadratic objective
at fixed total sum in the reflection and permutation invariant subspace,
near $K_1=K_2=K_3$. A tiny slack was left before rounding to integers.
The search is dispensable for verification. The script lists each
profile by its orbits, constructs all displacements by integer addition
and multiplication, and compares the thresholds and bulk bounds as
rational numbers.

For the lower endpoints the same script checks (7) on **the full space**.
The coordinate reflections commute with the three neighbour averages
and preserve the constant vector. Split into all $2^D$ parity blocks.
Each has a signed orbit basis, omitting orbits fixed by a reflection of
negative parity. Clear denominators and eliminate one positive diagonal
pivot $p$ at a time. In the Schur complement of remaining order $m$,
replace $x_ix_j/p$ by its floor and subtract $mI$ from the result.
This gives a lower matrix in the positive-semidefinite order since the
rounding error is symmetric with entries of magnitude below one. Positive
pivots down to order zero therefore certify positive definiteness by
induction. All of this uses unbounded Python integers.


## The optimal product coefficient at each fixed dimension

[Tan et al., Section V](https://arxiv.org/abs/2612.35848) leave convergence
of their optimized product thresholds at fixed $D$ open. A different
choice of mass in a discrete Dirichlet problem gives a matching lower
bound for their upper trials. In the notation of their Eqs. (4) and (25),
$$
 \lim_{\ell\to\infty}b_{D,\ell}=\Phi_D(a_D)=
 \frac{2a_D^2}{D-1}
 \left(\frac{D-1}{D(1-\tanh(a_D)/a_D)}\right)^D,
 \tag{8}
$$
where $a_D$ is the unique positive root of
$$
 G_D(a)=(D+2)(a-\tanh a)-Da\tanh^2a=0.
$$
The lower bound below is uniform over all products in that paper.
The upper bound uses their construction and Eq. (25) at $a=a_D$.
In particular the optimum is over **all** admissible products even
though a single Helmholtz trial attains it in the limit.

| $D$ | Prior lower | Prior upper trial | Product limit | Joint limit |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3.37500 | 7.12132 | 7.12131 | 7.11354 |
| 3 | 4.74074 | 8.29274 | 8.29273 | 8.26371 |

The two limit columns are numerical evaluations. The strict improvement
from product to joint profiles holds for every fixed $D\ge2$, independently
of rounding. Indeed equality in the continuum torsion quotient forces a
multiple of the torsion function by Cauchy–Schwarz in the Dirichlet
inner product. The product of the optimal Helmholtz factors cannot have
constant Laplacian. Taking the limit to the interior of one face would
leave a nonzero constant times the product of the remaining factors,
which varies along that face.

**Finite estimate.** Write $r=D-1$. Pad the bond profile $c$ at its first
entry by zero, so its cyclic first differences count both ends. Normalize
$c$ and the transverse profile $d$ to have squared norm $n$. Write $p,q$
for their positive means, $b=1-\langle c,Tc\rangle/n$,
$P=\langle c,d\rangle/n$. The normalization leaves the threshold unchanged.
For the positive reversal-symmetric profiles of the paper, the collinear
condition gives $P^2\ge1-b$, with $P\ge0$. Then
$$
 M=K_4/K_0=(n/\ell)p^2 q^{2r},\qquad
 t_\ell=(2b+P^2-1)/M\ge b/M.
$$
The zero endpoint and nonzero norm imply $b>0$.
Since $q^2\le1$ and $(q-p)^2\le2(1-P)\le2b$,
$$
 q\le p(1+\sqrt{2t_\ell n/\ell}).
$$
Put $I(a)=1-\tanh a/a$ and
$F_D(a)=\frac{2a^2}{r}\left(\frac r{D I(a)}\right)^D$.

Choose the mass **from the measured energy**,
$m=2rb=4\sinh^2 x$ with $x>0$, and set $a=nx$.
For $i=0,\ldots,n$ let
$u_i=1-\cosh((2i-n)x)/\cosh a$.
The endpoints vanish, $(2+m)u_i-u_{i-1}-u_{i+1}=m$ in the interior,
and summing the hyperbolic cosines gives
$$
 U=\frac1n\sum_{i=0}^{n-1}u_i
   =1-\frac{\tanh a}{n\tanh x}\le I(a).
$$
Use the form given by the sum of products of first differences plus
$m$ times the dot product. In this form the $c,c$ entry is
$(2b+m)n$, the $u,u$ entry is $mnU$ and the $c,u$ entry is $mnp$.
Cauchy–Schwarz gives $mp^2\le(2b+m)U$, hence $rp^2\le DI(a)$.
Since $2a^2\le n^2 r b$, this yields
$$
 F_D(a)p^{2D}\le n^2b.
$$

**Minimizing the scalar expression.** The derivative of $F_D$ on the
positive axis has the sign of $G_D$. The derivative of $G_D$ is
$\tanh a\,(\sinh(2a)-2Da)/\cosh^2a$.
Since $\sinh(2a)/(2a)$ increases strictly from one to infinity,
$G_D$ first decreases from zero and then increases to infinity.
This proves existence and uniqueness of the positive root and
minimality of $F_D(a_D)$.
For $J=1-3\tanh(a)/(2a)+1/(2\cosh^2a)$, the integral of the
**square** of the profile, the trial in Eq. (25) is
$\Phi_D(a)=2a^2(I-J)J^r/I^{2D}$. At the root $DJ=rI$,
so $\Phi_D(a_D)=F_D(a_D)$.

Combining the estimates gives for **every** $\ell\ge1$
$$
 \boxed{\displaystyle
 \Phi_D(a_D)\le \ell^2 t_\ell\,(n/\ell)^3
          (1+\sqrt{2t_\ell n/\ell})^{2(D-1)}.} \tag{9}
$$
This proof of (9) needs no transverse shift condition or shape assumptions
beyond the stated alignment and collinear inequalities. Every constant
strictly below $\Phi_D(a_D)$ is eventually below all scaled thresholds,
since under $\ell^2t_\ell\le C$ the correction tends uniformly to one.
This proves the lower half of (8), with the matching upper half as
specified above.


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
`Weights.torsion_bound_family`. The calculation of the spectrum and the
fixed-dimension lower limit are in
[BoxSpectrum.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxSpectrum.lean).
See `Sine.rigidity_le_cutoff`, `Sine.cutoff_le_rigidity`,
`Sine.tendsto_rigidity` and `BoxWeights.eventually_lt_scaled`.
[BoxAutocorrelation.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxAutocorrelation.lean)
proves the displacement estimates used in the discrete upper bound.
See `Lattice.corr_le_axis`, `Lattice.corr_loss`, `Lattice.excess_eq`
and `Lattice.excess_le`.
[BoxEndpoints.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxEndpoints.lean)
proves the spectral upper construction and convergence of the infimum.
See `Endpoint.test`, `Endpoint.gap`, `Endpoint.tendsto_threshold`,
`Torus.Test.lower` and `Torus.tendsto_optimum`. The numerical displacement
checks are in `endpoint_test` below.
The interpretation as PDE torsion and high-dimensional limit use
analysis outside Lean.

[BoxComparison.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxComparison.lean)
proves (6) and its uniform specialization, including the operator step
from local spectra to the bulk. See `BoxComparison.gap` and
`BoxComparison.uniform_gap`. The scalar dual implication is
`BoxComparison.dual_bound`. The torus reduction and the counts for
an arbitrary finite profile are proved in
[BoxTorus.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxTorus.lean).
See `Torus.Test.gap`. The explicit integer matrices, finite certificates
and PVBS applications are outside Lean.

[BoxProduct.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxProduct.lean)
proves the discrete resolvent estimate, the existence and uniqueness
of the positive parameter, scalar minimality, (9), and the eventual
uniform lower bound in (8). See `BoxProduct.exists_unique_parameter`,
`dual_min`, `trial_eq_dual`, `Profiles.trial_bound` and
`eventually_lt_scaled`. The upper bound in (8) comes from Tan et al.
The comparison to the continuum joint optimizer is outside Lean.

Run the [exact checks](check-peps-box-weights.py) from the repository root
with `python3 docs/new-results/check-peps-box-weights.py --exact`. This
requires only Python 3. For the numerical checks as well, run
`OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-box-weights.py`.
These use NumPy and SciPy. The script checks multiplicities, signed arrays,
the discrete Poisson equation, and the full displacement table for small
trials. For the numerical examples only, the smooth profile is replaced
by discrete torsion on a refined grid and the central slab is slightly
narrower. The integral uses a small-time approximation and truncation.
