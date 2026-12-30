# Open square patches and the cost of diagonal neighbours

Consider arbitrary orthogonal projections $P_x$ indexed by a finite
subset $\Lambda\subset\mathbb Z^2$. Require only commutation for
$\|x-y\|_\infty\ge2$. A PEPS example is the canonical parent penalty of
each two-by-two patch of cells of an open grid. Two such patches may
overlap on an edge **or at one corner**.

Fix $m\ge2$. Let $\gamma\ge0$ bound the nonzero spectrum of the sum of
projections in **every translate** of $\{0,\ldots,m-1\}^2$ intersected
with $\Lambda$, including the smaller intersections at the boundary.
This convention includes holes and irregular shapes. In a rectangle,
the nonempty intersections are rectangles. No condition is imposed on
the dimension of the kernel.

## An explicit bound with two squares

Let $u$ solve the discrete Dirichlet problem
$$
  4u(x)-\sum_{|e|_1=1}u(x+e)=1
$$
on the $m$ by $m$ square, with zero exterior values. Put
$T=\sum_xu(x)$, $R(z)=\sum_xu(x)u(x+z)$,
$U=R(0)$, $V=R(1,0)$ and $W=R(1,1)$. Set
$$
  \lambda=\frac{V-W}{V+W},\qquad k=(1+\lambda)W=(1-\lambda)V,
  \qquad M=\frac{T^2}{m^2}.
$$
The nonzero spectrum of $H=\sum_{x\in\Lambda}P_x$ is bounded below by
$$
  \boxed{\frac M k (\gamma-t_m)},\qquad
  t_m=\frac{(1+\lambda)(U-W)}{M}
  \le b_m(1+b_m), \qquad b_m=\frac{m^2}{2T}. \tag{1}
$$
The spectral statement allows $H$ with a degenerate kernel. For a
frustration-free model it bounds the gap above that kernel.

For perspective, [Lemm and Mozgunov](https://arxiv.org/abs/1801.08915)
established open-boundary finite-size criteria of inverse $3/2$ power.
[Anshu, Theorem C.1](https://arxiv.org/abs/1909.01516) already gives
inverse-square scaling for inhomogeneous plaquette systems, using
detectability and coarse graining. That theorem tests fixed-size
rectangles. Formula (1) requires clipped translates as well. The point
here is the coefficient, the small number of squares, and the general
commutation hypothesis. In the [bond comparison](peps-box-weights.md)
one tests a different interaction graph and obtains a different constant.

### The mechanism

At each translate test the two weighted sums with weights
$$
 u(x), \qquad \sqrt{\lambda}(-1)^{x_1+x_2}u(x).
$$
There is a common local gain only from the first component. Completing
the square against the excited-space projection of the local sum gives
a lower estimate $\gamma M H$ after summing translates and components.
Indeed each index occurs in $m^2$ windows, once in each possible position.
The completion parameter is $T/m^2$ for the first component and zero for
the second. The proof of this comparison is [here](peps-box-weights.md#from-windows-to-the-spectrum).

The pair coefficient at displacement $z$ is
$[1+\lambda(-1)^{z_1+z_2}]R(z)$, equal to $k$ at all eight neighbours.
This costs only a small extra self coefficient. For comparison, using
only $u$ and $k=V$ charges $U-V$ at each index and $V-W$ on each of the
four diagonal neighbours in the absolute-error estimate. Since
$V-W\sim U-V$ at large $m$, the leading cost changes from five
nearest-neighbour losses to two.

Here is why every other coefficient is at most $k$. Directional
Laplacians $p_i=L_i u$ are nonnegative and sum pointwise to one.
By symmetry and concavity along each coordinate, $R$ decreases outwards
in that coordinate. It thus suffices to prove
$$
   R(2,0)\le 2V-U\le W. \tag{2}
$$
The second inequality follows from
$4(U-2V+W)=\langle p_1,p_2\rangle\ge0$.
On each horizontal line let $b$ be the common value at the two ends and
put $f(x)=u(x+e_1)+u(x-e_1)-b$. This is nonnegative inside for $m\ge2$
and vanishes one step outside the square along this line. Thus
$$
   0\le\langle p_1,f\rangle
      =\langle u,L_1 f\rangle=4V-2U-2R(2,0).
$$
The same reasoning in dimension $D$ gives the additional estimate
$0\le R(2e_i)+3U-4V\le m^D(m+2)/(4D)$. Twice this expression is
$\sum p_i(p_i+b)$ and $2b\le m$ by telescoping the slopes from $b$
to $-b$ with increments of modulus at most one.

Nonoverlapping pairs commute, so their anticommutators are positive.
The upper estimate on the sum of squares is consequently
$kH^2+(1+\lambda)(U-W)H$. This proves the gap formula. Finally
$U-V=T/4$, $V-W\le T/4$, $0\le\lambda\le1$ and $U\ge M$ imply
$\lambda M\le\lambda U\le T/2$, proving the upper bound on $t_m$.

## The finite optimum and its limit

Consider a finite family of signed weights supported on the $m$ by $m$
window. Sum overlaps over components and translations. Require self
overlap at most $q$, a common positive value $k$ at the eight neighbours,
and every other overlap at most $k$. Let $S>0$ be a lower bound on the
sum of one component. Write $t_m^*$ for the infimum of $m^2(q-k)/S^2$
over this class. Then
$$
 \frac{m^2}{2T+m(m+1)/4}\ \le\ t_m^*\ \le\ t_m\ \le\ b_m(1+b_m). \tag{3}
$$
In particular the explicit construction is within a factor
$(1+b_m)(1+m(m+1)/(8T))=1+O(m^{-2})$ of the optimum. Using
$T/m^4\to\tau_2$, the [square torsion constant](peps-box-weights.md#the-joint-weight-optimum),
$$
 \lim m^2 t_m^*=\lim m^2t_m=\frac1{2\tau_2}\in(14.227076884,14.227076885).
$$
The lower bound applies also if the local gain uses the sum of the
squared masses of all components. It needs only the **average** of the
four diagonal overlaps as a lower bound on $k$. It constrains this
class of coefficient comparisons. Other operator arguments, different
windows, or interaction-specific information could improve the result.

### Why diagonal steps alone give the leading obstruction

For one component $f$ let $D(f)$ be the loss between its squared norm
and the mean overlap at $(\pm1,\pm1)$. These steps preserve the checkerboard
colour. A direct substitution of diagonal energy for ordinary energy
would miss the slowly varying alternating modes. Instead set
$L=L_1+L_2$ and $v=Lf/8$. Denote the ordinary and signless energies by
$E(g)=\langle g,Lg\rangle$ and $E_+(v)=\langle v,(8I-L)v\rangle$.
Expanding the four shifts gives
$$
\begin{aligned}
 D(f)&=\tfrac12 E(f)-\tfrac14\langle L_1 f,L_2 f\rangle,\\
 2D(f)&=E(f-v)+E_+(v)+\tfrac18\|(L_1-L_2)f\|^2.
\end{aligned}
$$
Test the first term against $a u$. The signless energy sums
$(v(x)+v(y))^2$ over the $2m(m+1)$ edges including exterior edges.
Every vertex occurs four times, so complete a square at $a/4$ on
each edge. Adding gives
$$
    2D(f)\ge 2a\sum_x f(x)-a^2\left(T+\frac{m(m+1)}8\right).
$$
Maximize in $a$, then add over components. Their total diagonal loss is
at most $q-k$. This proves (3).

## Finite examples

| Patches per side $m$ | Threshold $t_m$ | Prefactor $M/k$ |
| ---: | ---: | ---: |
| 3 | 0.61010445 | 1.67234409 |
| 4 | 0.41369769 | 1.31316325 |
| 6 | 0.22767693 | 1.05618989 |
| 8 | 0.14436302 | 0.95454064 |
| 10 | 0.09977356 | 0.90036875 |

The table entries are rounded. At $m=10$, rounding the bounds in (3)
outwards gives $0.097132807<t_{10}^*<0.099773559$ using the checkerboard
trial. Its threshold is less than $1.02719$ times optimal.

For example $m=10$ and $\gamma=0.1024$ give a bulk lower bound above
$0.00236$. This is a conditional certificate. No local spectrum for a
particular physical system is assumed to have been computed.

## A bounded boundary test for a two-dimensional PEPS

Combine (1) with the [single-boundary test](peps-one-boundary.md).
Give a region of a finite graph two integer coordinates so that each
changes by at most one on internal edges. Coordinates need not separate
vertices. Each cell may contain an entire block of physical sites. On
an open square lattice one can use the two ordinary coordinates or
group consecutive layers. Use a penalty $Q_T$ for each array $T$ of
two by two cells. It projects off the image of the open map of $T$.

In the strip argument one first tested an overlap as tall as the
entire system. Here the **same Hamiltonian** admits this finite test.

* In every $3\times h$ array with $2\le h\le m+1$, use the central
  column as the middle region, with the other columns as attachments.
  Require relative product error at most $\varepsilon<1/2$.
* In every $2\times3$ array use the central row and require relative
  product error at most $\eta<1/2$.

These errors refer to the Gram forms of the middle regions, with exposed
bonds left open. The same gap follows from either of two weaker inputs,
chosen independently at each pair.

1. Use [one correction with the right attachment fixed](peps-exact-gluing.md)
   and the same target error. This allows the tensor on the right of
   the column or above the row to enter the test.
2. Solve the linear gluing equations for the middle and right tensors
   and check the Friedrichs cosine only for the actual pair of strips.
   Only the linear equations need to work with every earlier prefix.

This separates the identification of the kernel from the quantitative
angle calculation. For example an injective middle tensor automatically
passes the linear equations. The angle may still depend on all three
actual tensors.

A translated $m\times m$ square of tile indices clips
to a rectangle. Its cells occupy at most $m+1$ rows. Two strip comparisons
on this rectangle give a bound
$\gamma=(1-2\varepsilon)(1-2\eta)$ above its kernel, even if a local
open map vanishes. Substituting into (1) gives a gap above the full
ground space. For each fixed pair of errors below $1/2$ one can choose
$m$ independently of both system sizes. For instance, errors at most
$0.34$ require only $3\times h$ arrays for $h\le11$ and $2\times3$
arrays to certify a patch gap above $0.00236$.

For the original interaction, suppose positive terms on nonempty
supports kill the open space on their respective supports. Every
support in the region should fit inside some tile, as it does for
edges. If on each tile the sum of contained terms dominates $gQ_T$
with $g>0$, then the full parent has the same kernel as the patch
parent and at least $g/4$ times its certified gap. The factor four
counts the maximum multiplicity of a term.

**Why the kernel matters.** A singular PEPS can pass every bounded
test with error zero and retain several ground states. Take the binary
copy tensor on a square lattice of width at least three and height
above $m+1$, with one site per cell. Each middle region is connected
and has at least one exposed bond. Its Gram matrix is diagonal, equal
to one exactly on constant virtual strings. This factors into the two
commuting indicators of constancy on $LE$ and on $ER$ because $E$
contains a bond. Every proper tile admits both constant physical
strings separately, whereas the closed PEPS is their sum. Thus the
two tests can certify a gap without identifying the common kernel
with the span of the closed PEPS. This example is an analytic check.
[An additional injectivity check](peps-exact-gluing.md) on just the
$1\times2$ overlaps of the shortest column tests guarantees uniqueness
for a nonzero closed PEPS without changing the gap estimate.

## Verification

[Plaquette.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/Plaquette.lean)
proves the clipped-window transfer `Test.gap`, the checkerboard identity
`score_profile`, all displacements `profile_test`, the spectral theorem
`gap` and `threshold_le` in namespace `TNLean.PEPS.Plaquette`.
[BoxAutocorrelation.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxAutocorrelation.lean)
proves (2) and the two-step error bound in any dimension.
[PlaquetteOptimal.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/PlaquetteOptimal.lean)
proves the finite estimate, both limits and the ratio bound in (3).
See `family_mass`, `Test.lower`, `bounds`, `near_optimal`, `tendsto_threshold`
and `tendsto_optimum`.

[FinitePatches.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/FinitePatches.lean)
proves the bounded PEPS tests, including `StripCover.rect_gap`,
`finite_spectrum`, `finite_gap`, `eventually_finiteBound_pos` and
`finite_bulk_gap` in `TNLean.PEPS.Overlap.StripCover`. The square
specialization `Square.finite_gap` uses the patch family in
[StripGap.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/StripGap.lean).

Running `python3 -S docs/new-results/check-peps-box-weights.py --exact`
from the repository root solves the discrete equations over the rationals
and checks all displacements, the finite table and the conditional
example outside Lean.

The numerical enclosure of the limiting constant is also a separate exact
calculation. In $64\pi^{-6}\sum_{i,j\ {\rm odd}>0}1/(i^2j^2(i^2+j^2))$
retain $i,j\le N=4096$. Round down each unscaled summand to a multiple
of $10^{-28}$ and include one unit per term for the upper bound. The
unscaled tail is at most $4/(3N^3)$ by summing $i^{-4}j^{-2}$ on one
tail and exchanging indices on the other, using $\sum j^{-2}\le2$.
The alternating arctangent series in Machin's formula bounds $\pi$.
