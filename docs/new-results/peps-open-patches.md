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

## Finite examples

| Patches per side $m$ | Threshold $t_m$ | Prefactor $M/k$ |
| ---: | ---: | ---: |
| 3 | 0.61010445 | 1.67234409 |
| 4 | 0.41369769 | 1.31316325 |
| 6 | 0.22767693 | 1.05618989 |
| 8 | 0.14436302 | 0.95454064 |
| 10 | 0.09977356 | 0.90036875 |

For example $m=10$ and $\gamma=0.1024$ give a bulk lower bound above
$0.00236$. This is a conditional certificate. No local spectrum for a
particular physical system is assumed to have been computed.

## Verification

[Plaquette.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/Plaquette.lean)
proves the clipped-window transfer `Test.gap`, the checkerboard identity
`score_profile`, all displacements `profile_test`, the spectral theorem
`gap` and `threshold_le` in namespace `TNLean.PEPS.Plaquette`.
[BoxAutocorrelation.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoxAutocorrelation.lean)
proves (2) and the two-step error bound in any dimension.
Running `python3 -S docs/new-results/check-peps-box-weights.py --exact`
from the repository root solves the discrete equations over the rationals
and checks all displacements, the finite table and the conditional
example outside Lean.
