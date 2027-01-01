# Why the periodic ground slope is small

Use the [periodic row](rows.md) and its [normalization](row_scale.md).
Write $s=\lambda/2$. We prove $D_{E_{\min}}=O(1/L)$. Knowing
only the extensive part of the ground energy would not suffice.
We use one special value of the row, then control its derivative
at the edge of the analytic strip.

## A lower bound at the isotropic point

At $s$ the row is real symmetric and entrywise nonnegative. Denote
its Perron root by $\rho_L$. The matrix is irreducible. Its graph
contains the shift. A one-height update preserving all edges is
reachable in two steps, via the shifted old walk, since each vertical
edge of the intermediate walk is allowed for both walks. Lowering
successive maximum heights by two reaches an alternating $0,1$
walk, and a shift connects the two parities. The Perron vector is
thus strictly positive, invariant under $U$, and a ground vector of
$H$ by commutation and nonnegativity of $-H$.

For even $L,M$, rotating the rectangular torus gives

$$
                  \mathrm{Tr}\,T_L(s)^M=\mathrm{Tr}\,T_M(s)^L .
$$

The square root height gauge cancels. We will show

$$
                 \lim_{M\to\infty}\rho_M^{1/M}= r(s).            \tag{1}
$$

Since the right trace includes $\rho_M^L$ and all its terms in an
eigenbasis are nonnegative, taking $M$-th roots at fixed $L$ gives
the crucial **one-sided** inequality $\rho_L\ge r(s)^L$.

### Checking the bulk input

Expand every face at $s$ in its two planar smoothings, with common
weight $w=\sin s$. The height sum gives a factor $\delta$ for
each contractible loop. For $n$ noncontractible loops the remaining
factor is $\mathrm{Tr}\,G^n$ for $G$ the adjacency of $A_{k+1}$,
including $\mathrm{Tr}\,1=k+1$ when $n=0$.

Here are details of this evaluation. Regard the corners as the
regions between the smoothing arcs. Each turn has the fourth root
of the ratio of the inside to the outside height weights $g$, with
inverse ratio for a turn in the opposite direction. This symmetric
turn gauge is the given face weight multiplied by
$(g_a g_c/(g_b g_d))^{1/4}$. These factors cancel in the product. A simple
contractible loop turns through four net quarter-turns, giving
$g_{\rm in}/g_{\rm out}$. Sum innermost heights first and use
$Gg=\delta g$. A simple essential loop on a flat torus has zero
net turning since it is isotopic to a straight primitive loop.
Disjoint essential loops are parallel, leaving a cyclic height walk.
Their number $n$ is even since both periods are even and the
smoothed grid has trivial mod-two homology. Also $n\le L+M$ by
intersection with the two coordinate cuts.

Alternatively orient the loops, giving each left and right turn
weights $e^{\pm i\lambda/4}$. Summing orientations gives $\delta$
per contractible loop and $2$ per essential loop. Summing first
over compatible smoothings gives precisely the ice weights
$a=b=w$, $c=2w\cos(\lambda/2)=\sin\lambda$. Indeed adjacent incoming
arrows admit one smoothing with opposite turns and alternating
incoming arrows admit two with equal turns. Since
$\delta^n\le\mathrm{Tr}\,G^n\le(k+1)\delta^n$ for even $n$,
the logarithms of the two positive torus partition sums differ by
at most $O_k(L+M)$. Their per-face limits agree.

By [Duminil-Copin, Kozlowski, Krachun, Manolescu and Tikhonovskaia,
Theorem 1, (2), (5)–(6)](https://arxiv.org/abs/2012.11675),
with $\zeta=\lambda$, $\theta=\pi/2$, the limiting logarithm is

$$
   \log w+\int_{\mathbb R}
      \frac{\sinh(\lambda t)\sinh((\pi-\lambda)t)}
           {2t\cosh(\lambda t)\sinh(\pi t)}\,dt .
$$

This equals $\log r(s)=(P*b_2)(0)$. Indeed
$\log w=(P*(b_0+b_2))(0)/2$ by harmonicity, with the integrable
boundary logarithm obtained by a limit. At frequency $2t$ the
Fourier transforms of $P$ and $b_2-b_0$ are respectively
$1/\cosh(\lambda t)$ and

$$
 \sum_{j\ge1}\frac{1-\cos(2j\lambda)}{j^2+t^2}
        =\frac{\pi\sinh(\lambda t)\sinh((\pi-\lambda)t)}
                     {t\sinh(\pi t)} .
$$

Expand the log-sine difference as
$\sum_{j\ge1}e^{-2j|y|}(1-\cos(2j\lambda))/j$ and use the cosine
series of $\cosh((\pi-x)t)$ on $0\le x\le2\pi$. This proves (1)
by taking the time limit first for the symmetric row. No estimate
on finite Bethe roots is used.

## Controlling the derivative

Take the eigenvalue $f$ on the positive ground line and put
$v=-\log|f|$ as in the [row derivative estimate](current.md).
By (1), the fixed-width lower bound and normalization,

$$
        0\le v(s)\le h_L(s)=O(1/L).
$$

Here is why a bound in the **middle** controls the slope at the
**edge**. Use the same positive Green and Poisson terms as in
[that estimate](current.md). A zero $x_j+i y_j$ contributes
$\operatorname{arctanh}(\sin(a_* x_j)/\cosh(a_* y_j))$ to $v(s)$.
Its inward derivative at zero is at most $2a_*$ times this for
all large $L$, by the location of the zeros in (3) there. The
Poisson kernels at the middle are proportional to
$1/\cosh(a_* t)$. Outside $|t|\le1$ the edge derivative kernels
are bounded by constant multiples of these. On $|t|\le1$ the
derivative contribution is exponentially small by the same
boundary estimate. Thus $0\le D_{E_{\min}}=\partial_x v(0)
\le C v(s)+O(e^{-cL})=O(1/L)$.
