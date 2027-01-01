# A uniform upper bound with one moving vacancy

This is the upper half of [the Heisenberg ring estimate](xxx.md).
The basic idea of the real triplet solution is due to
[des Cloizeaux and Pearson](https://doi.org/10.1103/PhysRev.128.2131).
We give the error argument in detail. The number of roots is fixed
at half filling minus one in the triplet calculation. Constants
below are uniform in the two vacancies and in the choice of ordered
real solution.

Take $s=0,1$, $m=N/2-s$. Use the grid

$$
       -\frac{N-m-1}2,\quad-\frac{N-m-1}2+1,\quad\ldots,
                              \quad\frac{N-m-1}2 .
$$

Remove any $2s$ numbers (holes). For the remaining $I_j$ take the
ordered real roots of [equations (1)](xxx_vector.md). That note
establishes existence and the spin, energy and momentum formulas.

## The roots count correctly to bounded error

Use

$$
 \xi(x)=\frac{1}{2\pi(x^2+1/4)},\qquad
 K(x)=\frac{1}{\pi(1+x^2)},\qquad
 \rho(x)=\frac{1}{2\cosh(\pi x)},\qquad G(x)=\int_0^x\rho(t)\,dt .
$$

Fourier transformation gives $\rho+K*\rho=\xi$ by the multipliers
$1/(2\cosh(t/2)),e^{-|t|},e^{-|t|/2}$. Thus $G+K*G=p/(2\pi)$
by oddness, with $p(x)=2\arctan(2x)$.
Let

$$
\begin{aligned}
 D(x)&=\frac1N\sum_j(1_{\{x_j\le x\}}-\tfrac12)-G(x),\\
 Z(x)&=\frac1{2\pi}\left(p(x)-\frac1N\sum_j 2\arctan(x-x_j)\right)
                       =G(x)-(K*D)(x).
\end{aligned}
$$

The equations give $Z(x_j)=I_j/N$. At each root both one-sided
values satisfy

$$
                 |D(x_j^\pm)+(K*D)(x_j)|\le 2/N .               \tag{1}
$$

This uses only the grid with at most two holes.

**Claim.** $\|D\|_\infty\le C/N$. A direct contraction would
fail because $\int K=1$. The following argument uses the direction
of the jumps.

Put $d=\|D\|_\infty$. At the two infinities the absolute limits
are at most $1/(2N)$. Otherwise, by reflecting all roots and grid
numbers if necessary, take a right-hand maximum $D(x)=d$ at a
root $x$. Then

$$
             0\le\int K(x-t)(D(t)+d)\,dt\le 2/N .               \tag{2}
$$

There is some nonroot $y\in[x,x+1]$ with $D(y)\le-d+C_1/N$,
since the kernel is bounded below on this interval. On the other
hand all roots $w\in[x,x+2]$ satisfy
$D(w^-)\ge d-C_2/N$. Indeed $K(w-t)\le C_3 K(x-t)$ everywhere.
Apply (2) and then (1).

If there is a root in $[y,x+2]$, use the first one. Since $D$
decreases between roots, $d-C_2/N\le D(w^-)\le D(y)$, as required.
If there is none, then

$$
 \frac{C_1}N \ge D(y)-D(y+1)=\int_y^{y+1}\rho
       \ \ge\ e^{-\pi}\int_x^y\rho
       \ \ge\ e^{-\pi}(2d-C_1/N).
$$

For the middle inequality shift $[x,y]$ one unit to the right
and use $|(\log\rho)'|\le\pi$. The last inequality uses that
$D$ drops by integration and jumps only upwards. This proves
the claim, including the endpoint region where the root density
is very small. In particular

$$
       \|Z-G\|_\infty+\|Z'-\rho\|_\infty+
                         \|Z''-\rho'\|_\infty\le C/N            \tag{3}
$$

by integrability of the first two kernel derivatives. We make no
assumption that $Z$ is monotone over the whole real line.

## The energy sees the missing roots

Put $g=\pi\rho$. Then $g+K*g=\pi\xi$ is the bare positive
energy cost in the sum of [formula (3)](xxx_vector.md). Also
$\int g\,\xi=\log 2$ by Fourier transformation
($\int_0^\infty (1+e^t)^{-1}dt=\log2$). Since
$Z'=\xi-N^{-1}\sum_j K(\cdot-x_j)$, we get the exact identity

$$
     E+N\log2=N\int_{\mathbb R} g(x)Z'(x)\,dx-\sum_j g(x_j).     \tag{4}
$$

This cancellation is why an error of order $1/N$ in an individual
quantile does not accumulate into an order-one energy error.

Take $R>0$ with $\rho(R)=A/N$ for a sufficiently large **fixed**
$A$. On $[-R,R]$, (3) gives $Z'\ge\rho/2$. Increase $A$ if needed
so $[Z(-R),Z(R)]$ lies in the grid range with a margin $2/N$,
using $G(\infty)=1/4$ and
$\int_R^\infty\rho\ge\rho(R)/\pi$. The tails of the integral in
(4) after multiplication by $N$ are $O(1/N)$, since
$|Z'|\le\rho+C/N$ and $\int_{|x|\ge R}\rho=O(1/N)$.
Only $O(1)$ actual roots are outside this interval by the bound
on $D$, and each contributes $O(1/N)$.

On the interior change variable to $z=Z(x)$ and put
$F(z)=g(Z^{-1}(z))$. The derivative $F'$ has uniformly bounded
total variation. In fact

$$
 \int |F''(z)|\,dz
  = \int_{-R}^{R}\left|\left(\frac{g'}{Z'}\right)'\right|dx
  \le \pi\int_{\mathbb R}|(\rho'/\rho)'|\,dx
              +\frac{C}{N}\int_{-R}^R\frac{dx}{\rho(x)}=O(1).
$$

To check the inequality use (3), $Z'\ge\rho/2$ and
$|\rho'|+|\rho''|\le C\rho$ in the quotient derivative.
The reciprocal density integrates to order $N$ on this interval.

Tile the interior by full cells of length $1/N$ centered at grid
points $I/N$, leaving at most one cell length on each end.
The midpoint rule for $N\int F$ over the full cells thus costs
$O(1/N)$ in total. Indeed the linear term integrates to zero and
each cell error is at most its length times the variation of $F'$
there. The remainders cost $O(1/N)$ as well since within $O(1/N)$
of either endpoint $F=O(1/N)$ by (3) and the exponential tails.

An occupied midpoint normally contributes exactly $g(x_j)$.
If its actual root lies outside the interior, (3) at that root
shows its midpoint lies within $O(1/N)$ of an endpoint, so both
terms are negligible. Conversely any interior root missing a full
cell is in such an endpoint region. Only $O(1)$ grid points are
affected. Finally

$$
       g(x)=\tfrac\pi2\cos(2\pi G(x))
$$

by integration of $\rho$. Each missing midpoint therefore costs
$\tfrac\pi2\cos(2\pi I/N)+O(1/N)$ by (3). Holes outside the full
cells already have cosine $O(1/N)$. We have proved

$$
       E+N\log2=
        \frac\pi2\sum_{I\text{ a hole}}\cos(2\pi I/N)+O(1/N).    \tag{5}
$$

## Select the momentum exactly

Summing the logarithmic equations cancels the odd scattering
phase. Thus the translation angle, up to orientation, is

$$
                 m\pi+\frac{2\pi}{N}\sum_{I\text{ a hole}} I .
$$

For $s=1$ take one hole at $N/4$ and let the other run from
$-N/4$ to $N/4-1$ in unit steps. This covers offsets from
$m\pi$ of $0,2\pi/N,\ldots,\pi-2\pi/N$. Reflection covers
the negative offsets. The first hole has cosine zero and the
second gives exactly $|\sin p_{\rm ring}|$ in (5). The sole
remaining angle is $(m+1)\pi=N\pi/2\bmod 2\pi$, supplied by
$s=0$ with the full grid and no holes. This proves the upper
bound uniformly, including angles within order $1/N$ of a zero.
