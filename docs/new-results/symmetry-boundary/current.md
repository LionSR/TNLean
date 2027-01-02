# The same transfer estimate controls energy current

Use the [periodic transfer formula](rows.md). It is convenient to
measure energy in units for which the dimensionless Hamiltonian and
its current are

$$
 h_j=\frac{D_j-\cos\lambda}{\sin\lambda},\quad
 K_L=-\sum_j h_j+\text{ground subtraction},\quad
 J_L=i\sum_j[h_j,h_{j+1}],\qquad a_*=\pi/\lambda .
$$

Thus $K_L=(\delta/\sin\lambda)(H-E_{\min})$. The conclusion is the
uniform simultaneous eigenvalue bound

$$
       |J_L|\ \le\ (a_*+o(1))K_L+o(1).                          \tag{1}
$$

The little-oh terms are independent of the eigenline. No assumption
on the density of excitations enters the proof.

## Where the row can vanish

Use [the two-row estimate (1)](row_scale.md) throughout
$|\mathrm{Re}\,z|<\lambda/2$. For clarity write
$\epsilon_L=\tanh((\log C)/L)$ with $C\ge1$.

Let $f$ be a common eigenvalue after normalization by $m_L$.
Every zero $z_j=x_j+i y_j$ in $0\le x_j\le\lambda$ obeys

$$
        \frac{|\cos(a_* x_j)|}{\cosh(a_* y_j)}
                       \le\epsilon_L .                                               \tag{3}
$$

On the left half use the estimate and
$|\tan(\pi z/(2\lambda))|^2=(1-r)/(1+r)$ with
$r=\cos(a_*x)/\cosh(a_*y)$. On the other half use
$f(\lambda-\bar z)=\overline{f(z)}$. Thus zeros at bounded height
approach the middle of the strip. A statement uniform in height,
as in (3), will be useful below.

## Normal derivative and current

Write $v=-\log|f|$. It is nonnegative. At zero,

$$
           v_x(0)=D_E,\qquad |v_{xy}(0)|=|J_L|
$$

on the given eigenline. To see the second equality, differentiate
the row after undoing the shift. A single insertion is $h_j$.
Two insertions on adjacent sites occur in the order $h_j h_{j+1}$,
since the output height on the right enters the face on its left.
Other pairs commute. Subtracting the square of the first derivative,
the logarithmic second derivative of the unnormalized row is

$$
           \sum_j [h_j,h_{j+1}] + \sum_j(-1-h_j^2).
$$

The last sum is scalar since
$D_j$ has eigenvalues $0,2\cos\lambda$, so $h_j^2=\cot^2\lambda$.
The scalar normalization also has real logarithmic derivatives on
the real interval. Taking the imaginary part proves the assertion.
In particular $J_L$ commutes with the rows and vanishes on the real
Perron vector.

Use the Green representation of $v$ in the full strip, with one
positive Green function per interior zero counted with multiplicity,
and the Poisson integral of its nonnegative edge values. Here the
representation follows directly by subtracting the finitely many
logarithmic poles and extending the remaining harmonic function from
its boundary. At a boundary zero the Poisson integral has the same
logarithmic singularity, by the upper half-plane formula for
$\log|w-w_0|$ at a real $w_0$. At both ends the growth is at most
linear since the eigenvalue before normalization is a trigonometric
polynomial. Uniqueness follows by the strip barrier.

At the left edge point $iy$ an interior zero contributes to the
inward derivative the positive quantity

$$
   \frac{a_*\sin(a_*x_j)}
        {\cosh(a_*(y-y_j))-\cos(a_* x_j)} .
$$

This follows by mapping with $\exp(i a_* z)$ and differentiating
the logarithm of the ratio of distances to the reflected zero and
to the zero. At $y=0$ the absolute derivative of this quantity
divided by the quantity itself is at most
$a_* /(1-\epsilon_L)$ by (3).

For the edge integral the two kernels giving the inward derivative
at zero are positive multiples of

$$
      (\cosh(a_* t)-1)^{-1},\qquad(\cosh(a_* t)+1)^{-1},
$$

respectively for data on the left and right edges at height $t$.
These and their first height derivatives may be used at zero since
both edge values vanish to order at least $L$ there. This can also
be checked by differentiating the interior kernels first and passing
to the boundary, with bounds $C/|t|^2$ and $C/|t|^3$ near zero.
For $|t|\ge R$ the absolute ratios of derivative to kernel are at most
$a_*\coth(a_*R/2)$. On $|t|\le R$ the boundary values of $v$ are
at most $C_R|\tanh(a_*t/2)|^L$ for all large $L$, by the two-row estimate and
normalization. The derivative contribution on this compact interval
therefore tends to zero uniformly. First choose $R$ large and then
$L$ large. Summing the positive contributions proves

$$
                   |v_{xy}(0)|\le (a_*+o(1))v_x(0)+o(1).
$$

Finally $v_x(0)=K_L+D_{E_{\min}}$ on the eigenline. The
[ground slope bound](row_ground.md) proves (1). This gives control
of a current by excitation energy, with the same constant as the
small-momentum lower bound.
