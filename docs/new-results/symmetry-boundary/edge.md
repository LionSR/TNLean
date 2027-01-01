# How fast can the bottom of the spectrum move?

A bound on propagation has a consequence even when an isolated
particle is unavailable. Let $S$ be one joint energy and momentum
support in [the propagation setting](propagation.md). Use angles
modulo $2\pi$ for momenta and $d$ for arc distance. If $u$ is the
velocity in (2) there, then

$$
 (E,p)\in S,\quad E>u\,d(p,q)
 \quad\Longrightarrow\quad
 \exists(E',q)\in S,\quad |E'-E|\le u\,d(p,q).                  \tag{1}
$$

This controls the support, even where the excitations form a continuum.
For the velocity of an isolated mass shell in a gapped spin system
compare [Bachmann–Dybalski–Naaijkens, Proposition 5.2](https://arxiv.org/abs/1412.2970).
Below is a direct support argument by Gaussian localization. It is
a version of the principle that rapid analytic decay of a Fourier
transform excludes a normal to the support in that direction.

## A local supporting direction

Lift $S$ periodically to the plane. At $x_0=(E_0,p_0)\in S$ with
$E_0>0$, suppose that for some real vector $\ell$ and finite $C$,

$$
           \ell\cdot y\le C|y|^2
                  \quad (x_0+y\in S,\ |y|\text{ small}).
$$

We claim $|\ell_p|\le u|\ell_E|$. Suppose otherwise. Use the sign
of $\ell_p$ in (2) of [the propagation estimate](propagation.md).
Take a countable total set of local preparations. Add their measures
$\nu_\pm$ for that sign with strictly positive weights small enough
that the sum $\nu$ is finite on the energy-momentum cylinder and

$$
    |\widehat\nu(t,n)|\le C'(1+|t|)e^{-\mu(|n|-u|t|)}
             \quad (n\text{ of the specified sign}).
$$

For each preparation, increasing its constant first covers its
finitely many omitted $n$ by the total variation bound. Above zero
energy $\nu$ is a positive measure with support exactly $S$ there.
This uses positivity of the energy in the conjugate sector.

For $R\ge1$ use the periodic lift in the integral

$$
   F_R(z)=\int e^{-R|y|^2+iRz\,\ell\cdot y}\,d\nu(x_0+y).
$$

This is entire by Gaussian decay. For real $1\le z\le2$,
$|F_R(z)|\le C_1 e^{-c_1R}$. Indeed Fourier inversion in energy
and the Fourier series of the periodized Gaussian bound it by a
constant times

$$
 \frac1R\sum_{n\in\mathbb Z}\int_{\mathbb R}
    e^{-|(t,n)-Rz\ell|^2/(4R)}\,|\widehat\nu(t,n)|\,dt .
$$

In a ball of small fixed radius times $R$ about the center of this
Gaussian the Fourier bound is exponentially small. On the complement
use the Gaussian tail and the variation on one period.

Throughout $-b\le\mathrm{Im}\,z\le0$ for small fixed $b>0$, the
modulus of the integrand is at most $e^{-R|y|^2/2}$ on the support.
Use the assumed inequality near the origin and take $b$ small
compared with the excluded radius divided by $|\ell|$ elsewhere.
Thus $F_R$ is uniformly bounded there. Apply the subharmonic maximum
principle to $\log|F_R|$ on the rectangle with real part between
$-3$ and $3$ in this strip. The segment $[1,2]$ of its top edge
has strictly positive harmonic measure at $-ib/2$. Equivalently
extend a nonzero continuous bump supported inside that segment
harmonically, with zero data on the other sides. This gives
$|F_R(-ib/2)|\le C_2 e^{-c_2R}$.

But at this imaginary argument the integrand is positive. Away
from a fixed small ball the absolute integral is exponentially small.
Inside the ball the measure is positive and the weight on any still
smaller ball of radius $\epsilon$ is at least
$e^{-R(\epsilon^2+b|\ell|\epsilon/2)}$. Each such ball has positive
mass since $x_0$ belongs to the support. Taking $\epsilon$ small
contradicts the preceding exponential upper bound.

## From the direction to the speed

Choose the lift with $|p-q|=d(p,q)$ and $v>u$ with $E>v|p-q|$.
Minimize on the lifted closed support the coercive function

$$
             (e,s)\longmapsto \sqrt{(e-E)^2+\epsilon^2}+v|s-q|.
$$

For small $\epsilon>0$ comparison with $(E,p)$ keeps the minimizer
above zero energy. If $s\ne q$, minus the gradient satisfies the
supporting inequality by Taylor's theorem. Its angular component
has modulus $v$ while its energy component has modulus at most one,
a contradiction. Thus $s=q$. Let $\epsilon\downarrow0$ and
$v\downarrow u$ and use closedness. This proves (1).

## An edge with no particle assumption

Suppose now that the neutral spectrum fills $[0,\infty)$ in energy
and is invariant under momentum reversal. Every energy $E/2$ occurs
at some momentum by compactness. Add it to the same energy at the
opposite momentum using [fusion with the unit](momentum.md). This
puts every $(E,0)$ in the neutral spectrum. Consequently each
sector has the form $E\ge f(p)$, initially allowing $f(p)=\infty$.

By (1), $f(q)\le\max(f(p),u d(p,q))+u d(p,q)$, using energies
slightly above the maximum at $p$. Thus $f$ is finite and continuous.
On arcs where $f>0$ it is locally $u$-Lipschitz by (1), hence
$u$-Lipschitz on their closures. Splitting an arc at its first and
last zeros extends the same bound globally.

For the neutral sector $f$ is even, nonnegative and subadditive.
Its zeros form a closed subgroup of the circle. Either $f$ vanishes
everywhere or there are finitely many zeros. In the second case at
every zero $p_0$,

$$
   \lim_{h\to0}\frac{f(p_0+h)}{|h|}
             = \sup_{t>0}\frac{f(t)}t\ \in (0,u].
$$

Indeed translations by zeros preserve $f$. For fixed $t>0$ use
$t=mh+r$, $0\le r<h$, and $f(t)\le m f(h)+u r$. This proves
the lower limit and the upper bound follows from the supremum.
Thus a linear edge follows **if** the zero set is proper. This
alternative alone does not show that a particular model has a
nonzero speed, a unique zero momentum or a particle at the edge.
