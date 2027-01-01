# A propagation bound with an arbitrary exterior

This is the analytic step of [the residual charge theorem](residual.md).
Ordinary exponential clustering of two local observables would leave
two problems. Our first insertion changes representation. The other
can exchange the two entire exteriors of an interval and need not be
a product of left and right operations.

Use the fusion chain $D$ with ground vector $\Omega$ and
representations of [the charge calculation](charged.md), now for
two-sided local charges over $D$. Write
$T_x\xi=x\otimes\xi:H\to H_Y$ for insertion of $x\in Y$.
The operation $x^\sharp\in\bar Y$ is contraction of $x^*$ with a
standard cup as in [the propagation argument](propagation.md).
Use the conjugate choices on the dual, so double application
recovers $x$. This operation reverses both actions and
$\|x^\sharp\|\le\sqrt{d_Y}\|x\|$. It preserves finite interval
localization, directly by bending the output of
$x:X_I\to X_I F Y$ in the finite matrix picture.

Let $J$ enlarge an interval $I$ by $r$ sites at both ends. Suppose

* $x$ is a field on $I$ of norm at most one,
* $P:H_Y\to H$ has norm at most one and intertwines **all of $D(J)$**,
* $K_Y\ge g>0$ and $K_{\bar Y}\ge0$.

There are constants $C,\mu,u>0$ independent of $I,r,x,P,g$ such that,
for $r\ge1$ and $gr\ge 2u$,

$$
 \left|\langle\Omega,P T_x\Omega\rangle\right|
       \le C\left(e^{-\mu r/2}+e^{-gr/(8u)}\right).               \tag{1}
$$

It suffices to use intervals large enough for fixed frames. The
constants may be taken uniform over the finitely many simple charges.
The same bound applies to pairs of charges on independent copies,
using the sum interaction. The norm here is the module norm, or
equivalently the norm of the finite matrix of the field.

## How to move the exterior to the other side

Choose a left frame $u_i$ on a fixed small subinterval of $J$.
Equivalently the $u_i^\sharp$ form a finite right frame of
$\bar Y$. Such frames come from splitting the target into copies of
the source and remain frames on enlargement. Put

$$
             P^\flat=\sum_i T_{u_i^\sharp} P T_{u_i}:H\to H_{\bar Y}.
$$

Its norm is bounded by the fixed sum of the products of frame norms.
For any field $w$ on $J$ one has the exact identity

$$
                      P T_w=T_{w^\sharp}^*P^\flat .               \tag{2}
$$

Indeed the right side is
$\sum_i\pi(\langle w^\sharp,u_i^\sharp\rangle)P T_{u_i}$.
Each coefficient belongs to $D(J)$, so move it past $P$. The result
is $P T_w$ by taking the sharp of the right frame expansion of
$w^\sharp$. This avoids any need to split $P$ into operators on the
two half-lines.

## Separate the two signs of energy

Consider the functions of real time

$$
 \begin{aligned}
 f(t)&=\langle\Omega,P e^{itK_Y}T_x\Omega\rangle,\\
 h(t)&=\langle e^{itK_{\bar Y}}T_{x^\sharp}\Omega,
                                      P^\flat\Omega\rangle .
 \end{aligned}
$$

Use inner products linear in the second entry and Fourier convention
$e^{itE}$. They are transforms of complex measures supported in
$[g,\infty)$ and $(-\infty,0]$, respectively. Their total variations
are bounded by the products of the displayed vector norms. At zero
$f(0)=h(0)$ by (2). For all real $t$,

$$
        |f(t)-h(t)|\le C |t|e^{-\mu(r-u|t|)}.                    \tag{3}
$$

In fact let $w=e^{itH_J}x e^{-itH_J}$. It is on $J$ and
$w^\sharp=e^{itH_J}x^\sharp e^{-itH_J}$. Replacing the two time
evolutions by these fields makes the two answers equal by (2).
The [module propagation bound](propagation.md) controls each
replacement. To see uniformity, Duhamel's formula uses just the
terms meeting a cut of $J$. Evolve **those terms** backwards and
bound their commutator with $x$ by the interaction path sum. A
path starting at the cut must traverse the buffer before it can
meet $I$. The initial number and widths of the terms are bounded
independently of the length of $I$. Interaction range corrections
at the ends enter $C$.

Put $T=r/(2u)$, $\sigma^2=g/(2T)$. Use a step function smoothed by
a centered Gaussian of variance $\sigma^2$ and shifted to jump at
$g/2$. On the two spectral supports its difference from the exact
step is at most $e^{-gT/4}$ by the Gaussian tail inequality.
Integrate against the difference of the two measures. By Fourier
inversion of the derivative, the resulting absolute value is at most

$$
    \frac{1}{2\pi}\int_{\mathbb R}
      e^{-\sigma^2t^2/2}\frac{|f(t)-h(t)|}{|t|}\,dt .
$$

Indeed the constant at energy zero cancels, leaving the multiplier
$(e^{itE}-1)/(it)$. Local vectors have a finite first energy moment,
enough for the interchange for each $I$. No uniform first moment is
required. For $|t|\le T$ use (3) and integrate the exponential.
For $|t|>T$ use the uniform norms and
$\int_T^\infty e^{-\sigma^2 t^2/2}dt/t
\le e^{-gT/4}/(\sigma^2T^2)$. This proves (1).

The spectral filtering is the usual positive-energy clustering
argument, compare [Hastings–Koma, §§3–4](https://arxiv.org/abs/math-ph/0507008)
and [Nachtergaele–Sims, Theorem 2](https://arxiv.org/abs/math-ph/0506030).
The useful input here is (2) for a map intertwining a finite interval.
The neutral Hamiltonian may have arbitrarily low excitations.
