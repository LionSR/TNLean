# Adding spectra in a specified fusion channel

The calculation below answers the following question. If two charged
excitations cost $e$ and $f$, can one see energy $e+f$ **in a chosen
output channel**? The issue is that the projection onto this channel
could in principle annihilate the trial state. We compute its weight.

## Setting

Use a local extension $B\subset D$ of line nets with relative Haag
duality up to bounded enlargement. Thus any element of $D$ commuting
with the $B$ observables outside an interval is local in $D$ on a
uniform enlargement of the interval. Use the fusion category
$\mathcal T$ of **one-sided** correspondences in
[Evans–Jones, Definition 3.14(1) and Theorem 3.15(1)](https://arxiv.org/abs/2507.05185).
We need the following properties.

* Objects are $D$-$D$ correspondences with finite localizing frames.
  In an interval $I$ a frame vector commutes with $B$ on both sides
  of $I$ and with $D$ to its left. Juxtaposition denotes the tensor
  product over $D$. An arbitrary localized vector commutes with $B$
  outside some interval. Expanding it in a localizing frame shows it
  also commutes with $D$ sufficiently far to the left. Indeed its
  frame coefficients are local by relative Haag duality. The same
  argument proves locality of all right inner products used below.
* The state vector $\Omega$ in a representation $H$ of $D$ defines
  a state $\eta$ whose restriction to $B$ is pure and cyclic on $H$.
  The representations $H_Y=Y H$ of $B$ for simple $Y$ are irreducible
  and pairwise inequivalent. The tensor unit gives $H_{\mathbf1}=H$.
* A shift by a fixed period preserves the inclusion, the state and
  the category. Use a finite power fixing all simple classes. Thus a
  unitary identification of each transported correspondence with
  the original one gives a shift $s$ of its vectors, translating
  both actions and the inner product. Write $s$ also for the shift
  on $D$. Choose its direction towards the left.

The [application](infinite.md) derives these properties by adjoining
the fields the state absorbs. If no nontrivial simple is absorbed
take $B=D$ and ordinary DHR charges. We do not need a braiding of
$\mathcal T$.

## The weight of one channel

Let $Y,V,Z$ be simple and $i:Z\to YV$ any isometry, even when the
multiplicity is greater than one. For localized $y\in Y,v\in V$ put

$$
 N(y)=\eta(\langle y,y\rangle_D)=\|y\otimes\Omega\|^2,\qquad
 T_j(y): H_V\to H_Z,\qquad
 T_j(y)\xi=(i^*\otimes1_H)(s^j y\otimes\xi).
$$

We claim

$$
 \boxed{\quad
  \|T_j(y)(v\otimes\Omega)\|^2\ \longrightarrow\
     \lambda N(y)N(v),\qquad \lambda=\frac{d_Z}{d_Yd_V}>0 .
 \quad}                                                        \tag{1}
$$

**Fix the spectator $v$.** Put $F_j(y)=T_j(y)(v\otimes\Omega)$.
Before projecting, the norm squared at large separation is

$$
   \eta\!\left(\langle v,v\rangle_D\,s^j\langle y,y\rangle_D\right)
                     \longrightarrow N(v)N(y).
$$

This is where the side matters. The moving coefficient is to the left
of $v$, which commutes with $D$ there. The translated coefficient
converges weakly to its expectation times the identity. Indeed it is
bounded, eventually commutes with every fixed local $B$ observable,
and $\Omega$ is invariant. Irreducibility on $B$ identifies every
weak cluster point.

Consequently any simultaneous limit of the forms
$\langle F_j(y),F_j(y')\rangle$ is bounded on $H_Y$ by $N(v)$.
One can take limits along any free ultrafilter. This step takes care
of preparations with $N(y)=0$, even when $F_j(y)$ is nonzero at
finite separation. Since $F_j(by)=s^j(b)F_j(y)$ for local $b\in B$,
the limiting form commutes with the $B$ action and is therefore
scalar on $H_Y$. It remains to measure this scalar.

**Close the moving line.** Use a standard cup
$R:\mathbf1\to\bar Y Y$. For a localizing frame $u_l$ of $\bar Y$
write $R(1)=\sum_l u_l\otimes y_l$ with the actual frame coordinates
$y_l$. The Gram matrix $b_{lm}=\langle u_l,u_m\rangle_D$ is a
projection and $\sum_m b_{lm}y_m=y_l$. Thus
$\sum_l N(y_l)=d_Y$. For every $j$,

$$
 \begin{aligned}
 \sum_l T_j(y_l)^* T_j(y_l)
    &=(R^*\otimes1_V)(1_{\bar Y}\otimes ii^*)(R\otimes1_V)
                           \otimes1_H\\
    &=\frac{d_Z}{d_V}\,1_{H_V}.                                 \tag{2}
 \end{aligned}
$$

For the first equality translate the entire cup. It changes only by
a phase since $\mathrm{Hom}(\mathbf1,\bar Y Y)$ is one-dimensional.
Expanding inserts the shifted Gram matrix. It acts on the left of
$YV$, commutes with $ii^*$ by bimodularity, and fixes the shifted
coordinates. For the second equality the partial trace is scalar
on $V$, and its full trace is $d_Z$. This use of the moving cup avoids
exchanging two one-sided defects.

Testing (2) on $v\otimes\Omega$ determines the scalar as
$\lambda N(v)$. This proves (1) and its polarization in $y$. Polarizing
also in $v$ gives the weak operator limit

$$
 T_j(y)^*T_j(y')\longrightarrow
             \lambda\,\eta(\langle y,y'\rangle_D)\,1_{H_V}.
                                                               \tag{3}
$$

When $Z=\mathbf1$ and $V\ne\mathbf1$, $T_j(y)$ itself goes weakly to
zero. Indeed $\|T_j(y)\|\le\|y\|$ and each fixed local $B$ observable
is eventually intertwined. There are no intertwiners from $H_V$ to
$H$. In particular the surviving neutral vector has vanishing vacuum
overlap at large separation.

## Energy and the return to the vacuum

Let $\mathcal H=\sum_I h_I$ be a shift-periodic self-adjoint
interaction in $B$ of bounded range and strength. Use a common
period throughout. Suppose $\eta$ is a ground state on $D$ for this
interaction. On each localized preparation define

$$
 \partial y=\sum_I(h_I y-y h_I),\qquad
 K_Y(y\otimes\Omega)=\partial y\otimes\Omega,\qquad
 q(y)=\eta(\langle y,\partial y\rangle_D).
$$

Only terms meeting the localization interval contribute. The
derivation preserves localized vectors, respects every bimodule
map and obeys the product rule on tensors by balancing.
Stationarity of $\eta$ applied to $\langle y,y'\rangle_D$ gives
symmetry of $K_Y$. Hence it is well-defined after dividing out
null vectors, by testing against the dense local span. That span
is dense by the frame expansion and cyclicity on $B$. The
[iterated commutator estimate](spectrum.md) applies verbatim to
$\partial^n y$ in the module norm. Thus these vectors are analytic
and $K_Y$ has a self-adjoint closure, denoted by the same letter.
Only $K_{\mathbf1}$ is known to be positive at this stage.

Suppose $q(b)\ge g(N(b)-|\eta(b)|^2)$ on the unit sector, $g\ge0$.
Then each nontrivial simple $Y$ satisfies

$$
  K_Y\ \ge\ (g/n_Y)1,\qquad
  n_Y=\min\{n>0:\mathbf1\subset Y^n\}.                          \tag{4}
$$

The [finite return argument](intervals.md) gives existence. In
particular taking $g=0$ proves positivity for every sector.

To see this, fix $x$ in $Y$ with $N(x)=1$ and $q(x)=e$. For
$V\ne\mathbf1$ put $z_j=i^*(s^j x\otimes v)$. By the product rule
and (3),

$$
    N(z_j)\longrightarrow\lambda N(v),\qquad
    q(z_j)\longrightarrow\lambda(eN(v)+q(v)).
$$

Here the two terms come from $T_j(\partial x)$ on $v\otimes\Omega$
and $T_j(x)$ on $\partial v\otimes\Omega$. A lower threshold $c$ on
$Z$ gives threshold $c-e$ on $V$ after cancelling $\lambda$.
When $Z=\mathbf1$ use the vacuum subtraction above, whose correction
vanishes in the limit. Resolve the first return of $Y$ into simple
channels $V_1=Y$, $V_{a+1}\subset YV_a$, $V_{n_Y}=\mathbf1$.
There are no earlier units. Starting at $g$, the threshold on
$Y$ is at least $g-(n_Y-1)e$. Apply this to $x$ to obtain
$n_Y e\ge g$. Rescaling and passage from the core prove (4).

In the Lean proof of (1) use the coordinates $y_l/\sqrt{d_Y}$ and
any fixed unit spectator. Equation (2) supplies the finite test sum
$\lambda$. For (3) one can use a **single** such spectator since any
weak limit of $T_j(y)^*T_j(y')$ commutes with $B$ on $H_V$ and is
therefore scalar. The formal proof of (4) uses this version.

## Beyond a threshold

Write $\Sigma_Y=\operatorname{Spec}(K_Y)$. The same calculation gives

$$
                 \Sigma_Y+\Sigma_V\subseteq \Sigma_Z
                 \quad\text{for every simple }Z\subset YV.       \tag{5}
$$

For $a\in\Sigma_Y$, $b\in\Sigma_V$ take normalized local preparations
$x,v$ with residuals $\|(\partial-a)x\otimes\Omega\|$ and
$\|(\partial-b)v\otimes\Omega\|$ below $\varepsilon$. These exist
by the spectral theorem and the core property. For $z_j$ as above,
$\|z_j\otimes\Omega\|\to\sqrt\lambda$. By the product rule the
residual at $a+b$ is the sum of the two insertions with one
preparation replaced by its residual. Each has limiting norm at most
$\sqrt\lambda\,\varepsilon$ by (1). Normalize and let $\varepsilon$
go to zero. This proves (5).

In particular the neutral spectrum is closed under addition. If it
has arbitrarily small **positive** energies, it is all of
$[0,\infty)$, by taking integer multiples and limits. Then every
simple sector has spectrum $[\inf\Sigma_Y,\infty)$ by (5) with
one neutral input. These statements about spectral sets imply
neither absolute continuity nor scattering completeness.

For ordinary spin systems compare the neutral energy-momentum
addition in [Bachmann–Dybalski–Naaijkens, Proposition 5.3](https://arxiv.org/abs/1412.2970).
That result invokes their gapped clustering theorem. Here we use
purity and periodicity, and the extra step in a charged sector is
the positive weight in (1) for a prescribed copy of $Z$.
