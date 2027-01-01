# Why even a normal expectation is restrictive

Use the notation of [the duality criterion](duality.md). Suppose
$F:\widehat N_b\to N_b$ is a faithful normal conditional expectation.
We will show $s=0$. The expectation need not preserve the given state
or commute with the lattice dynamics.

Fix the cut $b$, let $m=b-a$ grow, and write
$\mathcal T_m$ for the twirl by all unitaries of
$\operatorname{End}(X^m)$ on $(a,b]$. This is a normal expectation
on either algebra at $b$. For $M=N_b$ or $\widehat N_b$ put

$$
     f_M(\xi)=D_M(\xi\Vert \xi\mathcal T_m)
$$

on normal states, leaving $m$ implicit. Think of this as the
information lost by forgetting the basis on the last $m$ sites.

## Comparing two kinds of erasure

There is a constant $c>0$ independent of $m$ such that on positive
operators

$$
               \widehat E_{ab}\ \ge\ c\mathcal T_m .
$$

Indeed put $d=d_X^m$ and let $n_j$ be the block sizes of $X^m$.
Matrix units $e^j_{kl}$ scaled by $\sqrt{d/d_j}$ form a right
orthonormal family for the opposite expectation $G$ of
[the frame calculation](expectations.md). Complete to a frame by
applying the complementary module projection to any existing frame.
Their contribution to that formula alone is

$$
  \sum_j \frac1{d\, d_j}\sum_{k,l}e^j_{kl} x e^j_{lk},
$$

where the twirl has coefficients $1/n_j$. Since the fusion matrix
of $X$ is strictly positive, Perron–Frobenius gives a uniform
positive lower bound on $n_j/(d\,d_j)$, as required.

By the entropy chain rule for expectations
([Longo–Xu, Theorem 2.2(1)](https://arxiv.org/abs/1712.07283)),
the loss for $\widehat E_{ab}$ is the loss for the twirl plus
the relative entropy of the twirled state against the erased one
on the invariant algebra. This follows since the erased state
is twirl invariant. The last contribution is between zero and
$\log(1/c)$ by domination. Likewise on $N_b$. Hence by (1) of
[the duality proof](duality.md),

$$
        2ms\le f_{\widehat N_b}(\omega)-f_{N_b}(\omega)
                                      +\log(1/c).               \tag{1}
$$

## Approximating only one state

For every normal state $\xi$ on $\widehat N_b$,
$$
      f_{\widehat N_b}(\xi)\le
               D_{\widehat N_b}(\xi\Vert\xi F)+ f_{N_b}(\xi).
$$

Indeed compare $\xi$ with $\xi\mathcal T_m F$. Since $F$ is
$N_b$-bimodular it commutes with this twirl. The chain rule for
the twirl gives the inequality, and the chain rule for $F$
gives the two terms on the right.

States with $D(\xi\Vert\xi F)<\infty$ are norm dense. Choose a
faithful normal state $\sigma$ on $N_b$ and work in the standard
representation of $\sigma F$. Approximate a unit vector giving any
normal state by unit vectors $x'\Omega_{\sigma F}$ from the
commutant. Their states are dominated by $\|x'\|^2\sigma F$.
The same chain rule bounds $D(\xi\Vert\xi F)$ by
$D(\xi\Vert\sigma F)$, which is finite for each approximant.

Finally $f_M$ takes values in $[0,2m\log d_X]$ by the frame bound
for the full erasure. It is convex and differs from affinity on a
binary mixture of weights $p,1-p$ by at most the binary entropy.
For the latter assertion use the relative entropy identity
$$
  \sum_i p_i D(\xi_i\Vert\sigma)=
         D(\bar\xi\Vert\sigma)+\sum_i p_i D(\xi_i\Vert\bar\xi)
$$
for $\bar\xi=\sum_i p_i\xi_i$. This is Donald's identity, also
obtained by applying the chain rule to the expectation from a
direct sum onto the diagonal algebra with weights $p_i$. Put
$\sigma=\bar\xi\mathcal T_m$. Each summand on the left dominates
the loss for its own state by the chain rule. The last sum is at
most $-\sum_i p_i\log p_i$ by domination.

If $\tfrac12\|\omega-\xi\|=\varepsilon$, the positive and
negative parts of the difference give states $\mu,\nu$ with
$\omega+\varepsilon\mu=\xi+\varepsilon\nu$. Apply the binary
estimate to the common normalized mixture. This gives
$|f_M(\omega)-f_M(\xi)|\le 2\varepsilon m\log d_X+
(1+\varepsilon)\log 2$ on either algebra, also after restriction.
In (1) first fix such an approximant with finite relative entropy,
divide by $m$ and let $m$ grow. Then let $\varepsilon$ decrease
to zero. This proves $s=0$. In particular a proper inclusion in a
periodic state cannot be explained by a finite number of boundary
degrees of freedom modeled by a finite-index expectation.
