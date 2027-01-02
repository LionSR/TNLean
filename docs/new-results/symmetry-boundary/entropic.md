# Why the mutual information is small

Use [the chain with the absorbed fields included](residual.md) and
the decomposition of [the two buffers](collars.md). The site object
is in a finite indecomposable unitary multifusion category. The
state is periodic, blocked to period one. This step needs only
stationarity under lattice translation and the limiting buffer
formula proved there. Periodicity alone suffices for the entropy
estimates.

Let $S(n)$ denote the ordinary von Neumann entropy on the sum of
the simple blocks at length $n$, each represented once. For adjacent
intervals of lengths $n,m$ one has
$$
                        S(n+m)\le S(n)+S(m)+C.                  \tag{1}
$$
Indeed for interval objects $U,V$ resolve the full space into
$$
 \bigoplus_{i,j,k}
    \operatorname{Hom}(i,U)\otimes\operatorname{Hom}(j,V)
                      \otimes\operatorname{Hom}(k,ij).
$$
Embed in the tensor product of the two individual block spaces with
an extra register of dimension $\sum_{i,j,k}\dim\operatorname{Hom}(k,ij)$
holding the vertex, **including its three labels**. The marginals
on the first two factors are exactly the two interval states, since
the labels on different summands are orthogonal in the extra register.
Subadditivity proves (1) with $C$ the log dimension of the register.
Fekete's lemma applied to $S(n)+C$ gives a finite $s=\lim S(n)/n$.
We do not need $s=0$.

Take an interior of length $n$ and two buffers of width $r$. Trace
out the exterior of the combined interval and pinch in the interior
label $a$. This gives the state $R$ on $V\otimes W$ in
[the optimized measurement](affinity.md). Pinching cannot decrease
entropy, being an average of unitary conjugations. The $V$ marginal
is the state of the interior and the $W$ marginal $\tau$ is the
two-buffer state of [the limiting formula](collars.md). Therefore
$$
          I(V:W)\le S(n)+2S(r)+C'-S(n+2r).                       \tag{2}
$$
For the second marginal use the same register argument. In this
case the extra register holds a basis of $\operatorname{Hom}(d,p a q)$
with its four labels. It has bounded dimension. In particular
$\dim W\le C_1 e^{c r}$, by finite fusion rules. None of these bounds
depend on $n$.

For each fixed $r$ there are arbitrarily large $n$ such that
$$
                        S(n+2r)-S(n)\ge 2rs-1.                  \tag{3}
$$
Otherwise telescope the opposite inequality along multiples of
$2r$ and contradict the limit $s$. Along these lengths (2) is at
most $2(S(r)-rs)+C'+1=o(r)$ as $r$ increases.

For each $r$ choose such an $n$ sufficiently large that all the
$\sqrt{\tau_A}$ differ in Hilbert–Schmidt norm by at most $1/r$
from their limits at fixed $r$. This is possible by finite-dimensional
continuity. The limits satisfy
$$
                  F\tau_A^\infty=w_F\tau_B^\infty F
$$
by [the channel identity](swap.md). Since the matrices are positive,
the corresponding square-root identity follows by spectral calculus.
The channels are contractions and the positive weights belong to a
fixed finite set. Thus (4) of [the optimized measurement](affinity.md)
holds along the chosen sequence, together with $I(V:W)=o(r)$.
This order of choices permits arbitrarily slow decay of the
nontrivial strings crossing the interior.
