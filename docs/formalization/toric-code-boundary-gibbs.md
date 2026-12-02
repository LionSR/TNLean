# Boundary Gibbs interactions for the toric code with string tension

For the filter $\exp(aZ/2)$ on physical edges, the one-sided Gram on a
square has an exact Gibbs representation before projection onto the
invariant virtual subspace when $4\tanh|a|<1$. The Hamiltonian has
exponentially summable many-spin terms in perimeter distance. Already
two adjacent tensors have a four-spin coefficient in their supported
logarithm. A separate full-rank example below rules out exact pair
Hamiltonians on finite cuts even with a uniformly gapped parent.

Conjecture 1 of Cirac, Garre-Rubio and Pérez-García gives the stronger
pair formulation. The boundary operator here is $V_R^*V_R$, formed by
contracting the physical indices of the region. All Gibbs Hamiltonians
are Hermitian and the inverse temperature is absorbed into them.
[Conjecture 1 and the definition of the boundary operator](https://arxiv.org/pdf/1903.09439#page=14)

## Ising weights on an open rectangle

Use the four physical qubits in Eq. (26) of Cirac et al. For cyclic virtual
bits $\alpha_j$, the physical bits are $i_{j,j+1}=\alpha_{j+1}-\alpha_j$
modulo two. With $u_j=(-1)^{\alpha_j}$ the physical $Z$ eigenvalues are
$z_{j,j+1}=u_ju_{j+1}$. Multiply the paper's tensor by $2^{-1/2}$,
use normalized Bell bonds, and apply $\exp(aZ/2)$ to each physical qubit.
The squared weight of a fixed spin configuration is proportional to
$\exp(a\sum z_e)$. This fixes both the parameter and the virtual gauge.
[Cirac et al., Eq. (26)](https://arxiv.org/pdf/1103.3427#page=11) ·
[Castelnovo and Chamon, Ising mapping](https://doi.org/10.1103/PhysRevB.77.054433)

Regard each blocked site as a diamond with four corner spins. Two
adjacent diamonds share one corner at the contracted virtual bond.
The union of their physical edges gives an Ising graph of maximum degree
four. Let $n$ count the blocked sites, $I$ the set of shared corners and
$B$ the nonempty set of open legs. Define

$$
W(s)=\sum_{u_I}\exp\!\left(a\sum_{vw\in E_R}u_vu_w\right)
\quad (u_B=s),\qquad p(s)=W(s)/\sum_t W(t).
$$

Two assignments give the same physical word precisely when their ratio
is constant on the connected graph. Hence the Gram and its trace
normalization are

$$
V_R^*V_R=2^{1-n-|I|}D_W P,\qquad \rho_R=2D_pP,\qquad
P=(1+X^{\otimes |B|})/2,\qquad D_f=\operatorname{diag}(f).
$$

In particular the active eigenvalues are $2p(s)$, one per orbit
$\{s,-s\}$. All are positive. At $a=0$ the Gram is $2^{1-n}P$.

## A many-spin interaction uniform in the side length

Order the cut spins. Let $h_{i,r}$ be minus the log probability of the
realized spin at $i$ given its predecessors within **Ising graph**
distance $r$. The chain rule writes $-\log p$ as the sum of $h_{i,0}$
and all differences $h_{i,r}-h_{i,r-1}$, $r\ge1$. Each term is
invariant under simultaneous flip of its arguments.

Write $q=4\tanh|a|$ and $p_*=(1+e^{8|a|})^{-1}$. Flipping one neighbor
changes a single-spin heat-bath probability by at most $\tanh|a|$.
Couple single-site updates under two assignments to the same pins,
using a common uniform random variable. In a stationary coupling the
disagreement probability at a free site is bounded by $\tanh|a|$
times the sum of the neighbor disagreement probabilities. At identical
pins it is zero. Iteration sums walks to changed pins, giving
$q^r/(1-q)$ if all changes are at distance at least $r$. Conditioning
on fewer pins averages over assignments on the larger pin set, so this
also bounds the change on revealing a shell. Every partially conditioned
single-spin probability is at least $p_*$ by the single-site Ising
formula. Consequently

$$
\|h_{i,r}-h_{i,r-1}\|_\infty\le \frac{q^r}{p_*(1-q)}.
$$

Give the diamond centers integer coordinates and their tips half-integer
offsets along the axes. On the same or neighboring sides of an
$n_1\times n_2$ rectangle, perimeter distance equals the coordinate
$\ell^1$ distance. On opposite sides it is at most $n_1+n_2$, and the
coordinate distance is at least $\min(n_1,n_2)$. Each Ising bond has
coordinate length one. For aspect ratio at most $A$, the radius-$r$
support is therefore inside a perimeter arc of radius $(1+A)r$.
At most $2(1+A)r+1$ centers' arcs meet any given cut spin. For $0<q<1$
take $0<2(1+A)\mu<-\log q$ and sum the geometric bound to get

$$
\sup_{R,x}\sum_{X\ni x}e^{\mu\operatorname{diam}_\partial(X)}
     \|\Phi_X\|<\infty,\qquad
\rho_R=\frac{P e^{-\sum_X\Phi_X}P}{\operatorname{Tr}(P e^{-\sum_X\Phi_X})}.
$$

The case $q=0$ has a scalar Hamiltonian. For squares one may set $A=1$.
The geometry estimate depends on the aspect ratio. A finite wrapping
strip has two boundary cycles and requires a choice of distance between
them and a fixed flux. The rectangle proof alone gives no separate-rim
factorization or equivalence with a bulk gap.

## Long rectangles and the perimeter metric

The same graph-distance telescoping gives an exact ambient-distance interaction
on every rectangle when $q<1$. A radius-$r$ term has ambient diameter at most
$2r$, and each side has at most $2r+1$ possible centers whose terms reach a given
leg. This bounds the ambient exponential norm independently of the aspect ratio.

Write $W$ for the shorter side in black-cell units. Keep $h_{i,0}$ and only
increments with $1\le r\le\lfloor(W-1)/4\rfloor$. Two points of a retained
support have coordinate distance at most $2r<W$, so they cannot lie on
opposite sides. On the same or adjacent sides their perimeter distance equals
their coordinate distance. The retained interaction therefore has a uniform
perimeter exponential norm, while the tail has operator norm at most

$$
  |\partial R|\,\frac{q^{\lfloor(W-1)/4\rfloor+1}}{p_*(1-q)^2}
   \le C_a |\partial R| e^{-c_a W}.
$$

The supported log of the normalized approximating Gibbs state has at most
twice this error, since the log partition functions differ by at most the
Hamiltonian error. At zero coupling the approximation is exact.

For a row of $L$ black cells put $n_i,s_i$ on the two long sides and $l,r$ on
the ends. The $L-1$ horizontal shared spins sum independently. Up to a scalar,

$$
 \log W_R=a[l(n_1+s_1)+r(n_L+s_L)]
  +\sum_{i=1}^{L-1}\log[2\cosh(a(n_i+s_i+n_{i+1}+s_{i+1}))].
$$

The sign-weighted average of one factor against its two same-column signs is
$\log\cosh(4a)/8$. At an interior column $j$, its two adjacent factors are
the only contributions. Thus the $n_js_j$ coefficient of $\log W_R$ is exactly
$\log\cosh(4a)/4$, independently of $L$. A central pair is at perimeter
distance $d_j=\min(2j,2(L+1-j))$. Every term contributing to that coefficient
contains both legs. This holds for the even-orbit expectation of a quantum
interaction because a proper-support term has no orbit cross entries.
For a proposed supported Hamiltonian with exponential norm $B_\mu$, its
coefficient is at most $B_\mu e^{-\mu d_j}$ in absolute value. Its operator-norm
error on the active logarithm, even after a scalar adjustment, is at least
$\log\cosh(4a)/4-B_\mu e^{-\mu d_j}$.

An injective check uses $A=\exp(aZ_NZ_S/2)$ with identity on the horizontal
legs. The columns decouple. Summing each vertical Ising chain of $W$ sites
gives an exact cross-width coupling $J_W=\operatorname{arctanh}((\tanh a)^W)$
on each column, with the other cut legs free. Choose $m$ central columns
at perimeter distance at least $d$ between their ends. Fair independent top
signs, copied to the bottom with either equal or opposite sign, give two test
laws; use independent signs elsewhere. A term contributes to their expectation
difference only if it contains an entire marked pair. Thus every perimeter
interaction of exponential norm $B_\mu$ has modular error at least
$m(|J_W|-B_\mu e^{-\mu d})$. The factor $m$ can grow proportionally to $L$.
On matched bonds the canonical parent is similar to independent column
heat-bath dynamics, while each mismatch costs at least one. At most two
neighbors influence a vertical update, giving gap at least
$1-2\tanh|a|$ whenever this is positive.

## What the two-tensor logarithm detects

Write the six open spins of two horizontal sites as $l,n,s,r,N,S$.
The common spin $x$ has field $a(n+s+N+S)$. Summing $x$ gives

$$
W=e^{a[l(n+s)+r(N+S)]}\,2\cosh(a(n+s+N+S)).
$$

The coefficient of $nsNS$ in $\log W$ is its sign-weighted average
over the cube. Grouping the four relevant spins by their sum gives

$$
c_4=\frac18\log\frac{\cosh(4a)}{\cosh^4(2a)}<0
       \qquad(a\ne0),
$$

since $\cosh(4a)=2v^2-1<v^4$ for $v=\cosh(2a)>1$.
The expectation of a term on at most two legs in the even orbit vector
$(|s\rangle+|-s\rangle)/\sqrt2$ depends only on those legs. Its cross
terms vanish because there are six legs. Every compressed pair
Hamiltonian thus has orbit-vector diagonal of Walsh degree at most two.
The unique supported Hermitian logarithm violates this condition.
Product unitary changes of basis preserve the statement with the
conjugated projector.

An invertible diagonal change on four cut legs can change this conclusion.
Write $z=(n,s,N,S)$ and multiply each virtual column by
$g(z)=\exp(a[-z_1+z_2+z_3+z_4]/2)$. The active vector on each orbit now
has amplitudes $g(z),g(-z)$, and its eigenvalue acquires a factor
proportional to $\cosh(a[-z_1+z_2+z_3+z_4])$. The two log-cosh terms
then sum to

$$
\log\cosh(2a)+\tfrac14\log\cosh(4a)
       (1+z_2z_3+z_2z_4+z_3z_4).
$$

This even pair energy, together with the two end couplings, commutes with
the transformed orthogonal support and gives the active logarithm up to a
constant. The calculation concerns this particular cut.

The order of projection and exponentiation matters. In fact the diagonal
pair and single-site Hamiltonian
$H=-a[l(n+s)+r(N+S)+n+s+N+S]$ gives
$P e^{-H}P=\tfrac12D_WP$. The orbit average of the longitudinal field
produces the hyperbolic cosine. Thus this toric calculation alone excludes
a compressed **Hamiltonian** giving the supported logarithm, while the
displayed non-symmetric **exponential** has the required compression.

## An injective test with a uniformly gapped parent

Independently take the invertible site tensor
$A=\exp(a Z_1Z_2Z_3Z_4/2)$ from four virtual qubits to four physical
half-edge qubits. Use normalized Bell bonds. Distinct open assignments
give orthogonal physical words. On the diagonal let $p_v$ be the
product of the four incident half-edge signs. Expand
$\prod_v e^{a p_v}=(\cosh a)^n\prod_v(1+t p_v)$, $t=\tanh a$.
Averaging a matched internal bond sign forces the two endpoint vertices
to be both selected or both omitted. For **any connected region** with
$n$ sites and $b>0$ cut half-edges,

$$
G_R=(\cosh a)^n(I+t^n Z^{\otimes b}),\qquad
\log G_R=c_R I+\operatorname{arctanh}(t^n)Z^{\otimes b}.
$$

Disconnected regions give the product over connected components. For
$b>2$ and $a\ne0$ the logarithm is outside the span of pair terms, by
Pauli orthogonality. Its one many-spin coefficient decays exponentially
in the area for each finite $a$. On a rectangle $b\le4n$, so this is a
uniformly quasi-local many-spin interaction in perimeter distance.

Use the canonical nearest-neighbor parent projector onto the
complement of the image of the two-site open tensor. At fixed values
of the six other half-edges this image is the line in the matched pair
spanned by $\sum_{x=\pm1} e^{a x(U+V)/2}|x,x\rangle$, with $U,V$ the
other three-spin products at the endpoints. Every mismatch projector
commutes with every parent term, and a mismatched bond has energy one.
In the all-matched sector the parent sum is the reversible
square-root-weight conjugate of the negative rate-one-per-edge heat-bath
generator for $\pi(x)\propto e^{a\sum_v p_v(x)}$. Indeed the conditional
expectation on each edge becomes projection onto precisely that line.
On open regions unused half-edges are fixed sectorwise. On a simple
square torus each edge has at most six distinct neighboring edges, each
with influence at most $\tanh|a|$. Coupled heat-bath updates therefore
contract expected Hamming distance at rate $1-6\tanh|a|$ when this is
positive. Apply the semigroup estimate to the Lipschitz seminorm of
each nonconstant eigenfunction. Irreducibility gives a unique matched
zero mode and a size-independent parent gap of at least
$1-6\tanh|a|$.

### Product gauges on the injective cut

Even an arbitrary invertible product gauge cannot make this finite-cut
logarithm a sum of proper-support terms. Here is a quantitative witness.
Write $M=\bigotimes_j M_j$, $D=2^b$, $A_0=M^*M$,
$B_0=M^*Z^{\otimes b}M$ and $W=A_0^{-1}B_0$. Each factor of $W$ is
similar to $Z$, with zero trace and square equal to the identity.
Consequently $\operatorname{Tr}(WH)=0$ for every sum $H$ missing at least
one leg in each term. For $G_x=A_0+xB_0$, $-1<x<1$, set
$f(x)=\operatorname{Tr}(W\log G_x)$. We have $f(0)=0$ for $b\ge2$
and $W=xI+(1-x^2)G_x^{-1}B_0$.

For positive $G$ and Hermitian $B_0$,
$\operatorname{Tr}(G^{-1}B_0\,D\log_G[B_0])
\ge\operatorname{Tr}((G^{-1}B_0)^2)$.
In an eigenbasis of $G$, sum the $(i,j)$ and $(j,i)$ terms of the
divided-difference formula for $D\log$. The inequality reduces to
$(u+v)(\log u-\log v)/(2(u-v))\ge1$ for $u,v>0$, with equality at
$u=v$. This follows by integrating $1/s$ between $u,v$ and using
convexity. Since $G_x^{-1}B_0=(W-xI)/(1-x^2)$, differentiation gives

$$
f'(x)\ge
 x\operatorname{Tr}(G_x^{-1}B_0)
 +(1-x^2)\operatorname{Tr}((G_x^{-1}B_0)^2)
 =\frac{D}{1-x^2}.
$$

Thus $|f(t^n)|\ge D|\operatorname{arctanh}(t^n)|$. Dividing by the
trace norm of $W$ gives a lower bound on operator-norm distance from
the logarithm to the span of all proper-support terms. This concerns
one-leg gauges on the finite one-sided Gram. The infinite-area limit
at fixed boundary size loses the coefficient $t^n$.

## Verification status

The finite-dimensional support and exponential statements are formalized
in [RegularBoundaryGibbsSupport.lean](../../TNLean/PEPS/Injectivity/Boundary/RegularBoundaryGibbsSupport.lean).
The reusable parity-coefficient and even-orbit support lemmas are in
QICLean's `QICLean/ManyBody/Sites/BinarySpinParity.lean` (`ManyBody`).
The four-spin coefficient, the supported-operator obstruction on the six legs
and the gauge-dependent pair identity are proved in
[IsingBoundaryInteraction.lean](../../TNLean/PEPS/Examples/ToricCode/IsingBoundaryInteraction.lean).
The identification of the finite weight with the PEPS Gram, the uniform
interaction estimates and the injective example are paper-and-pencil proofs. The accompanying
[finite enumeration](../../scripts/check_peps_boundary_gibbs.py)
checks representative tensor identities using rational arithmetic.
It requires only Python's standard library.
