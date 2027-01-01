# From a finite band to a spectral obstruction

Let the length tend to infinity in any sequence of the open or twisted
sectors in [the disk construction](disk.md), with the range and strength
bounds there. Observe the chain from a point whose distances to the
two ends or the marked seam tend to infinity. Denote the two-sided net
of symmetric intervals by $B$. Use eigenvalues with multiplicity,
$E_1(L)\le E_2(L)\le\cdots$, setting a missing eigenvalue to $+\infty$.

Suppose there are density matrices with mean energy $E_1(L)+o(1)$ whose
expectations on every fixed interval of $B$ converge to $\omega$.
A single such sequence suffices. If $\omega$ is pure and
$d(A_{\pi_\omega})<D$, then

$$
        E_{r+1}(L)-E_1(L)\longrightarrow0
                      \qquad\text{for each fixed }r\ge1.       \tag{1}
$$

The same holds for the restriction of a pure symmetric physical state
when the symmetry category has no fiber functor.
More generally it suffices that the GNS representation of $\omega$
contain an irreducible subrepresentation failing the necessary
[cut condition](cut.md). No selection of a unique finite-volume ground
vector is required.

The reason for testing each $r$ is that finite-size tunneling can split
a fixed number of ordered vacua. Such a multiplet with a uniform gap
above it contradicts (1). Exact ground spaces of growing dimension can
satisfy (1). To infer arbitrarily small **positive** excitation energies
one can for example assume a uniform bound on the exact degeneracy.
The statement concerns these Hamiltonians in the specified sectors.
It gives no rate of convergence in general.

## What a finite low band implies

First consider ordinary finite spin chains with uniformly bounded site
dimensions, range and total interaction norm per site. Take an origin
receding from the ends. Suppose on a subsequence

$$
                     E_{r+1}-E_1\ge\delta>0 .
$$

After a further subsequence the first $k$ energies, $1\le k\le r$,
lie in $E_1+[0,o(1)]$ and the rest lie above $E_1+\gamma$ for some
fixed $\gamma>0$. Indeed take limits of the first $r$ excitation
energies in $[0,+\infty]$ and count zero limits. Write $P_L$ for the
projection onto this band.

The following two conclusions use different ingredients.

* The limit of any states with vanishing excess energy is normal in a
  representation containing at most $k$ inequivalent irreducible
  summands. The number of vacuum vectors, including multiplicities, is
  $k$. This part also applies to a net of finite-dimensional interval
  algebras with local representations compatible on each fixed region
  in large volumes, provided local commutators have the indicated
  finite-range limit.
* For ordinary spins these irreducible representations split across the
  cut. This part uses the ground-state split theorem for a simple
  vacuum in one representation, after isolating such a vacuum.

### Retaining the whole band

Subtract $E_1$ from the finite Hamiltonian and denote the result by
$G_L$. If $\rho_L$ is one of the test states then
$\mathrm{tr}((1-P_L)\rho_L)\le\mathrm{tr}(G_L\rho_L)/\gamma=o(1)$.
Cauchy–Schwarz bounds the trace norm of the two off-diagonal blocks by
twice the square root of this lost mass. In the band choose orthonormal
vectors $\xi_i^L$ diagonalizing $P_L\rho_L P_L$. By compactness and a
diagonal subsequence, arrange that the weights, the interactions on
every fixed interval and all matrix elements of local observables
between these vectors converge. Interactions with a common interval
can first be grouped. We write $[H,a]$ for the resulting finite local
commutator, without needing a limit of the total Hamiltonians.

Take the cyclic representation of this matrix of limiting states.
Explicitly give the span of symbols $a\eta_i$ the inner products
$\lim_L\langle\xi_i^L,a^*b\,\xi_j^L\rangle$ against $b\eta_j$,
divide out null vectors and complete. Left multiplication defines the
bounded representation $\pi$. The $\eta_i$ are orthonormal, and the
limiting state is the mixture of their vector states with the limiting
weights. Its cyclic representation embeds into $k$ copies of $\pi$.

For $x=\sum_i\pi(a_i)\eta_i$ define on the local span

$$
 Kx=\sum_i\pi([H,a_i])\eta_i,\qquad
 x_L=\sum_i a_i\xi_i^L.
$$

The matrix elements of this prescription are limits of those of $G_L$
since $\|G_L P_L\|\to0$. It is symmetric, hence well-defined on the
quotient by null vectors by testing against the dense span. Also

$$
 \langle x,Kx\rangle
  \ge\gamma\left(\|x\|^2-\sum_i|\langle\eta_i,x\rangle|^2\right).
                                                               \tag{2}
$$

The same local span consists of analytic vectors. If $a$ has interval
length $m$, range is bounded by $R$ and strength by $J$, then

$$
 \|\mathrm{ad}_H^n(a)\|\le(2J)^n
     \prod_{j=0}^{n-1}(m+2jR)\,\|a\|.
$$

Only interactions touching the previous support contribute at each
step. Nelson's analytic vector theorem gives a self-adjoint closure.
Inequality (2) passes to the closure, so $K\ge0$ has spectral gap at
least $\gamma$ above
$W=\ker K=\mathrm{span}\{\eta_1,\ldots,\eta_k\}$. The same power series
on local vectors implements the limiting dynamics,
$U_t\pi(a)U_t^*=\pi(\alpha_t(a))$, $U_t=e^{itK}$.
For small $|t|$ the commutator series converges in norm with a radius
independent of $m$. Its finite-volume approximations give isometric
maps with inverse at $-t$, and iteration gives the assertion for all $t$.

### Counting sectors

Here is a count which applies even when different vacua need the same
irreducible representation. Approximate a self-adjoint local $a$ by
Gaussian averages of its time translates. For $n\ge1$ take

$$
       A_n(z)=\sqrt{n/\pi}\int_{\mathbb R}
             e^{-n(t-z)^2}\pi(\alpha_t(a))\,dt .
$$

These are entire by norm domination on compact sets, with
$A_n(z)^*=A_n(\bar z)$ and $A_n(0)\to\pi(a)$ in norm.
For $v\in W$, the spectral theorem and the Gaussian Fourier transform
give $A_n(z)v=e^{izK}e^{-K^2/(4n)}\pi(a)v$, first for real times,
then everywhere by analyticity. In particular, for
$\operatorname{Im}z\ge0$, $\|A_n(z)v\|\le\|A_n(0)v\|$.

Take $T\in\pi(\mathcal A)'$ and $u,v\in W$. The entire function

$$
            \langle T u,A_n(z)v\rangle
                =\langle T A_n(\bar z)u,v\rangle
$$

is bounded in the upper half-plane by the first expression and in
the lower half-plane by the second. It is constant by Liouville's
theorem. At real times $A_n(t)v=U_t A_n(0)v$. Thus $U_t T u=T u$
by density of the span of the $A_n(0)v$. Hence $TW\subset W$.
The same holds for $T^*$. Covariance on $\pi(\mathcal A)W$ gives
$TU_t=U_t T$. Restriction to $W$ is faithful on the commutant since
$W$ is cyclic as a family. The commutant is therefore finite dimensional. Its
minimal projections decompose the representation into irreducibles,
each carrying a nonzero vacuum space and the same lower bound above
zero. This proves the count, also with the indicated interval-net
hypotheses in place of spins.

In particular, if a limiting state on the **same algebra** contains
$s$ inequivalent irreducible subrepresentations then $E_s-E_1\to0$.
Otherwise the argument with $r=s-1$ would put its GNS representation
inside an amplification of at most $s-1$ inequivalent irreducibles.
In a path model this applies to the full physical interval net when
the physical local commutators converge with the finite-range rule,
for example with open ends and ordinary local terms. A nonlocal
closure acting on charged fields needs this hypothesis checked.
[Evans–Jones, Theorem 5.13](https://arxiv.org/abs/2507.05185)
counts the physical sectors of a local symmetric state in their sense.
This finite count can reflect spontaneous symmetry breaking. It alone
does not imply (1).

### Isolating one vacuum inside an irreducible representation

Work in one of the irreducible summands. Keep the notation $\pi,K,W$
for its restrictions. Choose a unit vector $\eta\in W$. There is a
self-adjoint local observable $h$ whose compression to $W$ equals
$|\eta\rangle\langle\eta|$. Indeed the local algebra is weakly dense
in all bounded operators by irreducibility. Its self-adjoint
compressions form a dense real linear subspace of a finite-dimensional
space, hence the whole space.

For $0<\varepsilon$ small consider $K'=K-\varepsilon\pi(h)$.
Its expectation in $\eta$ is $-\varepsilon$. On a unit vector
$x\perp\eta$, write $x=w+y$ with $w\in W$ and $y\perp W$.
The energy is at least

$$
  (\gamma-\varepsilon\|h\|)\|y\|^2-2\varepsilon\|h\|\|y\|
  \ \ge\ -\frac{\varepsilon^2\|h\|^2}{\gamma-\varepsilon\|h\|}
  \ >\ -\varepsilon/2 .
$$

Hence the spectral projection below $-\varepsilon/2$ is nonzero and
has rank one, by intersecting its range with $\eta^\perp$. The bottom
is a simple isolated eigenvalue. The perturbed dynamics is generated
by the original limiting interaction with one local term added,
by the bounded perturbation formula or the same local power series.
Its ground vector is cyclic by irreducibility. Shifting the bottom
to zero gives the gap inequality (1.3) of
[Matsui, Corollary 1.6](https://arxiv.org/abs/1109.5778).
The interaction still satisfies his bound (1.1). Thus the representation
splits. In particular it embeds in an amplification of a spatial product
of half-chain representations. This argument uses neither translation
invariance nor a symmetric perturbation. It only uses the perturbation
to decide a property of the **unchanged representation**.

There is also a short check of the precise embedding we need,
independent of any translation assumption. Apply
[Ukai, Theorem 4.4 and Example 4.5](https://arxiv.org/abs/2407.12324)
to the **perturbed** pure spin ground state with vector $\Omega'$.
The bounded finite-range interaction on a line of uniformly bounded
matrix algebras satisfies the hypotheses of §4.2. Intervals $[1,m]$
have entropy at most a constant $C$. A rank-one projection $q_m$
onto a largest eigenvector of their density matrix has expectation
at least $e^{-C}$. Thus $\Omega_m=q_m\Omega'/\|q_m\Omega'\|$ is
product across this finite interval and its complement, with
$\langle\Omega',\Omega_m\rangle\ge e^{-C/2}$. Take a subsequence
of vector states converging on the spin algebra, also with the
vectors converging weakly to $v$. The state limit is a product of
the two half-chain states, since each fixed choice of left and right
observables eventually separates at that finite interval. Moreover
$v\ne0$. For a local $a$, weak lower semicontinuity gives
$\|\pi(a)v\|^2\le\lim\|\pi(a)\Omega_m\|^2$. Hence mapping the product
cyclic vector to $v$ defines a bounded intertwiner with dense range
by irreducibility. Its adjoint polar part embeds $\pi$ in the product.
Only one Schmidt weight bounded away from zero was needed.

## Returning to the symmetric chain

Suppose (1) fails. Fold the original sector as in [the disk proof](disk.md)
with a fixed window $W_{\rm en}>0$ and $\Delta>16J+W_{\rm en}$.
Every legal energy is unchanged. A gap of at least $\delta$ after the
first $r$ levels gives a gap of at least $\min(\delta,W_{\rm en})$
there in the folded system, measured from $E_1$. Lift the given states
to the legal space. All local match and pin constraints in the bulk
then hold with probability one. Choose a growing run around the origin
with the observed row unpadded and the other row also unpadded, as in
the fold. Passing to subsequences fixes the orientation and all
locally visible conventions. The preceding ordinary spin argument
applies.

To see why the upper chain inherits splitting, in a product of the two
column representations impose all the match and pin conditions internal
to each half by intersecting their closed ranges. This gives a product
of two subspaces. The last match, across the cut, is one further
projection. Each upper half-interval operation acts on its matched
columns by postcomposition, fixes both exposed horizontal labels and
therefore commutes with this last match. Extending the interval by
identities gives the same action on the legal subspace by tree
composition. Consequently the upper halves act there as a
subrepresentation of a product. The same reasoning works inside a
reducing subspace of a product and for finite sums of products.

Each limiting band vector lies in the legal subspace because every
fixed local violation has zero expectation. The upper interval action
on it has exactly the original limiting matrix elements. In a finite
amplification take the vector with components the band vectors
weighted by the square roots of the limiting probabilities. Its cyclic
representation for $B$ is the GNS representation of $\omega$.
Restricting to the halves gives the splitting used in [the cut
inequality](cut.md). The same is true for any irreducible
subrepresentation. This contradicts the indicated obstruction and
proves (1).

The only use of a gapped spin-chain theorem was for a simple, isolated
vacuum in a fixed irreducible representation of the folded column
algebra. No exact matrix product form for any of the original states
enters the proof.
