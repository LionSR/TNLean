# How much information can pass through a point?

**Result.** In a finite square take any unique normalized ground state of
a finite-range interaction with range $R$, local dimension $q\ge1$,
norm bound $J$ per support and spectral gap at least $\Delta>0$. The
Hamiltonian need not be translation invariant. Use the sup distance and
natural logarithms.

Fix $k,D$. Let $U,E$ be disjoint sets of sites and suppose that for
every $t\ge1$ the set

$$
 \{x\in U:\text{ some }y\in E\text{ has }d(x,y)\le t\}
$$

fits in at most $k$ squares of radius $Dt$. Their centers may move with
$t$. Write $s$ for any lower bound on the distance between the sets.
There are constants $C,c>0$ depending only on $q,R,J,\Delta,k,D$ with

$$
 I(U:E)\le C e^{-cs},\qquad
 \|\rho_{UE}-\rho_U\otimes\rho_E\|_1\le \sqrt{2C}\,e^{-cs/2}.
$$

The norm is the full trace norm. Both sets can be disconnected and the
ambient side can be arbitrarily large. For example, when $U$ has diameter
at most $Ds$, one box suffices. The more interesting case is $s=0$,
with a bounded number of points of close approach. The information stays
bounded even if both regions contain a positive fraction of all spins.

## A hand check with sharp size dependence

In integer coordinates centered on an odd square take

$$
 U=\{(x,y):x\ge |y|\},\qquad E=\{(x,y):x\le-1-|y|\}.
$$

For a pair at distance at most $t$, its first point satisfies
$|y|\le x\le t-1$. One square centered at zero of radius $t$ covers
all such points. Put a Bell pair on $(0,0),(-1,0)$ and put every other
qubit in $|0\rangle$. The sum of the complementary projectors on these
disjoint factors has a unique ground state and gap one. The joint
entropy vanishes and both marginal entropies equal $\log 2$. The
difference on the pair has eigenvalues $3/4,-1/4,-1/4,-1/4$. Thus
$I=2\log 2$ and the full trace norm is $3/2$ on every side at least
three. A bound tending to zero with the side would fail here.
Removing the points $x<a$ from $U$ instead gives separation at least
$a+1$ for $a\ge0$, still with the same one-box cover.

## Proof in three steps

The proof extends the cell and exchange argument in
[Polynomial PEPS approximation of gapped square-grid ground states, §3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/main.tex).
We need the following established estimate, proved in this library
for the same finite-range hypotheses. If $G$ is a grid cell of side
$\ell\ge1$, $B$ a union of other cells and $Y$ disjoint from both at
distance at least $\ell$ from the closed cell, then

$$
 I(G:Y\mid B)\le C_0(1+\log \ell)^K.
$$

All cell sets are restricted to physical sites. Neither $B$ nor $Y$
is required to be small.

### 1. Charge only the new sites

Take disjoint regions $A,C$ with inner regions $X,Y$ respectively.
For $x\in X\cup Y$ let $r_x$ be a lower bound on its distance to the
complement of its larger region. Suppose $I(A:C)\le b$, $B\subseteq X$,
and choose a large integer $L$ satisfying

$$
 |X\setminus B|\le L^2,\qquad
 \sum_{x\in X\cup Y}e^{-r_x}\le e^{-K_1(1+b+\log L)}.
$$

Then

$$
 I(X:Y)\le I(B:Y)+1/L. \tag{1}
$$

Here $K_1$ and the lower threshold for $L$ depend on the Hamiltonian
parameters. We are free to choose $L$ independently of the sample size.

To see this, let $p=\Omega\otimes\Omega$, let $F_A$ swap the two
copies on $A$, let $H_2$ be the sum of their Hamiltonians, and put
$H'=F_AH_2F_A^*$. The physical buffer estimate in the exchange
argument gives a contraction $W$ on $(A\cup C)^c$ with real overlap
$z=\langle F_Ap,Wp\rangle\ge e^{-2b}$. One way to see the estimate
is to purify the product of the $A,C$ marginals. By the relative
entropy bound on fidelity and Uhlmann's theorem a change of
purifying coordinates gives overlap at least $e^{-b/2}$ with a product
across the purified split. The largest Schmidt probability is then
at least $e^{-b}$. Exchanging one entire side between the copies
has expectation equal to its purity, at least $e^{-2b}$. Compress
the exchange on the purifying factors back to the physical buffer.

Average $e^{itH'}W e^{-itH_2}$ over a centered Gaussian truncated
at $|t|\le T$. For a unitary test $V_x$ on one paired site we can use
either $F=F_A$ or $F=F_{A^c}$ in the identity $H'=FH_2F^*$, since the
total exchange commutes with $H_2$. Choose the one far from $x$.
Writing $\alpha_t$ for evolution under $H_2$, we have

$$
 \|[e^{itH'}We^{-itH_2},V_x]\|
 =\|[F^*W,\alpha_{-t}(V_x)]\|
 \le 4\|W\|e^{v|t|-r_x}.
$$

The one-site Lieb–Robinson estimate has no factor counting the
support of $W$. Averaging out the sites of $X\cup Y$ costs at most
$4 e^{vT}\sum_x e^{-r_x}$. Take the Gaussian variance and $T$
sufficiently large constant multiples of $1+b+\log L$, with the time
cutoff chosen after the variance. The gap suppresses non-ground
energies on $p$ in the forward direction and on $F_Ap$ in the adjoint
direction. Taking $K_1$ large makes the spatial error as small as the
spectral and tail errors. Thus a contraction $M$ off both cores has
$Mp\approx zF_Ap$ and $M^*F_Ap\approx zp$, each within
$O(e^{-10b}L^{-12})$. For its polar unitary, extended on the kernel
in the same region, use
$\|(|M|-z)p\|\le z^{-1}\|(M^*M-z^2)p\|$.
This gives a unitary off the two cores carrying $p$ to within
$\delta=O(L^{-12})$ of $F_Ap$.

Set $G=X\setminus B$. The exact identity

$$
 I(X:Y)-I(B:Y)=I(G:B\cup Y)-I(G:B)
$$

explains the choice of precision. On the exchanged vector the first
term on the right in one copy is exactly the original $I(G:B)$.
The unitary outside the cores preserves the original marginal.
Continuity costs $8\sqrt\delta(1+|G|\log q)\le 1/L$ once $L$ is
large. This proves (1) with no dimension cost for $B$ or $Y$.

### 2. Widen the collar away from the points

Assume both sets nonempty and put $h(x)=(d(x,U)+d(x,E))/8$.
It is $1$-Lipschitz. For $x\in U,y\in E$ we have
$8\max(h(x),h(y))\le d(x,y)$. The sublevel set $h\le t$ fits in
$k$ boxes of radius $8(D+1)t$ for $t\ge1$. Indeed, the nearest
endpoints are within $8t$ of each other. Apply the cover and enlarge
by $8t$. In particular the sublevel set has $O(t^2)$ sites.

For $u\ge2$ retain $U_u=U\cap\{h\ge u\}$ and all of $E$.
Around each retained center of height $z$ draw a ball of radius

$$
 R_u(z)=u+z-z/u.
$$

Take the physical sites in the unions of balls on the two sides,
calling them $X_u,Y_u$. For the larger regions use $C_u=Y_{2u}$
and build $A_u$ by rounding the balls around $U_u$ of radii
$R_{2u}(z)-u/2$ out to whole cells of side $u/2$.
Three facts make this choice useful.

1. **Room.** Rounding costs at most $u/2$. Opposite centers with
   heights $z\ge u$ and $w$ satisfy
   $R_{2u}(z)+u/2+R_{2u}(w)\le8\max(z,w)$.
   Even the closed cells stay at least $u/2$ from $C_u$.
2. **Leakage.** The spare radius is $u/2+z/(2u)$ before rounding.
   At a site $x$ of the inner ball, $h(x)\le z+R_u(z)\le2z+u$.
   Thus $r_x=u/16+h(x)/(32u)$ is valid on both cores. Group sites
   with $ju\le h(x)<(j+1)u$. Their number is $O((j+1)^2u^2)$,
   whence $\sum_x e^{-r_x}\le M u^2 e^{-u/16}$.
3. **New sites.** Cells from centers of height at least $2u$
   lie in $X_{2u}$. The remaining centers lie in $k$ boxes of
   radius $O(u)$. Their enlarged balls add only $O(1)$ cells.
   Moreover $|X_u\setminus X_{2u}|=O(u^2)$ since those sites have
   height at most $5u$.

Add the extra cells one at a time, conditioning on the old cells and
the earlier additions. The cell estimate and monotonicity give

$$
 I(A_u:C_u)\le I(X_{2u}:Y_{2u})+N(1+\log(u/2))^K.
$$

### 3. Descend from an empty set

We claim $I(X_u:Y_u)\le2e^{-\gamma u}$ for all sufficiently large $u$,
with a uniform threshold. Start above the maximum height, where the
first set is empty. Given the bound at $2u$, put
$L=\lceil e^{\gamma u}\rceil$. For large $u$ we have
$2e^{-2\gamma u}\le1/L$ and $|X_u\setminus X_{2u}|\le L^2$.
With $b=1/L+N(1+\log(u/2))^K$, choose $\gamma>0$ small and then the
threshold large so $K_1(1+b+\log L)\le u/32$. The leakage bound is
at most $e^{-u/32}$. Apply (1) to $B=X_u\cap X_{2u}$ and use

$$
 I(B:Y_u)\le I(X_{2u}:Y_{2u})\le 1/L.
$$

This gives $I(X_u:Y_u)\le2/L$, proving the claim. When $s/8$ exceeds
the threshold take $u=s/8$. Otherwise take the threshold and add back
the omitted sites. Their number is bounded, and each costs at most
$2\log q$ by the chain rule. This proves the information bound.
Pinsker gives the full trace norm estimate.

## Scope and proof map

This is the square estimate needed at the tips of the regions in
[the proposed comparison of different tori, §1](https://github.com/LionSR/TNLean/pull/11733).
It controls correlations in **one** finite sample. Transferring it
through a folding map and proving that the ground states on different
tori agree locally still require separate arguments.

All names below are in `TNLean.PEPS.Approximation.Tips`.
The [blueprint](../../blueprint/src/chapter/ch24_peps_tip_information.tex)
lists the supporting declarations.

| Step | Principal declarations |
| --- | --- |
| Move the exchange away from each test | `exchange_twist`, `twist_commutator`, `doubled_propagates`, `Collar.filter` |
| Compare only the new information | `Collar.reset`, `swap_information`, `information_increment`, `paired_increment`, `square_reset` |
| Cover, round and sum | `NearPairs.profile`, `Profile.spatial`, `collars`, `new_cells`, `new_sites`, `cell_increase` |
| Pass from $2u$ to $u$ and restore the omitted sites | `exists_precision`, `exists_step`, `exterior`, `restore`, `profile_information` |
| Conclude both estimates | `near_pair_information`, `productError_sq`, `near_pair_product` |

Run `scripts/lake_build_locked.sh TNLean.PEPS.Approximation.Tips.Product`
to check the proof and all its dependencies.
