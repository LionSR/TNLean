# The least possible number of low levels

There is a sharp version of the symmetry-breaking caveat on the
**untwisted physical ring**. It uses the difference between a state on
the symmetric observables and a symmetry-invariant state of the full
physical system.

Fix the [path model](intervals.md) of $\mathcal C,\mathcal M,X$,
with $X$ containing all simples. Let
$\mathcal E=\mathrm{Fun}_{\mathcal C}(\mathcal M,\mathcal M)$ and put

$$
 p(\mathcal E)=\min_{\mathcal N}
                 |\mathrm{Irr}(\mathcal N)|,
$$

where $\mathcal N$ ranges over nonzero indecomposable finite unitary
left $\mathcal E$-module categories. The regular module gives an upper
bound. Rank one is equivalent to a unitary fiber functor.

## Statement

Use uniformly bounded-range, bounded-strength self-adjoint terms from
the symmetric interval net $B$ around the ring, represented on
$\mathcal H_{\mathrm{Id}}(X^L)=\bigoplus_m\mathrm{Hom}(m,mX^L)$.
Write $E_{\rm vac}(L)$ for the least energy in the simultaneous
dimension eigenspace of the closed symmetry MPOs, computed below.
All unqualified eigenvalue indices count the **whole** physical ring
with multiplicity. Then

$$
 \boxed{\quad E_{\rm vac}(L)-E_1(L)\longrightarrow0
       \quad\Longrightarrow\quad
       E_{p(\mathcal E)}(L)-E_1(L)\longrightarrow0 .\quad}     \tag{1}
$$

There is no purity or translation assumption in (1). In particular it
is enough that the ground space contain an invariant vector. The
implication is uniform for fixed path data, range and strength bounds.
For every $\delta>0$ there exist $\epsilon>0$ and $L_0$ such that
$E_p-E_1\ge\delta$ implies $E_{\rm vac}-E_1\ge\epsilon$ when $L\ge L_0$.
Otherwise one could select a sequence contradicting (1). This gives
no effective formula for $\epsilon$.

One can replace the hypothesis in (1) by the existence of states
of excess energy $o(1)$ converging on the physical path algebra $A$
to $\omega\circ E_B$, with $E_B:A\to B$ the canonical expectation.
Here $\omega$ is any state of $B$.

Conversely after a **fixed further blocking** of these same sites,
there is a commuting projection interaction with exactly
$p(\mathcal E)$ ground states on every sufficiently long ring of
whole blocks and gap at least one above them. The ground space includes
a vacuum vector. The construction realizes the rank of any chosen
$\mathcal N$. The optimization permits a fixed period. Imposing
microscopic one-site translation symmetry may impose further restrictions.

### Lower bound

Suppose instead that $E_{k+1}-E_1\ge\delta>0$ on a subsequence.
If $E_{\rm vac}-E_1\to0$, take a lowest vacuum vector on each ring.
By the finite trace calculation below, any subsequential bulk limit
is an invariant extension $\omega\circ E_B$. Compactness gives at least
one such limit. We can now treat both versions of the hypothesis at once.

The [finite band argument](spectrum.md) applies to both the physical
interval net and the symmetric net. A fixed interval operator on paths
preserves both its endpoint labels and thus commutes with every disjoint
interaction. Local interactions have convergent subsequences. The GNS
representation on $A$ is a sum of at most $k$ inequivalent types of
irreducibles, possibly with multiplicity. The GNS representation on
$B$ has an irreducible subrepresentation, and it splits by the folded
spin argument there. Therefore the [single-endpoint count](corners.md)
gives $k\ge p(\mathcal E)$. This proves (1) by taking $k=p-1$ for $p>1$.

If $\omega$ is pure with a commutative absorption algebra, for example
pure and periodic, there is a second proof. The [cut bound](cut.md)
forces that algebra to be Lagrangian. Then
[Evans–Jones, Theorem 5.13](https://arxiv.org/abs/2507.05185)
identify the exact number of inequivalent irreducibles in the physical
GNS representation with the associated module rank.

### Why test for a vacuum?

Take the regular Ising module, $X=\mathbf1+\psi+\sigma$ and commuting
site projections requiring label $\psi$ at one site and $\mathbf1$
elsewhere. The common zero space on the untwisted physical ring is

$$
                   \bigoplus_m \mathrm{Hom}(m,m\psi).
$$

Only $m=\sigma$ contributes. The ground state is unique and the gap is
one. A vacuum vector cannot satisfy these pins since
$\mathrm{Hom}(\mathbf1,\psi)=0$. Changing that one pin to the unit costs
one unit of energy and produces a vacuum, so $E_{\rm vac}-E_1=1$.
The terms are symmetric. A nonzero vacuum weight is an additional
physical test. Conversely, counting **only** the vacuum spectrum can
remove the partner states predicted by (1).

## Selecting the symmetry-invariant subspace by closed MPOs

On the untwisted ring, the **unit line** restricts to the identity
on the legal paths. To restrict further to invariant vectors we use
all the closed lines. Write $s_m=d_m t_m:m\to mY$. In the convention
of [the interval calculation](intervals.md) the closed line for a
simple module functor $a$ acts by

$$
 (O_a s)_n=\sum_{m,i}(i^*\triangleleft1_Y) J^a_{m,Y}\,a(s_m)\, i ,
 \qquad i:n\to a m
$$

with isometry bases $i$. Resolving two consecutive endpoints gives
$O_a O_b=O_{a b}=\sum_c N_{ab}^c O_c$. In a product use first an
isometry into $b m$ and then one into its image under $a$.
These closed lines commute with all symmetric interval terms by
naturality. They commute also with terms through the chosen seam,
because inserting a resolution on each intervening label gives the
same cyclic contraction after shifting the starting vertex.

There are two ways of putting a line at an open endpoint. In the
direct sum over $m,n,i$ of maps $n\to (a m)Y$, take

$$
 \begin{aligned}
 (L_a s)_{mni} &= \sqrt{d_m d_n}\,J^a_{m,Y} a(t_m)i,\\
 (R_a s)_{mni} &= \sqrt{d_m d_n}\,(i\triangleleft1_Y)t_n .
 \end{aligned}
$$

Their pairings are

$$
 L_a^* L_a=R_a^*R_a=d_a\,1,\qquad R_a^*L_a=O_a.
$$

Indeed the two diagonal calculations sum $d_n$ over $n\subset a m$
or $d_m$ over $m\subset\bar a n$, with multiplicity. The sums are
$d_a d_m$ and $d_a d_n$ respectively by module dimensions.
Equivalently, the vector $d_m$ is the positive dimension vector of
the commuting right action and is carried to a positive multiple
of itself by each left action. These multiples give its unique
positive fusion character. For the mixed pairing the factors $d_m$
and $d_n$ cancel the two rescalings.

The following implication uses only these pairings and the fusion law.
The two Morita equivalent categories have the same global dimension
$D=\sum_a d_a^2$. Put

$$
 P_{\rm vac}=D^{-1}\sum_a d_a O_a.
$$

Rigidity gives $O_a P_{\rm vac}=d_a P_{\rm vac}$. Thus this is an
idempotent onto the common dimension eigenspace. For each $a$,

$$
 \|R_a s-L_a s\|^2
     =2d_a\|s\|^2-2\operatorname{Re}\langle s,O_a s\rangle .
$$

Hence an invariant vector has equal open maps, and conversely
$R_a s=L_a s$ implies $O_a s=d_a s$. For invariant $s$,
$\langle s,O_a v\rangle=\langle L_a s,L_a v\rangle
=d_a\langle s,v\rangle$, proving orthogonality of the idempotent.
Apply the preceding squared-norm identity to $s-P_{\rm vac}s$ and sum.
One obtains the exact diagnostic

$$
 \boxed{\quad\sum_a d_a\|R_a s-L_a s\|^2
                =2D\,\|s-P_{\rm vac}s\|^2.\quad}
$$

In the path model the equalities of the open maps say precisely
that the tuple $(t_m)$ defines an $\mathcal E$-module natural
transformation $\mathrm{Id}\to T_Y$. The double centralizer identifies
these with $g:\mathbf1\to Y$ by $t_m=1_m\triangleleft g$. This
derives the vacuum cap from the closed-line test.

Equivalently one may test a sequence of density matrices $\rho_L$.
For $w_L=\mathrm{tr}(\rho_L P_{\rm vac})>0$, positivity and commutation
with the Hamiltonian give

$$
  0\le E_{\rm vac}-E_1
      \le \frac{\mathrm{tr}(\rho_L(H_L-E_1))}{w_L}.
$$

A positive lower bound on $w_L$ and vanishing excess energy suffice.
Even a weight tending to zero is allowed if the excess energy is
$o(w_L)$.

## A finite test for the invariant extension

There is a convenient sufficient condition for the extension hypothesis.
If $g:\mathbf1\to Y=X^L$ is a unit vector of the vacuum charge, the
physical vector

$$
       \Psi(g)_m=\frac{d_m}{\sqrt{\sum_j d_j^2}}\,
                              (1_m\triangleleft g)              \tag{2}
$$

is in the untwisted ring. Every bulk limit of such states is the
canonical invariant extension of its restriction. The same holds for
density matrices supported in their span.

To check it, write $H_{mn}(Y)=\mathrm{Hom}(n,mY)$ and use the faithful
trace on the interval path algebra

$$
 \tau_Y(a)=\frac{\sum_{m,n}d_m d_n\,
          \mathrm{Tr}_{H_{mn}(Y)}(a_{mn})}{\sum_jd_j^2}.
$$

On symmetric operators it is the categorical trace by the module trace
identity. Let $E_Y$ be orthogonal projection onto the symmetric
subalgebra for this trace, hence the trace-preserving conditional
expectation. For the special case $Y$ simple it averages over the
endpoint multiplicities. In general it deletes cross-charge blocks
and averages the endpoint indices with the displayed weights.

These expectations commute with both interval inclusions. Indeed to
test $E_{YZ}(a\otimes1_Z)$ against $b\in\mathrm{End}_{\mathcal C}(YZ)$,
take the partial trace of $b^*$ over $Z$. On the diagonal summand
$H_{mn}(Y)\otimes H_{nl}(Z)$ this takes the ordinary partial trace
weighted by $d_l/d_n$, then sums over $l$. This follows by resolving
the cup on $n$ in an isometry basis $f:l\to nZ$ and its bends
$\widehat f^*$ of squared norm $d_l/d_n$ as in (5) of
[the path calculation](intervals.md). Thus the pairing equals
$\tau_Y(\mathrm{ptr}_Z(b^*)a)$, unchanged upon replacing $a$ by
$E_Y(a)$. Bending on the other side gives the left inclusion, now
with the initial endpoint weights. Hence the expectations define
one on the infinite net. It is $E_B$ by uniqueness for physical
boundary subalgebras ([Evans–Jones, after Definition 3.4](https://arxiv.org/abs/2507.05185)).

For an interval operator extended by identities to the chain cut at
the seam, its expectation in (2) is
$\tau_Y((1\triangleleft gg^*)a)$. The first factor lies in the symmetric
algebra. Replacing $a$ by $E_Y(a)$ leaves this unchanged, proving the
claim on every fixed interval away from the seam. Both the weights in
(2) and the use of all physical endpoints matter.

## Attaining the bound

Here is a construction on the given path Hilbert spaces. Its starting
point is the familiar Q-system fixed point of
[Meng–Yang–Lan–Gu, §V and Appendix G](https://arxiv.org/abs/2412.20546)
and [Ma–Yue–Lan, §4](https://arxiv.org/abs/2606.19137).
We give the finite-ring and marked-end counts explicitly.

By module Morita equivalence, for the chosen $\mathcal N$ there is a
connected special unitary Frobenius algebra $Q$ in $\mathcal C$ with

$$
               \mathcal M_Q \simeq \mathcal N
                  \quad\text{as left }\mathcal E\text{-modules}.
$$

Indeed transport $\mathcal N$ through the inverse bimodule of
$\mathcal M$, take the internal end of a simple generator of the
resulting left $\mathcal C$-module and transport the right modules
back. Use the unitary Q-system normalization with multiplication
$\mu$, unit $\eta$ and $\mu\mu^*=1_Q$. The cup $\mu^*\eta$ is the
standard self-duality in this normalization. Use
[Jones, §4.1.2 and Theorem 4.10](https://arxiv.org/abs/2304.00068)
for the unitary module construction.

Some power of $X$ contains $Q$. Indeed $X^2$ contains as many copies
of the unit as there are simple charges, using $a\bar a$ for each
$a$. Odd powers therefore have arbitrarily large multiplicities
when there is more than one simple. In $\mathrm{Vec}$ a connected
algebra is already the unit. Pin the chosen $Q$ summand on each new
site and on two successive pinned sites impose

$$
                     P=\mu^*\mu .
$$

Use as terms the onsite violation projections and the two-site
violation $1-P$ within the pins, zero outside. The Frobenius identities
and associativity give
$(P\otimes1)(1\otimes P)=\mu_3^*\mu_3$ for the threefold product
$\mu_3$, also the product in reverse order. Thus all terms commute.
On any open run of $l$ pinned sites the common projection is
$\mu_l^*\mu_l$, by the same identity. This remains true with either
endpoint fixed. On the ring we must impose the last bond too.

### Counting the missing bond

Let $F(m)=mQ$ denote free right modules, and $\widehat D$ the action
of $D\in\mathcal E$ on $\mathcal M_Q$. For the twist defined by (5)
of [the path calculation](intervals.md), the exact space satisfying
all constraints on a ring of $l\ge3$ blocks is isomorphic to

$$
 \mathrm{Nat}(\widehat D,\mathrm{Id}_{\mathcal M_Q})
    \simeq \bigoplus_{s\in\mathrm{Irr}(\mathcal M_Q)}
                 \mathrm{Hom}_{\mathcal M_Q}(\widehat D s,s).  \tag{3}
$$

Thus its dimension is the trace of the action matrix of $D$.
For $D=\mathrm{Id}$ this is the chosen rank. For other twists zero
is possible and means there is no zero-energy state. All positive
energies are integers. Commutativity also holds across the seam since
one can rotate any two neighboring bonds away from it. For three
sites the same two-bond calculation uses all three sites after that
rotation.

Here are details of the last constraint. The first $l-1$ bonds leave
tuples $t_m:Dm\to mQ$ embedded by $1_m\triangleleft\mu_l^*$.
Rotate the first block to the end and impose all open constraints
there again. Coassociativity factors out the common isometry
$\mu_{l-1}^*$ on the first $l-1$ rotated blocks. It suffices that the
rotation of the two-block tuple $(1_m\triangleleft\mu^*)t_m$ have the
same form with a tuple $t'_n$.

For $f:n\to mQ$ in an isometry basis write
$F_f=(1_m\triangleleft\mu)(f\triangleleft1_Q):nQ\to mQ$.
These span all right module maps by free-module adjunction. Their
adjoints are module maps by the Frobenius equation. The bend in the
rotation formula is
$\widehat f=(1_m\triangleleft\eta^*)F_f$.
The coefficient after removing $f$ from the two-block tuple is
$F_f^* t_m$. Rotate and bend the last output leg back. The required
identity becomes

$$
 \widetilde t'_n=\sum_{m,f}F_f^*t_m D(\widehat f),\qquad
 \widetilde t'_n=(1_n\triangleleft\mu)(t'_n\triangleleft1_Q)
                         J^D_{n,Q}:D(nQ)\to nQ .
$$

Here bending $\mu^*$ gives $\mu$ by the Frobenius and unit laws.
Precompose by $D(\widehat f^*)$ and use
$\widehat f\widehat g^*=\delta_{fg}(d_n/d_m)1_m$.
By free-module adjunction and
$\widehat f^*=F_f^*(1_m\triangleleft\eta)$, the equations are exactly

$$
 \widetilde t'_n D(F_f^*)=(d_n/d_m) F_f^*\widetilde t_m .
$$

They suffice by completeness of the bent basis. Taking the identity
free-module map gives $t'=t$. Thus the maps
$\widetilde t_m/d_m$ are natural on the free modules. Every module
splits off a free one by separability. Extending over direct sums and
restricting to the images of idempotents extends the transformation
uniquely. This proves (3).

On an open chain from $m$ to $n$ the space is already
$\mathrm{Hom}_{\mathcal M}(n,mQ)\simeq
\mathrm{Hom}_{\mathcal M_Q}(F(n),F(m))$.
One can select summands of either free module by end projections.
They act by postcomposition at the first block and precomposition at
the last in the module description. Indeed concatenation followed by
$\mu$ is composition of free-module maps. The adjoints in this
description agree with the physical inner products up to a common
factor for a fixed input endpoint $n$. For $f,g:n\to mQ$,

$$
        \mathrm{tr}_{nQ}(F_f^* F_g)=d_n\langle f,g\rangle .
$$

To check it, trace out the last leg of $\mu^*\mu$. By Frobenius this
is $(1\otimes\mathrm{ptr}_2\mu)\mu^*$. Connectedness makes
$\mathrm{ptr}_2\mu$ a multiple of $\eta^*$, and the full trace $d_Q$
sets the multiple to one. Thus the end projections are orthogonal
and commute with their adjacent bond projections by composition and
adjunction. The resulting zero-energy space is the Hom space between
the selected summands. These are marked boundary choices.

### The same count in bulk charge coordinates

For a central cap $z$, the open constraints leave
$f:F_{\mathcal C}z\to Q$. After rotation of the first site, bending
the last leg turns the seam equation into

$$
             \mu(f'\otimes1_Q)
                 =\mu(1_Q\otimes f)c^z_Q .
$$

Precompose with $1\otimes\eta$ to get $f'=f$. This is exactly the
central morphism condition for the full center of $Q$, so the
zero-energy space is
$\mathrm{Hom}_{Z(\mathcal C)}(z,Z(Q))$ by
[Davydov, §4](https://arxiv.org/abs/0908.1250).
In particular the unit morphism $\eta$ supplies a nonzero vector
$g=\mu_l^*\eta/\|\eta\|$ for the vacuum cap. Its image (2) is an
actual physical ring ground vector. Formula (6) of the path calculation
and (3) now give the same multiplicities in two bases, central
charges and symmetry twists.

### Checking the infinite-volume hypothesis

The vacuum vectors just constructed have a unique bulk restriction to
the symmetric observables. For a term $a$ on $j$ pinned sites,
compress with one extra site on each side,

$$
          \mu_{j+2}(1_Q\otimes a\otimes1_Q)\mu_{j+2}^* .
$$

This is a $Q$-$Q$ bimodule map by Frobenius. It is scalar by
connectedness and right-module adjunction. Consequently every
infinite state satisfying all local constraints on $B$ has the same
expectations. This is the screening argument of
[Ma–Yue–Lan, Lemma 4.5 and Theorem 4.6](https://arxiv.org/abs/2606.19137).
All bulk limits of our ground vectors satisfy the constraints, so
they converge on $B$. The restriction is pure because every summand
of a convex decomposition also satisfies the constraints. It is
translation invariant in the blocked units by uniqueness. Equation
(2) gives the required invariant physical limit. This proves attainment
of (1).

## Three small checks

* Fibonacci has $p=2$. A rank-one action would give an integer
  $n$ with $n^2=1+n$. The regular module realizes two.
* Ising has $p=3$. The nonnegative symmetric matrix for $\sigma$
  squares to $I+M_\psi$ and satisfies $M_\sigma M_\psi=M_\sigma$,
  with $M_\psi$ an involutive permutation. Rank one is impossible.
  On two labels a transposition forces all entries of $M_\sigma$
  equal, so $2n^2=1$. For the identity permutation the two rows
  must be orthogonal and both have squared length two, impossible
  for nonnegative integer rows of length two. The regular module
  realizes three. This applies to an **Ising symmetry** with the
  full indicated path presentation. The chain with just site
  $\sigma$ has the blocking issue described in [the interval
  discussion](intervals.md).
* For $\mathrm{Rep}(S_3)$ the forgetful functor gives $p=1$.
  The regular module has rank three. Its standard two-dimensional
  representation has trace one on the three fusion labels, so
  (3) leaves one zero-energy state in that twist at the regular
  fixed point. The minimum over all phases and the count in a
  specified phase are different questions.
