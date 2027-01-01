# Which boundary nets occur below a gap?

Suppose we know a pure periodic ground state on the symmetric
observables. Form its GNS representation $\pi$. For each finite interval
$J$ take **all** bounded operators commuting with the represented
observables to its left and to its right. Call this algebra $P_\pi(J)$.
The question is about this inclusion of nets over $B$. It deliberately
forgets the detailed ground-state vector and the interaction.

## Necessity and sufficiency

Use the fusion chain $B$ of a finite unitary fusion category
$\mathcal C$ and a strong tensor generator. Allow fixed further
blocking. Among pure periodic ground states of bounded periodic
finite-range interactions in $B$ with a GNS gap above a finite vacuum
space, the inclusions $B\subset P_\pi$ are exactly the physical
path inclusions for finite indecomposable unitary right
$\mathcal C$-modules.

Equivalently the possible **boundary algebras in the center** are
precisely the Lagrangian algebras in $Z(\mathcal C)$. The equivalence
relation on inclusions is isomorphism over the identity of $B$,
preserving the interval actions. It is finer than just asking whether
two centers are equivalent. No claim about equivalence by a finite
depth circuit, a gapped path of Hamiltonians or an unbroken
translation symmetry before blocking is involved.

**Necessity.** By [the spectral theorem for the chain](infinite.md),
$A_\pi$ is Lagrangian. By [the exterior calculation](exterior.md),
$P_\pi(J)$ is the interval algebra of $|A_\pi|$, including its
embedding of the symmetric observables. In particular $P_\pi$ is
local. Moreover the [cut equality](cut.md) gives exact half-line
Haag duality at each blocked cut, so that
$P_\pi((p,q])=\pi(B_{\le p})'\cap\pi(B_{\le q})''$.

Use the known correspondence between Lagrangian algebras and
indecomposable module categories, in the chain realization of
[Jones–Schatz–Williamson, §4, Remark 4.2 and Theorem 5.6](https://arxiv.org/abs/2410.08884).
This gives a path inclusion, and the extension over the identity
remembers the isomorphism class of the algebra. In the other
direction a unitary algebra identification gives the interval maps
$f\mapsto(1_Y\otimes u)f$ in
$\mathrm{Hom}_{\mathcal C}(Y,Y F A_\pi)$. This proves the stated
identification at the level of nets.

**Sufficiency.** Fix the desired right module $\mathcal M$. Choose
a simple generator $m$. By module reconstruction identify $\mathcal M$
with left modules in $\mathcal C$ over its connected internal end $Q$,
and $m$ with the regular module $Q$. Take multiplication $\mu$ with
$\mu\mu^*=1_Q$. Use the [fixed point construction](minimum.md) with
a pin $u:Q\hookrightarrow X$ after further blocking and neighbor
projection $\mu^*\mu$. These are the familiar Q-system commuting
terms. We check that the **entire** requested path net occurs in
the resulting representation.

At each step take the unit path vector

$$
      v=(1_Q\otimes u)\mu^*:m\longrightarrow m X .
$$

It is a module morphism by Frobenius. Concatenation gives a consistent
state on the full path algebra $P$ using the vector $v_l$ on $l$
sites from $m$ to $m$. All its pins and neighbor constraints hold by
coassociativity. The restriction to $B$ is the unique state satisfying
these constraints by the screening calculation in [the fixed point
proof](minimum.md), hence pure and shift invariant in the blocked
units. Its GNS Hamiltonian has a simple vacuum and gap at least one.
Indeed each local vector is annihilated by all but finitely many
violation projections, which commute. It is a finite sum of
eigenvectors with nonnegative integer energies. Each vector of
zero energy satisfies all constraints, so any unit vector there
induces the same state. Irreducibility makes such vectors equal up
to phase.

The path vector is cyclic **already on $B$**. At length $l$ identify

$$
       \mathrm{Hom}_{\mathcal M}(m,m X^l)
                    \simeq \mathrm{Hom}_{\mathcal C}(Q,X^l)
$$

by free-module adjunction and the cup $\mu^*\eta$ of $Q$. Here
$\eta$ denotes the algebra unit. Coassociativity sends $v_l$ to
$u^{\otimes l}\mu_l^*$, a split monomorphism. Postcomposition by
$\mathrm{End}(X^l)$ produces every map out of $Q$. For a target $h$
use $h\mu_l(u^*)^{\otimes l}$. Thus each local $P$ vector can be
obtained on the same interval by a symmetric observable.

It follows that the full $P$ acts on $H_\pi$. This representation is
faithful by simplicity of the path algebra. Each coefficient
$\mathsf Z_z\to P$ of its inclusion algebra $L$ gives an independent
intertwiner $\mathsf Z_z H_\pi\to H_\pi$ by evaluation. Boundedness
uses the finite frame, and independence uses faithfulness. Thus
$[z:L]\le[z:A_\pi]$ for every $z$. Both total dimensions equal
$\dim\mathcal C$, forcing equality in every component. Now
$P(J)\subset P_\pi(J)$ by locality. By the interval formula for $L$
and the [exterior formula](exterior.md) their dimensions coincide.
This proves the equality on **each** interval.

## Comparison

[Jones, Theorem A, Definition 4.1 and Corollary 6.6](https://arxiv.org/abs/2612.31353)
classifies universality classes of condensation representations with
a gapped representative, allowing stabilization and imposing duality,
type I factor interpolation and completeness hypotheses. Here we
start with a Hamiltonian on a specified finite-site fusion chain.
We recover the dual interval inclusion without stabilization. We
use spatial splitting of the two halves, which does not presuppose
an intermediate type I factor within a fixed number of sites.
The Q-system fixed points and the Lagrangian classification used
above are prior results. The proposed deduction is the necessity
for the actual GNS gap together with interval-by-interval recovery.
