# Joining adjacent vertices on fixed microscopic sites

This finishes sufficiency of the [path theorem](paths.md).
For a vertex $B$ write
$\mathcal D_B=\operatorname{Rep}_{\mathcal C}(B)$ for the
possibly multifusion extension category, with the convention
of [matching](matching.md). It is indecomposable since its center
$\mathcal U_B^0$ has simple unit. In this note a model uses a
positive finite-range interaction with a chosen pure
translation-invariant state killed by all its terms.

## Choose one model at each vertex

Inside $\mathcal D_B$ take a model with trivial absorption,
simple vacuum and no zero vectors in any nonunit inserted simple.
It exists by [nested pairs](arches.md) on any simple unit corner
$\mathcal E$ and [moving the cuts](sites.md) back. When $B$ is
Lagrangian the corner has trivial center and is equivalent to
finite-dimensional Hilbert spaces. Use a gapped product model
there. Use sites containing all simples.

Lift it to $\mathcal C$ by matching for $B$, at cost one per
broken match. Its absorption is exactly $B$. The spectrum in
every simple nonlocal over $B$ has lower bound one. In the local
simples the thresholds are zero by the [residual theorem](residual.md).
There is just one kernel vector in the unit sector and none in
the other simple sectors. In particular the induced representation
of the physical boundary $L$ has exactly $n(B)$ independent
zero vectors by Frobenius reciprocity. At a Lagrangian the gap
of the corner survives up to the matching and enlargement costs.

## Matching in two steps

For an inclusion $B\hookrightarrow C$ the commutative algebra
$C$ is a local $B$-module. Denote its relative algebra by $C/B$.
This is connected in $\mathcal U_B^0$ by free adjunction.
Adjoining it to $\mathcal D_B$ gives $\mathcal D_C$ with
the same center marking. A module for the relative algebra is
precisely a $C$-module restricted to $B$ with its balanced action,
by associativity. Balancing a pair of these over $C/B$ imposes
the remaining $C$ relations after balancing over $B$.
The half-braidings on local modules descend by the same balancing,
which identifies the two markings.

On a site $Y$ of $\mathcal D_C$ the two successive matching lifts
give the very same **state** as the direct lift for $C$.
For detail, write $G_B$ for the free functor left adjoint to
the forgetful functor. The free functors compose by the unitary
identification
$$
               (X B)\otimes_B C\simeq X C .
$$
Balanced multiplication on $C$ and the balanced action on $Y$
are the restrictions of the original multiplication and action
divided by $\sqrt{\nu_B}$ in the isometric realization of relative
tensor products. Indeed the balanced unitor uses the action divided
by $\sqrt{\nu_B}$, and $B\to C$ is the relative unit. The new
special constant is $\nu_C/\nu_B$. The coisometry defining a
site compression in [matching](matching.md) is the module action
divided by the square root of the special constant. Composing
the coisometry for $C/B$ with the free image under $G_{C/B}$ of
the one for $B$ gives the action for $C$ divided by $\sqrt{\nu_C}$.
This is just associativity of the action, using
$B\otimes_B C\to C$ equal to the left action divided by
$\sqrt{\nu_B}$. Taking tensor powers proves the assertion for
every local observable. We need no equality of interactions.

Consequently both endpoint states of this edge are matching lifts
for $B$ of models on $\mathcal D_B$. Both inner models have simple
GNS vacuum. One has trivial absorption. The other has absorption
$C/B$ and no extra kernel vectors beyond absorbed copies, by the
same matching theorem.

## Join the two inner models

First work on a common fusion corner $\mathcal E$.
The following operation joins any two such inner models on the
same site $Y$. It is allowed to destroy the extra absorption at
one end immediately after leaving that end.

* Adjoin blanks so that the common site is
  $U Q\,(\mathbf1\oplus Y)$ as in [the extra layer](layer.md).
  At first the layer is blank and the old chain is fully active.
  Turn on the layer from parameter zero to one.
* With the layer on, [dilute](dilution.md) the active chain until
  it is blank. The resulting state is independent of the initial
  state. It has the same layer and the same blank second factor
  before taking the canonical expectation.
* Reverse these steps for the other model. At the common blank
  state interpolate between the two interactions by convex
  combination.

At every point with positive layer parameter the resulting state
is pure, has trivial absorption and has no charged zero vectors
by [the sector computation](layer.md). At layer parameter zero
the state and all inserted kernels are precisely the old ones
in the larger site. At either end one may again interpolate from
the originally chosen interaction at fixed state.

Here is the change to the common corner including its endpoints.
It also explains why the construction is local on a fixed lattice.
For a simple unit $i$ of $\mathcal D_B$ choose $m$ ending at $i$,
with sufficiently many copies of all simple arrows ending there.
Then $m\bar m$ contains both desired sites and all simples of
$\mathcal D_B$, and $\bar m m$ contains all simples of
$\mathcal E=(\mathcal D_B)_{ii}$, by rigidity and indecomposability.
Add unused levels to $m\bar m$ for both endpoint models and shift
the cuts to the site $Y=\bar m m$.
The proofs in [the site argument](sites.md) extend here. The finite frame uses only containment of simples, and the
alternating chain uses just associativity and the half-braiding
with $m$. In particular the same charge identification is used
throughout.

Choose $n\supset m$ so that $\bar n n$ contains the whole enlarged
site used for the path. Embed the site there, making the blank-layer
all-active copy of $\bar m m$ precisely the inclusion
$\bar u\otimes u$ for an isometry $u:m\to n$. This extension of
isometries exists by comparison of simple multiplicities. Shift
back to $n\bar n$. At each endpoint this returns exactly the
old state enlarged by the site inclusion $u\otimes\bar u$
after the original embedding into $m\bar m$. To check this,
pad an interval on each side by the appropriate half sites.
Compression by the alternating copies of $u,\bar u$ cancels
on the padded identities. What remains is the original interval
compression. In particular no change of the bulk marking or of
the endpoint state is hidden in the use of the fusion corner.

## Return to the physical chain

Apply matching for $B$ to this path with the same cost one.
The full absorption is $B$ whenever the layer is active.
At the two ends it has the stated endpoint values.
For every forbidden bulk charge $x\in F$ all summands remain
nonlocal over $B$. Indeed a local-over-$B$ summand of $xA$ would,
by restriction and free adjunction, give a local summand of $xB$.
Thus the energy floor one holds throughout. The matched-sector
calculation preserves precisely the inserted kernel counts.

At the endpoints these are the original states embedded into
possibly larger sites. Matching commutes with such an embedding
because its defining action coisometry is natural for module
isometries. Use one power of the original site object large enough
for all the finitely many enlargements and impose unit penalties on
unused levels, as in [the blocking argument](sites.md). If two
embeddings of a vertex disagree, join them by on-site unitaries.
The needed unitary group is a product of connected unitary matrix
groups on multiplicity spaces. Conjugation preserves all marked
charges, positivity and spectra.

At a common state but with different interactions, interpolate
linearly on the union of their finite lists of positive local
terms. In every inserted representation the positive form sums
use the same local fields. On these fields the energy bound is
linear in the interaction, hence persists by the core argument.
At an interior convex combination the common kernel is the
intersection of the two kernels. Both equal the absorbed vacuum
copies, intrinsically determined by the state. This also applies
inside the construction when interpolating at a common state.
The construction therefore joins finitely many edges with a
uniform finite range, bound and forbidden-charge floor. It gives
the stated endpoints, including their gapped choices when
Lagrangian, on a single fixed blocking.
