# Turning charge endings off continuously

Here is the operation on the inner chain in [the path theorem](paths.md).
Let $\mathcal E$ first be fusion, $Y$ a strong site, $\xi$ a
pure translation-invariant ground state for a finite-range positive
frustration-free interaction, with simple GNS vacuum. Put
$\mathcal R=Z(\mathcal E)$. We give a continuous path beginning
with this state on an enlarged site. At every strictly positive
parameter the only absorbed charge is the unit, and even the
zero-energy subspaces of all the nonunit inserted simples vanish.

## A dilute nested pair

Use the [nested pair model](arches.md) in the **fusion category
underlying** $\mathcal R$, on a site $Q$. With $0\le t\le1$
keep the allowed graph on $00,+-$ equal to the span of the
isometry
$$
                            (1,t r)/\sqrt{1+t^2}.
$$
Leave the other rules unchanged. This is a continuous family of
positive projections onto the forbidden complements. At $t>0$
take the balanced finite sums with factor $t$ for each pair.
The infinite sign probabilities are
$$
       p_0=(1+2t)^{-1},\qquad p_+=p_-=t/(1+2t).
$$
Indeed the finite sign law is this product measure conditioned
on balance. The conditioning costs $O(\log N)$ relative entropy
by the rotation and unimodality bound in the original proof.
Superadditivity of relative entropy against a product reference
and averaging disjoint blocks give the claimed bulk law. The local
move formula gains the factor $t$ per pair. The permutation argument
in [the tag proof](tags.md) is unchanged, since permuted words with
common completions have identical pair counts. Recurrence holds
for every $t>0$. The same enclosing pair kills the nontrivial
central lines. Thus the bulk state is pure, it absorbs only the unit
and has no other kernel, including in charged sectors.

The state is continuous in $t$. On a compact positive parameter
interval the common balanced completions in the tag proof can be
cut off at a common finite distance with arbitrarily small error.
The failure probabilities decrease to zero and depend continuously
on $t$ at each finite distance, so use compactness. Cauchy–Schwarz
bounds the omitted matrix elements. At zero the blank has probability
tending to one on every finite interval, which gives the product
state of blanks.

At $t=0$ the blank state absorbs the canonical Lagrangian algebra
of $\mathcal R$, by the [particle sector calculation](particles.md).
In every simple gas label its common zero vectors can have no
occupied sites. A finite preparation relative to the blank
has only finitely many brackets. In the completion this holds almost
surely by density. The blank exchanges make the law of occupied
positions invariant under finite permutations. A finite subset of
the integers with such a law is empty almost surely. Thus the only
kernel is the single blank in the unit gas label. This conclusion
does not use a positive spectral gap.

## Attach the layer without changing the ambient category

Let $U:\mathcal R\to\mathcal E$ forget the half-braiding. On the
product category $\mathcal R\boxtimes\mathcal E$ use the tensor
functor
$$
                 W(s\boxtimes b)=U(s)\, b .
$$
In multiplying two such images, move the next central object left
across the preceding $b$ using the inverse of its half-braiding.
The half-braiding law gives associativity. This functor is dominant
since $W(\mathbf1\boxtimes b)=b$.

Its central algebra is exactly the diagonal $\Lambda$ of
[the joining calculation](gluing.md), now in the center
$\mathcal R\boxtimes\mathcal R^{\rm rev}\boxtimes\mathcal R$.
Here are details of the marking. Right adjunction at the unit gives
the underlying object
$\bigoplus_r\bar r\boxtimes U r$ by rigidity. The evaluation on
a summand is the cap $U\bar r\,U r\to\mathbf1$. Sliding that cap
past $s\boxtimes b$ gives $c_{s,\bar r}^{-1}$ in the first
category and $c_{r,b}$ in the second. This follows by composing
the two tensor comparisons for $W$ with evaluation on either
side. Products are the adjoints under the functor adjunction of
two evaluations, which is the canonical diagonal multiplication.
Consequently the category of modules over this underlying algebra
is $\mathcal E$, with free objects sent by $W$. Indeed the
comparison on free Hom spaces is the adjunction
$\operatorname{Hom}(W a,W b)=\operatorname{Hom}(a,b\Lambda)$
obtained by bending $b$. Composition is multiplication of
$\Lambda$, and free objects suffice by separability. The
surviving charge $x$ in the first center factor acts by $U x$
with its original half-braiding. Crossing an object $W(s\boxtimes b)$
uses first $c_{x,s}$ and then $c_{x,b}$.

The enlarged site is therefore $U Q\, Y$ in the original category.
Take the product state upstairs on the unextended product chain
and compose it with the canonical expectation from the extension.
Keep the two positive interactions. Both the interaction and all
local expectations are continuous. At $t=0$ this is exactly the
original state embedded by the blank on $U Q$. Indeed the local
blank projection has probability one, and every observable in its
corner is already the compression of an observable of the second
chain. The claim concerns states. The Hamiltonian at zero may
have soft bracket excitations.

## Kernels and sectors

For a central simple $x$ in the surviving category, the restriction
of the inserted representation to the unextended product chain is
$$
            \bigoplus_r H^{\rm pairs}_{(x,\bar r)}
                                     \otimes H^\xi_r .           \tag{1}
$$
This is the same diagonal induction and cancellation as in
[the joining calculation](gluing.md). Here $H^\xi_r$ is the
possibly reducible inserted representation of $\xi$, and no
disjointness is assumed for it. The Hamiltonian is the sum of the
two positive generators on each term.

At $t>0$ the first representations for the vacuum $x=\mathbf1$
are irreducible and disjoint. An intertwiner of the induced vacuum
is determined on the generating $r=\mathbf1$ summand. Its
restriction there can only be a scalar by purity of $\xi$. This
proves purity of the enlarged state. Only $x=r=\mathbf1$ permits
any kernel in (1), and that kernel is one dimensional. Hence no
other charge is absorbed.

At $t=0$ the first space in (1) has a kernel exactly when
$x=r$, then a single copy of the blank. The old sector kernels
are therefore preserved. In particular when starting with trivial
absorption and no charged zero vectors there is no change to those
properties even at zero.
