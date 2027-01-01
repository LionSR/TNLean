# A subgroup formula for the minimum symmetry breaking

For $\mathcal C=\mathrm{Vec}_G$ fix the boundary $L_J$ for
a subgroup $J$ with trivial cocycle. Fix a conjugation-invariant
subset $U$ containing the identity. Protect **every** simple
charge whose flux is outside $U$. This restriction on the list
allows an exact reduction of the [path graph](paths.md) to
subgroups. Projective representations enter only at a gapped end.

## The test

Keep subgroups $P\subseteq U$ up to conjugacy. They need not be
normal. Give a vertex the weight
$$
                       r(P)=|J\backslash G/P|
$$
and connect comparable subgroups up to conjugacy. To look for a
gapped endpoint at $P$, allow a cocycle $\psi$ on $P$. Its cost is
$$
      r_{\rm gap}(P,\psi)=\sum_{JgP}
          \dim Z\big(\mathbb C^{\,g\psi}[J\cap gPg^{-1}]\big).
                                                                    \tag{1}
$$
Here $Z$ denotes the ordinary algebra center and the cocycle
is transported by $g$ and restricted to the displayed intersection.

Start with the purely electric absorption
$B_H=\operatorname{Fun}(G/H)$ for $H\subseteq U$, with exactly
its local sectors soft. The minimum possible **maximum number of
physical sectors** on a path to a gapped model is
$$
   \min_{H=P_0,\ldots,P_s=P,\ \psi}
     \max\{r(P_0),\ldots,r(P_s),r_{\rm gap}(P,\psi)\}.          \tag{2}
$$
The minimum runs over walks in the graph, allowing length zero.
Use the same hypotheses and existence of representatives as in
[the path theorem](paths.md). The minimum is attained with that
many or fewer actual independent ground vectors at every time.
For the unbroken test keep only transitive $P$ on $G/J$ and
require the single twisted algebra at the final vertex to be
a matrix algebra. The [four-point example](four.md) has value two.

## Why this keeps every path

The following uses the finite-group boundary descriptions of
[Davydov, Theorems 3.3.2, 3.5.1 and 3.5.3](https://arxiv.org/abs/0908.1044)
and [Proposition 9.5](https://arxiv.org/abs/0908.1250).
The subgroup data and the double-coset multiplicities are
established categorical facts.

A connected commutative Q-system $B$ in $Z(\mathrm{Vec}_G)$ is
a $G$-equivariant graded algebra. Its identity-grade functions
are $B_P$ for a transitive $G$-set $G/P$. An embedding reverses
subgroup inclusion up to conjugacy by restricting to these
functions. At the base point the fiber is a twisted group algebra
of a normal subgroup of $P$, equal to $P$ for a Lagrangian
$L_{P,\psi}$. In particular $B_P$ is itself a subalgebra of $B$.

The fluxes appearing in $\Gamma(B)$ are exactly the conjugacy
classes meeting $P$. First consider $B_P$. Double braiding the
graded vector of degree $g$ past a function acts on its coset
by $g$ or its inverse, depending on conventions. The local part
of a free module keeps precisely the cosets fixed by $g$.
This retains every centralizer representation for an allowed
flux. Restriction of a local $B$-module to $B_P$ gives the same
necessary condition on its grades.

For the converse we need at least **one** centralizer representation
for each allowed flux. Put
$\mathcal D=\operatorname{Rep}_{\mathrm{Vec}_G}(B)$.
For $g\in P$ take the free module on grade $g$ and restrict its
right unit label to the base coset. This has a vector of grade $g$
from the identity of the fiber algebra. Its left unit label is
also the base coset, because moving a function through grade $g$
fixes that coset. This diagonal object occurs after forgetting
from $Z(\mathcal D)$. Indeed central induction of a diagonal
object $T$ has underlying sum of $a T\bar a$ over simples $a$,
including the term for that simple unit. By
[Davydov et al., Theorem 3.20](https://arxiv.org/abs/1009.2117),
the central objects forget to the underlying modules of local
$B$-modules. Some simple constituent in the original bulk thus
has the desired flux.

For the physical count, identity grade alone contributes
$r(P)$, the number of orbits on pairs of cosets. For $B=B_P$
this is the whole count. Thus every allowed vertex $B$ connects
to its allowed $B_P$ without increasing the count. Every
inclusion projects to an edge or equality, and every subgroup
edge lifts using the electric algebras. No path has been lost.

At a Lagrangian the count is precisely (1). On each orbit take
the pair of cosets $(J,gP)$. The matching grades in the two
fibers are the elements of $J\cap gPg^{-1}$, with one coefficient
line per grade. Equivariance asks for invariance under that
intersection. The $J$ lines have the untwisted conjugation action.
The other lines transform by conjugation in the twisted group
algebra, by braided commutativity and invertibility of the
homogeneous basis. Thus the invariant space has the dimension
of its center. Equivalently this counts irreducible projective
representations with the specified multiplier. In particular
$r_{\rm gap}(P,\psi)\ge r(P)$.

A walk lifts by using the electric algebras and the last inclusion
$B_P\subset L_{P,\psi}$. Conversely every path gives a walk by
the [fixed-resolution obstruction](resolution.md), and a gapped
endpoint with finite vacuum space must have Lagrangian absorption.
These two bounds give (2). The formula does not address arbitrary
lists of forbidden centralizer representations at a single flux,
nor a change of the marked physical boundary during the path.
