# An allowed endpoint that cannot be reached continuously

Here is a distinction between a list of charges and a path of
Hamiltonians. In the model below there is an unbroken gapped
endpoint in which every originally absent simple charge still has
positive cost. Yet a continuous path to **any** unbroken gapped
endpoint must lose a uniform lower bound on such charges, lose
continuity or purity of the symmetric state, or leave the class of
models in [the path theorem](resolution.md).

The example uses a finite noninvertible symmetry. It is not a
small local Hilbert space example. Twelve is the size of a permutation
set used to describe the group. All the group tests below can be
done without listing the elements of $S_{12}$.

## A hand calculation on twelve points

Write $H=S_4$, $d=(12)(34)$, $D=\langle d\rangle$. Let $H$
act by left translation on its twelve cosets $H/D$, faithfully since
the conjugates of $D$ intersect trivially. Let $G=S_{12}$ on those
points and $J=S_{11}$ the stabilizer of the base point. On the same
twelve points put $K=A_4$ acting **regularly**, by left multiplication
on itself. This is a second action, independent of the embedding of $H$.

| In $H$ | Cycle lengths on $H/D$ | Number of fixed points |
|---|---|---|
| Transposition | $2^6$ | 0 |
| Double transposition | $1^4 2^4$ | 4 |
| Three-cycle | $3^4$ | 0 |
| Four-cycle | $2^2 4^2$ | 0 |

Only the double transpositions can fix points, and they fix
$|C_H(d)|/2=4$ each. Squaring a four-cycle gives the last row.
Every nonidentity element of $K$ has the first or third cycle type.
Consequently each element of $K$ is conjugate in $G$ to an element
of $H$. **No single conjugation works for the subgroup.**
Indeed the only subgroup of order twelve in $H$ is its alternating
subgroup. Its stabilizer contains $D$, so it is not transitive.

## Which microscopic model?

Use $\mathcal C=\mathrm{Vec}_G$ and any strongly generating site
of dimension greater than one, allowing fixed blocking. A simple
of $\mathcal U=Z(\mathcal C)$ has a flux conjugacy class and a
representation of the corresponding centralizer. The physical path
module is the one for $J$ with trivial cocycle, with Lagrangian
algebra $L_J$. Its symmetry is the dual of $\mathrm{Vec}_G$ at
this module. It is nonpointed. For instance a double coset of $J$
not equal to $J$ itself gives a simple from the trivial stabilizer
representation of dimension $[J:S_{10}]=11$.

For a subgroup $P$ let $B_P=\mathrm{Fun}(G/P)$ in identity grade,
and let $L_{P,\psi}$ be the full center for a subgroup with cocycle
$\psi$. Write $L_P$ for trivial cocycle. Use the following two
models.

* **Start.** Absorb $B_H$ and take threshold zero exactly on its
  local modules and one on the others. The
  [realization theorem](classification.md) supplies the state and
  interaction. The residual order is $Z(\mathrm{Vec}_H)$, so this
  state is gapless. Its physical count is
  $\dim\operatorname{Hom}(L_J,B_H)=|J\backslash G/H|=1$ by
  transitivity. There is a single zero-energy vector in the
  induced representation by the construction and the
  [sector decomposition](infinite.md). The set $F$ of absent
  charges consists of **all** simples whose flux is outside the
  union of the $G$ conjugates of $H$.
* **A candidate endpoint.** Absorb $L_K$ at a gapped
  [fixed point](recovery.md). The physical count is one since
  $K$ acts freely and transitively. Its only zero-threshold charges
  lie in the object $L_K$, so have flux conjugate into $K$.
  Thus every charge in $F$ has strictly positive threshold. Finiteness
  gives a common lower bound at this endpoint.

The general [subgroup formula](groups.md) covers all intermediate
algebras. It gives count two for every Lagrangian with subgroup
conjugate to $H$ since its point stabilizer is cyclic of order two.

## Why no path can get around the difference

Apply the [path theorem](resolution.md) with the above $F$ and
$k=1$. By that formula every allowed vertex has a transitive
$P$ whose elements have the displayed types or are the identity.
Every edge gives comparable subgroups up to conjugacy.
The subgroup $H$ is isolated among such subgroups. It has no smaller
transitive subgroup by the hand calculation. The
[overgroup argument](overgroup.md) excludes a larger one.
Consequently every vertex in the initial component has subgroup
conjugate to $H$. None of these vertices is Lagrangian with count
one. This proves the obstruction even though the gapped candidate
passes the endpoint test.

The conclusion concerns a **uniform** gap for the specified list
of simple charges and a continuous choice of pure symmetric states.
It does not exclude discontinuous transitions or a path with an
extra physical sector. It gives a reason to track algebra inclusion
in addition to sets of absent simple labels in the setting of
[Bhardwaj et al., §§III–IV](https://arxiv.org/abs/2403.00905).
It makes no claim that the examples in that work violate its
stated assumptions.
