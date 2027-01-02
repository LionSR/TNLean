# A four-point test where the endpoint gives the wrong answer

There is a pure symmetric chain with a single physical vacuum and
a list of charges absent below energy one. There is a fully gapped
chain with **the same two properties**. Yet any continuous path
from the first to **any** gapped model keeping those charges at
uniformly positive cost must allow a second physical sector, under
the assumptions of [the path theorem](paths.md). Allowing two
sectors suffices, even to reach the specified second model.

Here four is the number of points of an action. The group has
order 96. The example uses finite categorical symmetry. A single
commutator detects the obstruction.

## The calculation over two bits

Put $V=\mathbb F_2^2$ and write its elements as $v=(a,b)$.
Let $D$ consist of triples $(v,f,z)$ with $f\in V^*$ and
$z\in\mathbb F_2$, multiplied by
$$
       (v,f,z)(w,h,t)=(v+w,f+h,z+t+f(w)).
$$
The last coordinate alone is a central subgroup $Z$ of order two.
Adjoin the order-three transformation
$s(a,b)=(b,a+b)$, acting dually on $f$ and fixing $z$.
This gives $G=D\rtimes\langle s\rangle$. It acts on four points
by translations $v$ and by $s$. Let $J$ be the stabilizer of zero.
For $\ell(a,b)=a\,e_2^*$ take
$$
       H=\{(v,\ell(v),z)\},\qquad K=\{(v,0,0)\}.
$$
Here $e_2^*(a,b)=b$. Both subgroups are transitive. Their
stabilizers are $Z$ and the trivial group respectively.

Let $U$ be the union of the conjugates of $H$.

* Every element of $K$ belongs to $U$. Indeed $(e_2,0,0)$
  belongs to $H$ and $s$ cycles all three nonzero vectors.
* No proper subgroup of $H$ is transitive. It would have to
  contain lifts of $e_1,e_2$. Their commutator is the generator
  of $Z$, so such a subgroup already has all eight elements.
* No subgroup inside $U$ properly contains $H$. Indeed $U\subset D$
  and the elements of $U$ with translation zero are exactly $Z$.
  Conjugation by $D$ preserves $(v,f)$ and $s$ preserves $Z$.
  Thus any subgroup inside $U$ has order at most $4\cdot2$.

The last two facts isolate the conjugacy class of $H$ among
transitive subgroups inside $U$, with edges given by inclusion.

## Translate this into physics

Use $\mathcal C=\mathrm{Vec}_G$ and the physical boundary $L_J$
with trivial cocycle. Its symmetry is the dual of $\mathrm{Vec}_G$
at the module $G/J$. It is noninvertible. For instance the three
nonzero points give an orbit of size three under $J$ and the
corresponding double coset gives a simple of dimension three
from the trivial stabilizer representation. The simple bulk
charges are flux conjugacy classes with a representation of their
centralizer. Require a positive uniform threshold for all charges
with flux outside $U$.

Use the [subgroup calculation](groups.md). Start with the model
for $B_H=\operatorname{Fun}(G/H)$ from [matching](joining.md).
Its residual order is $Z(\mathrm{Vec}_H)$ and there is a single
vacuum in the induced physical representation. Precisely the
charges with flux in $U$ have threshold zero. For the candidate
endpoint take the gapped model for the Lagrangian $L_K$. It has
one physical vacuum and every charge with flux outside $U$ still
costs at least one.

For a path with just one allowed physical sector the subgroup
at every vertex must be transitive. The calculation above forces
it to stay conjugate to $H$. Yet **every** Lagrangian at $H$,
with any cocycle, has physical count two. Its stabilizer is cyclic
of order two and the twisted algebra of that stabilizer is
commutative. This excludes even an alternative gapped endpoint.

Two sectors suffice. Use $L_H$ directly above $B_H$ to open
a gap. To reach the specified endpoint use
$$
      B_H\ \subset\ B_{H\cap K}\ \supset\ B_K\ \subset\ L_K .
$$
Here $H\cap K$ translates by the line spanned by $e_2$, so its
action has exactly two orbits. [Joining the edges](joining.md)
gives the desired models and paths on a common blocking.

Thus charge lists alone lose information even when every
forbidden charge is specified and the desired endpoint has a
unique physical vacuum. The extra datum is how all the endings
multiply. The conclusion concerns a uniform floor and a continuous
choice of pure symmetric state. It does not forbid a discontinuous
transition. See [the exact checks](path_checks.py) and
[a second example](twelve.md) with a faithful transitive action
of the starting subgroup.
