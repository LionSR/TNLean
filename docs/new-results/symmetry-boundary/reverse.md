# A path needs one reverse arrow even with a single vacuum

This example distinguishes retaining every absent **simple label**
from retaining the whole algebra of charge endings. At the
starting vertex no sequence of inclusions into larger algebras
can reach a gapped vertex with a single physical sector. Yet
there is a continuous path to such a vertex satisfying
[the forward gap condition](persistent.md) and having a single
physical vacuum throughout. That path first forgets some endings
without restoring any missing simple label.

The construction uses an untwisted bulk group and a cocycle on
the physical boundary. This differs from [the four-point
obstruction](four.md), where even paths with reverse arrows fail
at count one.

## Two subgroups have the same allowed fluxes

Use the field $V=\mathbb F_4$ with $\alpha^2=\alpha+1$.
Take the group of triples in $V^3$ with multiplication
$$
           (v,m,z)(w,n,t)=(v+w,m+n,z+t+vn).
$$
Adjoin the order-three automorphism
$(v,m,z)\mapsto(v,\alpha m,\alpha z)$ to get $G$ of order 192.
It acts by translation by $v$ on the four elements of $V$.
Write $J$ for the kernel. In the group of triples take
$$
  K=\{(v,v^2,z):v,z\in V\},\qquad
  H=\{(v,v^2,z)\in K:\operatorname{Tr}(z)=a b,\ v=a+b\alpha\},
$$
where $\operatorname{Tr}(z)=z+z^2$ is the trace to $\mathbb F_2$.
The polarization of $a b$ on $v,w$ is $\operatorname{Tr}(v w^2)$,
so $H$ is a subgroup. Their sizes are 16 and 8. Their stabilizers
are the full last coordinate $V$ and its subgroup $\mathbb F_2$.

The subgroups are both transitive. No proper subgroup of $H$ is
transitive, since a lift of any nonzero $v$ squares to the
nonzero element of the stabilizer. But $K$ is contained in the
union of the conjugates of $H$. For $v\ne0$ conjugating by
$(0,n,0)$ shifts $z$ by $v n$, an arbitrary value. For $v=0$
the order-three action cycles the nonzero $z$. Consequently
$B_K\subset B_H$ and $\Gamma(B_K)=\Gamma(B_H)$, by the purely
electric calculation in [the subgroup formula](groups.md).
The reverse step $B_H\to B_K$ is allowed by the spectral rule.

## A boundary that distinguishes the stabilizers

Take $\mathcal C=\mathrm{Vec}_G$. Choose the physical boundary
$L_{J,\beta}$ as follows. The map from $J$ to
$V\rtimes\langle\alpha\rangle$ keeping just $z$ and the
order-three coordinate is a homomorphism. Pull back the cocycle
$$
    \beta((z,s),(t,r))=(-1)^{b(z,s t)},\qquad
    b((a,b_1),(c,d))=a c+a d+b_1 d
$$
in coordinates $1,\alpha$. The binary bilinear form is invariant
under simultaneous multiplication by $\alpha$, which proves the
cocycle identity. Its commutator form $a d+b_1 c$ is nondegenerate
on $V$.

The [double-coset count](groups.md) with a twisted physical
boundary uses the **ratio** of the two restricted cocycles.
Indeed the coefficient line at each common grade carries the
action on the target divided by the action on the source.
For an abelian intersection this leaves exactly the grades in
the radical of the ratio's commutator form. Identity-grade
counts for purely electric algebras are unaffected.

* At $B_H$ and $B_K$ the count is one by transitivity.
* At any Lagrangian containing $B_H$, count one would require
  a transitive subgroup contained in $H$ up to conjugacy. That
  subgroup must be $H$ itself. The intersection has order two,
  giving count two for **every** cocycle.
* At the Lagrangian $L_K$ with trivial cocycle the intersection
  is $V$. The ratio has nondegenerate commutator form, giving
  count one.

It follows that the walk
$$
              B_H\ \supset\ B_K\ \subset\ L_K
$$
gives the stated gapping path, while a walk consisting solely of
inclusions into larger algebras is impossible at this count.
In fact the first step halves the dimension of the absorption
algebra, from 24 to 12. In the constructed models the bulk
thresholds of every absent label stay positive once they become
positive. Neither this rule nor simplicity of the physical
vacuum fixes the number of independent ways an allowed simple
charge may end. The [finite checks](path_checks.py) verify the
group and cocycle computations independently of the path argument.
