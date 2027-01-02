# Which interfaces can be connected without closing a charge gap?

This is a proposed **existence theorem for paths of microscopic
models**. It asks for some representatives with prescribed endpoint
data. It does not assume any prescribed many-body wave functions or
make a claim about adiabatic evolution.

Fix the observable chain, its marked center $\mathcal U$, and the
physical boundary $L$ as in [the threshold theorem](classification.md).
Given a set $F$ of simple bulk charges and an integer $k$, form the
[finite graph](resolution.md). Its vertices are the connected
commutative Q-systems $B$ such that

$$
       \Gamma(B)\cap F=\varnothing,\qquad
                 n(B)=\dim\operatorname{Hom}(L,B)\le k .
$$

Here $\Gamma(B)$ is the set of charges with a local summand after
induction to $B$. A graph edge means an inclusion in either
direction. Use the actual multiplication, with no relabeling of
the bulk. This is the algebra ordering of
[Bhardwaj et al., §§III–V](https://arxiv.org/abs/2403.00905).
We give an operational interpretation of **components** of the
restricted graph.

## Statement

Two vertices are in the same component if and only if there exist
two corresponding models joined by a path satisfying the following
conditions.

* The endpoints have the prescribed full absorption algebras.
  At each endpoint precisely the right modules local over the
  absorption algebra have threshold zero.
* On one fixed blocking the interactions are periodic, bounded,
  uniformly finite range and continuous in the local terms.
  The selected symmetric ground states are pure, periodic and
  continuous on every local observable.
* Throughout the path every $x\in F$ has threshold at least a
  common $g>0$ in the full inserted sector $xH$. The physical
  representation count stays at most $k$.

For sufficiency, the interactions can be taken frustration free.
The induced physical ground space in the selected representation
can have **exactly** the stated representation count at every time.
Each Lagrangian endpoint can be fully gapped above these vacua.
For non-Lagrangian vertices the residual order itself supplies
arbitrarily low positive energies.

In particular, one can reach **some gapped model** from some
representative of a vertex under these rules exactly when its
component contains a Lagrangian. For the necessity here a gap
means a gap above a finite vacuum space. This accounts for
symmetry breaking up to the specified bound. The result classifies
the existence of these paths, not all phases represented by a vertex.

A [second criterion](persistent.md) protects each charge from
the time it becomes absent. Only some edges can then be run
backwards. [An example on four points](four.md) illustrates how individual
charge tests at an endpoint can miss a path obstruction.
Conversely a rule allowing only increases of the absorption algebra
can [exclude a possible path](reverse.md).

## Why the construction works

Necessity is [closedness at fixed resolution](resolution.md).
To see the converse, there are three operations.

1. **Match the ends.** For a vertex $B$ work on the chain obtained
   by adjoining just its charge endings. To return to the original
   observable chain put a matching projection between adjacent
   sites. [One broken match costs a fixed amount](matching.md).
   A line nonlocal over $B$ has to break at least one match, even
   if the rest of the Hamiltonian is gapless.
2. **Travel along an inclusion.** Suppose $B\subset C$. First
   build a model for $C$ using matching and a [nested pair](arches.md)
   state with trivial absorption in the remaining category. By
   transitivity this can also be viewed as matching for $B$ applied
   to a model on the extension by $B$. On that inner model turn
   on an [additional layer of nested pairs](layer.md), with arbitrarily
   small positive density. It removes every remaining charge ending.
   Thus the full absorption algebra changes from $C$ to $B$. The
   state is continuous because the additional pairs disappear
   locally at density zero. Along the edge the outer match for
   $B$ protects every charge in $F$. The count is $n(C)$ at the
   first end and $n(B)$ at positive density.
3. **Join adjacent edges.** Two constructions at $B$ may use
   different inner states with trivial absorption. With an extra
   layer of nested pairs present, [dilute the old sites](dilution.md)
   all the way to blanks. The exposed state on the extra layer is
   independent of the starting state. Reverse the procedure for
   the next edge. The [joining argument](joining.md) explains how
   to do this on fixed sites and also how to close the gapless
   construction at a Lagrangian with a gapped Hamiltonian.

The ground vector stays simple on the symmetric chain. Within
inserted sectors the only zero vectors are the actual absorbed
copies of the vacuum. Thus no step in the construction relies
on an extensive space of exact zero modes in these representations.
These are infinite-chain statements. They impose no condition on
a periodic ring with no boundary or state selection.
