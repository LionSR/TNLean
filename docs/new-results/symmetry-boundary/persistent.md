# If a charge disappears, can it be kept out?

There are two versions of the question about opening a gap.
The [first criterion](paths.md) protects a fixed list, for example
all initially absent simple charges. Now impose a stronger rule.
At every time, each charge already absent must **stay** absent
with a uniform lower bound for the remainder of the path.
Precisely, for the thresholds in the full inserted representations,
require
$$
       \text{for all }t\text{ and }x,\qquad
       g_x(t)>0\quad\Longrightarrow\quad
                   \inf_{u\in[t,1]}g_x(u)>0.                  \tag{1}
$$
Thus a cost may turn on continuously from zero. We do not require
one common positive bound over all times at which a cost is nonzero.

## The directed test

Use the same models, endpoint conditions and count bound as in
[the path theorem](paths.md). Give the allowed graph the following arrows.
$$
      B\hookrightarrow C\quad\Longrightarrow\quad
      B\longrightarrow C,\qquad
      C\longrightarrow B\ \text{also if }\Gamma(C)=\Gamma(B).
$$
Here $\Gamma$ records the **set** of soft simple bulk labels at a
vertex. It does not record multiplicities. It reverses inclusion
by restriction of local modules.

**Criterion.** A path obeying (1) exists between some representatives
of the specified vertices, in the given order, exactly when there
is a directed walk. In particular the minimum peak count can again
be read on a finite graph. Even a path obeying (1) can need a
reverse arrow, as in [the order-four field example](reverse.md).

## Why the graph is necessary

At time $t$ let $B(t)$ be the [zero-set algebra](soft.md), a
subalgebra of the actual absorption algebra $A(t)$. Then
$\Gamma(B(t))=S(t)=\{x:g_x(t)=0\}$, which decreases by (1).
Write $B_\delta(t)$ for the [positive-resolution algebra](resolution.md).
We use three facts.

1. $B_\delta(t)\subset B(t)$, with equality for sufficiently
   small $\delta$ at a fixed time.
2. For **fixed** $\delta$, at any time $t$ all sufficiently close
   $u$ have $B_\delta(u)\hookrightarrow B_\delta(t)$ up to
   isomorphism. Otherwise a constant vertex subsequence contradicts
   [closedness](resolution_limit.md).
3. Given $s$, all sufficiently small $\delta>0$ have
   $\Gamma(B_\delta(u))\subset S(s)$ for every $u\ge s$.
   This is (1) and the finite fusion length bound.

In fact one may track **any chosen subset** of the bulk labels.
Intersect every $S$ and $\Gamma$ in this proof with that subset
and impose (1) only there. The proof is identical. Tracking only
the initially forbidden list recovers the undirected test since
the tracked soft set then remains empty.

For $u$ just to the right of $t$, use $s=t$ in fact 3 and choose
$\delta$ with $B_\delta(t)=B(t)$. Facts 2 and 3 force
$\Gamma(B_\delta(u))=S(t)$. There is a directed walk
$$
                 B(t)\ \longrightarrow\ B_\delta(u)\
                        \longrightarrow\ B(u).
$$
The first step uses the equal-set reverse arrow, the second
ordinary inclusion.

For $u$ just to the left of $t$, fix $s<t$ so that $S$ is
constant on $[s,t)$. This is possible by monotonicity and
finiteness. Choose $\delta$ small at $t$ and for fact 3 at $s$.
For $s\le u<t$ we have $\Gamma(B_\delta(u))=S(u)$ by facts
1 and 3. Thus for all such $u$ sufficiently close to $t$ there
is a directed walk
$$
                 B(u)\ \longrightarrow\ B_\delta(u)\
                        \longrightarrow\ B(t).
$$
All intermediate algebras are allowed by the charge and count
bounds. The two local assertions yield reachability of the
whole interval. Indeed the supremum of times up to which every
vertex has been reached is reached by the left assertion and
cannot be less than one by the right assertion.

## Why these walks suffice

Use the [construction for one inclusion](joining.md) in the
direction $B\to C$. On the part with active layer the soft set is
exactly $\Gamma(B)$ and every charge outside it has cost at least
one. At the point where the layer turns off the state has full
absorption $C$. Its soft set is contained in $\Gamma(B)$ by
matching, and contains $\Gamma(C)$ by the residual theorem.

Now interpolate at that same state to the chosen interaction for
$C$. At fraction $\lambda>0$ every charge outside $\Gamma(C)$
has cost at least $\lambda$ by positivity of both forms. Every
charge already positive at fraction zero keeps a lower bound given
by the minimum of its two endpoint costs. All charges in
$\Gamma(C)$ stay soft. Thus (1) holds throughout the edge. When
the two sets agree all charges outside this set have a common
floor in both directions. The other interpolations at fixed
vertices and the changes of sites preserve these bounds. Concatenate
finitely many edges.

## Relation to the Hasse diagram

[Bhardwaj et al., §III near (III.1), §V and note 57](https://arxiv.org/abs/2403.00905)
distinguish charge absence from algebra structure and use
**oriented** inclusion paths in their characterization of
intrinsic gaplessness. They distinguish permission by symmetry
from dynamical existence. [Pace et al., §3.5](https://arxiv.org/abs/2611.21715)
formulate the cost of gapping in terms of retaining the absence
of specified charges. Here we supply a particular microscopic
path condition, spectral definition and existence quantifier.
If multiplicities or definite junctions must be preserved,
condition (1) does not say that. A reverse arrow with equal
sets can lose precisely that information. This is a distinction
among the tests, with no claim about a prescribed renormalization
group trajectory.
