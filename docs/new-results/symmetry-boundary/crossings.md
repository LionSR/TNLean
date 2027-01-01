# The crossing estimates used on a finite strip

Use the [strip expansion](strip.md) with $N$ primal lines, time
$[0,T]$, $q=\delta^2\in[2,4)$ and rates $1/q,1$. Boundary
identifications change the number of clusters in the weight.
Throughout, a crossing is a geometric path **inside** the indicated
rectangle. No jump along a boundary identification counts as part
of a crossing.

## Inputs

We use the box-crossing property with a buffer, for both primal and
dual paths. In a rectangle of fixed aspect ratio and large enough
scale, with a fixed proportional margin inside the sample, the
probability of a crossing in either direction is bounded below
uniformly in the exterior condition. Use
[Duminil-Copin, Li and Manolescu, (BXP), Lemma 3.1 and §5.2,
Propositions 5.1 and 5.3](https://arxiv.org/abs/1711.02338),
in the continuous-time convention of
[Evans, Lemma 8.1(2)](https://arxiv.org/abs/2611.27892).
A constant time rescaling only changes the aspect ratios.
Evans §8 also records positive association, comparison of wirings
and conditioning on the exterior. One may always round spatial
endpoints with a fixed slack in the rectangles.

The margin condition matters here. We need paths reaching **actual
edges** in certain specified boundary conditions. We give the
comparisons rather than using a crossing estimate at an arbitrary
free edge. The strong results on the square lattice in
[Duminil-Copin, Manolescu and Tassion](https://arxiv.org/abs/2007.14707)
are not needed.

## Three consequences

1. **Across the whole width.** Suppose the spatial sides are free.
   Allow any connections among the two temporal ends, even between
   them. There is a horizontal dual path from one spatial side to
   the other with probability at least $b(T)$, where for $N,T$
   above a fixed constant we can take

   $$
       b(T)\ge e^{-C(1+N/T)},\qquad
       1-b(T)\le C e^{-cT/N}\quad(T\ge N).                       \tag{1}
   $$

   To see this, extend the strip on its spatial sides and impose
   fully wired conditions on the enlarged boundary. Restriction
   induces a wiring at least as strong as the original one. All
   original top and bottom contacts are wired together, and the
   free sides could only gain connections. The larger primal law
   makes the dual crossing harder. Inside the enlarged strip, run
   a horizontal dual crossing past both original sides, near
   mid-height. Use a chain of $O(1+N/T)$ overlapping rectangles of
   bounded aspect ratio with transverse crossings of the overlaps.
   Each has a buffer. All these events are decreasing in the
   primal configuration, so positive association gives the first
   estimate. The path between its last visit to one side and first
   subsequent visit to the other crosses the original strip.
   In a tall sample use disjoint slabs of height comparable to $N$.
   Each has a fixed conditional chance of such a crossing given
   its exterior, giving the second estimate.

   A dual barrier forbids any vertical primal crossing. It also
   forbids every through strand of the open loop diagram since the
   latter follow the boundaries of thin primal neighborhoods.

2. **Joining two facing wired intervals.** Take a vertical corridor
   of width a large fixed multiple of its height $T$, with each
   temporal edge wired internally. Allow arbitrary lateral wiring.
   The probability of a primal bottom-to-top crossing is at least
   a fixed positive number. Indeed first minimize the primal
   wiring, leaving just the two wired edges. Identifying them
   together changes cluster number by at most one, so the cost in
   probability of using two separate wirings is at most a factor
   $q$. The law with these two edges joined and free sides
   dominates the restriction of a temporally enlarged strip with
   free boundary. In the latter use a buffered vertical crossing
   continuing beyond both ends of the original corridor. Its part
   between the ends suffices.

3. **Separating two wires.** When both temporal edges of a corridor
   are free and the sides arbitrary, a dual bottom-to-top crossing
   has probability bounded below. Enlarge in time with fully wired
   boundary and argue as in part 1. This path separates the two
   spatial sides provided no exterior identification bypasses its
   endpoints. In the binary choices of [the counting proof](strip.md)
   the paths lie in free gaps. No wire goes over any of these gaps
   except the joining edge of the particular bit, which is absent
   when its initial connection is tested.

In parts 2 and 3 take each corridor strictly within the designated
wired interval or free gap. Conditional on edges outside a corridor,
extra identifications can enter only on its sides or through the
specified wiring of the temporal ends. One can take all contact
regions strictly inside their windows, leaving a small collar on
both sides. When several such paths are required in disjoint
corridors, apply the bounds successively conditional on the exterior
of each. This works also for a mix of primal and dual paths, where
positive association alone would not justify multiplication.

## Changing a boundary wiring

Compare two wirings which agree except that one merges some specified
blocks. Explore all clusters touching those blocks in the more wired
sample. One can couple the two samples so that outside these clusters
the configurations and the remaining identifications agree. In
particular the connectivity of any list of contacts missed by the
exploration agrees.

Here is a justification for continuous time. Subdivide time with
mesh $b$. In each slice give a missing vertical edge odds $b/q$
and an added horizontal edge odds $b$, relative to an intact line
and no bridge. Apply the random-cluster weight to the graph.
Use the usual partial order on open edges. On this finite graph
expose an unexamined edge incident to the growing cluster, choosing
the same edge in both samples and a common uniform number.
Conditional open probabilities are ordered by the domain Markov
property and comparison. An adaptive order is valid since after each
step the unexplored marginal in either branch of the coupling is
its conditional law with that edge fixed. All edges leaving the
explored set are closed in both samples. Therefore the remaining
edges can be sampled identically. Common boundary wires incident to
the growing set are included throughout.

At fixed $N,T$ this comparison passes to the ordered-event expansion.
Under the independent measure the marked processes converge to the
Poisson processes, and simultaneous events disappear. The number
of components is at most $N$ plus the number of cuts. The exponential
moments of the latter are uniformly bounded at every fixed parameter,
so the tilted measures converge as well. The connectivity comparisons
depend only on the finite event orders up to null coincidences.
One can pass the bound on differences of expectations directly,
without choosing an infinite-volume coupling.

For example in the free buffer between two cells the chance of
reaching the second from the first is at most $(1-p)^l$ if $l$
disjoint separating corridors fit and part 3 gives probability $p$.
This gives an **absolute** bound on the effect of an extra joining edge
on another bounded test. To use it in a logarithm one needs a lower
bound on the test expectation. For a single joining edge that bound
is $1/q$. For an entire end it can be very small. This is why the
uniform comparison in [the strip proof](strip.md) instead keeps a
barrier under the law tilted by the entire end.
