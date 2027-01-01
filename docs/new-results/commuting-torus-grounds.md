# A single exact tensor for unique commuting ground states on square tori

Consider [Question 9 of Cirac, Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15).
What happens when the translates of the interaction commute? Applying a finite product
of local ground projectors to a suitable product vector works at a fixed size. The
input vector might depend on the size and position. Also, invariance of a density
matrix allows a nontrivial translation phase on the ket. Both issues matter for a
single tensor repeated on all large tori.

**Claim.** Fix a finite physical dimension and a Hermitian matrix $h$ on $r\times r$
sites. Write $H_{m,n}=\sum_x h_x$ on the periodic $m\times n$ square lattice. Suppose
the translates commute on all sufficiently large squares, and $H_{L,L}$ has a
unique ground line on all sufficiently large squares. Then

1. On all sufficiently large rectangles there is a unique ground line. Its unit
   vectors are fixed by each lattice translation.
2. For a fixed finite test region, the ground density matrix on that region is
   **exactly constant** once both sides are sufficiently large.
3. One tensor, with finite bond dimension and the original physical alphabet,
   produces a nonzero vector on the ground line on every sufficiently large square.
   Thus the full trace-norm error is zero, with no accuracy dependence in the bond.

Commutativity on rectangles follows already from one sufficiently large
square. Two overlapping translates lift into a box of side at most $2r$
when the periods are at least $2r$. For disjoint translates commutativity is automatic.
Several pairwise commuting interaction shapes can be added at a common anchor, padding
by identities. Frustration freeness, a circuit description, a gap and a prior limit
are unnecessary here. The argument uses exact commutativity essentially.

## 1. Choose one eigenvalue

Take a threshold $B\ge \max(2,2r)$ beyond the two hypotheses. On each square of side at
least $B$, each $h_x$ preserves the ground line since it commutes with the total
Hamiltonian. Its eigenvalue there is the same at all anchors by translation symmetry
of the line. These numbers belong to the finite spectrum of $h$. Let $\lambda$ be
the least one, attained on side $N$. Let $P$ project onto the $\lambda$-eigenspace of
$h$, and $\Pi_{m,n}=\prod_x P_x$. All these factors commute. On every large square
the rank of $\Pi$ is at most one, since any vector it fixes has the least possible
ground energy density among the squares. At $N$ its rank is one.

The two tasks are now to transport a nonzero vector *up* in size, and to transport
uniqueness *down*. The same operation does both.

## 2. Join cylinders by rotating one strip

Cut the horizontal circle of an $m\times n$ torus just before column zero. Take $k$
copies of a nonzero vector $u$ fixed by all tests $P_x$. Write $v=u^{\otimes k}$.
Concatenate the cylinders in cyclic order, so each right edge now abuts the next
left edge. Let $S$ cycle just the first $r$ columns from each copy into the next one.

* Every test away from a join fixes $v$.
* A test crossing a join fixes $Sv$. It is an old periodic test conjugated by $S$.

Thus, writing $\Pi'$ for the new product of tests,

$$
\langle Sv,\Pi'v\rangle=\langle Sv,v\rangle
   =\operatorname{tr}(\rho^k)>0 ,
$$

where $\rho$ is the unnormalized state of the first $r$ columns of $u$. For the first
equality move each commuting factor to the side it fixes. For the second, sum first
over the complementary registers. Each copy contributes one entry of $\rho$ with
indices connected cyclically. In particular $\Pi'v$ is nonzero for **every** $u\ne0$
in the old joint space.

If the new space is a line, so is the old space whenever it is nonempty. Otherwise
choose independent old vectors $u,w$ and a coordinate nonzero on the output line.
That coordinate of $\Pi'(w+zu)^{\otimes k}$ is a polynomial in $z$ of degree $k$,
whose top coefficient is the same coordinate of $\Pi' u^{\otimes k}$. A complex root
contradicts nonvanishing. The same argument applies vertically.

Repeating a rectangle to a common square multiple in both directions now proves
$\operatorname{rank}\Pi_{m,n}\le1$ for every $m,n\ge B$. The argument also works for
a prescribed pattern of local eigenvalues repeated along with the cylinders. In
particular an eigenstate of energy density below $\lambda$ on any such rectangle
would give one on a square. Here one chooses a simultaneous eigenvector, which
exists by commutation. Hence whenever $\Pi_{m,n}$ is nonzero it is the ground
projection. To see uniqueness of that ground line even in the presence of other
patterns, repeat any different minimizing pattern to a square. It must be constant
there by square uniqueness and hence equals the original constant pattern.

## 3. Close a shorter strip

Two elementary facts explain why cutting does no damage deep inside a strip.

**Independence.** If $U=\prod_i P_i$ has rank one and each $P_i$ commutes with $A$
or $C$, then
$$
  \operatorname{tr}(UAC)=\operatorname{tr}(UA)\operatorname{tr}(UC).
$$
In $UACU$ insert $U$ between $A$ and $C$ by moving each test to a side that
absorbs it. A rank-one sandwich is scalar multiplication by the expectation.

**Comparison.** Let $U,J$ be products of two commuting families with $JU\ne0$.
The families need only commute internally. Suppose each test that fails to commute
with $A$ occurs in both families. If $JAJ=aJ$ and $UAU=bU$, then
$$
 aJU=JAJU=JAU=JUAU=bJU.
$$
For instance, each factor of the middle $J$ is absorbed by $JA$ if it commutes
with $A$, and by $U$ otherwise. This proves $a=b$.

Start from a nonzero $\Pi_{m,n}$. By joining copies take $W=km$ as large as needed.
Write $U=\Pi_{W,n}$, with unit vector $u$. Inside it take columns $0,\ldots,w-1$,
where $w\ge B$ and $W\ge w+2r$. Let $J$ be $\Pi_{w,n}$ tensored with the identity on
the remaining sites. Exchange columns $0,\ldots,r-1$ with $w,\ldots,w+r-1$ by a
swap $S$. The two separated strips have identical states $\rho$ by translation,
and joint state $\rho\otimes\rho$ by independence. Thus
$\langle Su,u\rangle=\operatorname{tr}(\rho^2)>0$. Every test of $J$ fixes $u$
if internal, and fixes $Su$ if crossing the new periodic join. Consequently
$\langle Su,Ju\rangle=\langle Su,u\rangle$, so $JU\ne0$.

This proves nonemptiness for **every** $w\ge B$ at height $n$, including primes.
Apply it first at height $N$, then vertically at each width. For any observable
inside columns $[r,w-r)$, every test touching it is common. Comparison shows
that its expectation survives closing the strip. By translation move a test of
horizontal span $d$ to that interior whenever $w\ge d+2r$. Compare two widths
by using the same large multiple $W$, then do the same in the other direction.
This proves exact local stabilization, including all matrix entries and arbitrary
disconnected test sets in the fixed box.

## 4. Eliminate the translation phase

Fix the height $n$ and let $T_m$ translate one column. Put
$a_m=\operatorname{tr}(T_m\Pi_{m,n})$. This is a character value, so $a_m^m=1$.
The essential step is a single finite matrix
$D$ giving $a_{km}=\operatorname{tr}(D^k)$ for **every** $k\ge1$, including $k=1$.

Here is the matrix. Write $M$ for the product of the internal tests on one block
of width $m$, and $Q$ for the product crossing its seam. On $k$ blocks the joint
projector is $M^{\otimes k} S Q^{\otimes k} S^\dagger$ with the same strip cycle
$S$ as in Section 2. For two configurations $s,t$ on a block let $R(s,t)$ replace
the first $r$ columns of $s$ by those of $t$. Let $N(s,t)$ read one column ahead,
using the first column of $t$ at the last position. Put
$$
 D_{(s,u),(t,v)}=M_{N(s,t),u}\,Q_{R(u,v),R(s,t)}.
$$
Indeed, on expanding the trace of the shift times the two layers, $s$ labels the
traced configuration on one block and $u$ the intermediate configuration between
layers. The next block supplies $t,v$. Summing around the ring gives exactly the
trace of $D^k$.

All these traces have modulus one. Write the nonzero eigenvalues of $D$, counted
with algebraic multiplicities, as $\mu_i$. Then the power sums of
$\{\mu_i\overline{\mu_j}\}_{ij}$ equal 1 at every positive exponent. Subtract
the singleton $\{1\}$ and collect equal bases. A Vandermonde system at consecutive
positive exponents is invertible because the distinct bases are nonzero. Thus the
multiset was a singleton. There is one nonzero eigenvalue and $a_{km}=a_m^k$.

Now $a_m=a_m^{m+1}=a_{(m+1)m}=a_{m+1}^m$. Raising to $m+1$ gives $a_m=1$.
Apply the argument in the other direction to kill the vertical character as well.

## 5. Produce one exact tensor

Fix $b\ge\max(3,B+2r)$. Use intervals of lengths $b$ and $b+1$ in each direction.
Choose once and for all unit ground vectors for the four tile shapes.

First join arbitrary widths $m_1,\ldots,m_k\ge b$ at common height $n\ge b$.
The product of the cylinder vectors has nonzero projection on the concatenated
torus. Indeed all internal tests already hold, so the squared norm after projection
is the expectation of the product of the crossing tests. This expectation sees
only the two endpoint strips of each cylinder. They are neighbours across its old
periodic seam and together span $2r$ columns. By Section 3 their joint state is
the same for every width, even though they can be entangled with one another.
Replacing every width by $b$ preserves that expectation. It is strictly positive
for identical cylinders by Section 2.

Take a grid of the chosen lengths on an $L\times L$ torus. Start with the product
of the tile vectors. For each horizontal band first apply the projector of the
whole band *closed vertically inside itself*. Next apply the full square
projector. The preceding paragraph applied horizontally and then vertically
shows the resulting vector $v_g$ is nonzero. Every $v_g$ belongs to the same
ground line. Translating the grid translates the vector, which leaves it fixed
by Section 4.

We must sum over the grids with a single local rule and avoid cancellation.
For each axis of a grid count its long intervals and the switches between
different lengths at successive intervals, including the last-to-first switch.
Let $s(g)$ be the sum of these four counts. Use the vector
$$
 \sum_g t^{L s(g)} v_g .
$$
In either direction write $L=kb+j$, $0\le j<b$. For $L\ge b^2$ we have $k>j$.
The fewest long intervals is $j$, and using more adds at least $b>2$. At the
minimum of the score there are $k-j$ short and $j$ long intervals in one run
of each type, with two switches if $j>0$ and none otherwise. These grids form
**one translation orbit**. The lowest coefficient is a positive integer times
one nonzero vector. Thus the bad values of $t$ are finite at each size. Choose
one positive real $t$ outside their countable union.

Here are explicit finite local rules explaining why this is one pure PEPS.

* At a site store two positions within intervals, each with its interval length.
  Advance by one until an interval ends, then restart at zero with either length.
  Copy each counter unchanged in the transverse direction. This gives one
  assignment per grid. At each start multiply by $t$ for a long interval and by
  $t$ for a change in length from the preceding interval. The transverse copies
  supply the factor $L$ in the exponent.
* Give each site a hidden spin for the tile state and another for the output
  of the band projection. At each tile origin use the corresponding tile-vector
  entry. For each of the two projection stages each tile groups the projectors
  anchored in it. Multiply the projectors in each group into one matrix on the
  union of its supports. This region is bounded in both dimensions by a constant
  depending on $b,r$, also when an interaction wraps within a band. All groups in
  a stage commute. For a finite local implementation, first apply all tests wholly
  within a tile, then all those crossing just a vertical join, then all those
  crossing just a horizontal join, then all those crossing both. In each layer
  group by tile, seam segment or crossing, respectively. Distinct groups within a
  layer have disjoint supports because $b>2r$. Include identity entries on
  untouched sites, and sum hidden intermediate spins between layers. For band
  closures, a horizontal join connects the opposite edges **of that same band**.
  Each local matrix entry is a function of a uniformly bounded neighbourhood.
* In general let $c_x$ contain all spins and counters at $x$, including the
  output spin, and let a local weight inspect $c$ on the box $[-d,d]^2+x$.
  Use as the right and up virtual labels the entire box at $x$, constrained to
  agree. Check its centre against the physical spin, multiply by the weight,
  and compare overlapping entries with the boxes arriving from the left and
  below. All stored entries must then equal the corresponding translated
  centres, by following unit steps to the centre within a box. Conversely every
  assignment has exactly one such set of boxes. Thus the periodic contraction
  is exactly the sum over hidden spins and grids, with finite bond at most
  $|\mathcal C|^{(2d+1)^2}$ for the fixed combined alphabet $\mathcal C$.

Only the original site spin is exposed. There is no position-dependent tensor,
physical flag or size-dependent choice of coefficients. The normalization and
global phase of the output can vary with $L$.

## 6. A check with entanglement and frustration

Give each site four qubits labelled east, west, north and south. Let $E_x$ project
onto a Bell pair between the east qubit at $x$ and the west qubit one step east.
Define $F_x$ similarly to the north. Different edges use different qubits. Take
$$
 h_x=-E_x-F_x+2(E_{x+\hat y}-E_x).
$$
The telescoping term sums to zero on every torus. The unique ground vector is a
product of Bell pairs on edges, and its energy per site is $-2$. A single $h_x$
has minimum $-4$, attained at $(E_x,F_x,E_{x+\hat y})=(1,1,0)$. Choosing its
bottom eigenspace as a test would give an inconsistent system. Section 1 instead
chooses $-2$, which selects $(1,1,1)$. Across the two cuts of a proper vertical
strip of height $n$, exactly $2n$ Bell pairs are split. Its state has $4^n$ equal
nonzero eigenvalues and the join overlap for $k$ copies is $4^{n(1-k)}$. The
proof requires positivity even when this number is exponentially small.

[Run the exact checks](check-commuting-torus.py) with Python 3 for the local spectrum,
eight small replica overlaps and the lowest-score grid orbits.

## What is verified

The [Lean modules](../../TNLean/PEPS/Approximation/Commuting) use the namespace
`TNLean.PEPS.CommutingTorus`. The two entry points are
`UniqueSquares.stable_ground_marginal` and `UniqueSquares.translate_ground`.
They concern the original square Hamiltonians and all ground vectors. The former
uses threshold $\max(B,d+2r)$ for a labelled test in a $d$ by $d$ box.

| Step | Lean declarations |
| --- | --- |
| Select a common spectral level | `UniqueSquares.select_level`, `UniqueSquares.ground_projection` |
| Rotate the first strips and descend uniqueness | `seamCycle_overlap`, `Joined.project_ne_zero`, `Joined.rank_le_one` |
| Close a shorter cylinder | `Compatible.factor`, `close_overlap`, `Compatible.compression_eq`, `close_trace_eq` |
| Compare arbitrary periods | `simpleTori_of_squares`, `SimpleTori.stable_marginal` |
| Compute the character | `joint_ring_layers`, `character_eq_trace_pow`, `character_eq_one`, `SimpleTori.translate_left` |

On rectangles the formal result concerns the selected joint line. The argument
with nonconstant eigenvalue patterns identifying it as the actual rectangular
ground line, and the tensor assembly in Section 5, are mathematical arguments
in this note. Neither is needed in the Lean proofs about square ground vectors.

## Scope and context

The commuting case is an exact algebraic statement. With noncommuting terms,
moving the tests through one another is unavailable. Exponential decay of
correlations by itself does not bound the relative error after conditioning on a
join of exponentially small probability. A different route, [Titov's projected
patches](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md),
uses a given accumulation point or a quantitative local limit. The construction
above uses two consecutive lengths as there, but needs neither a limiting density
as input nor any discarded fraction of the physical sites. The general fixed
noncommuting, uniformly gapped question remains open.
