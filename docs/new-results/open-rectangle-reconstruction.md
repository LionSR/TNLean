# What an open MPO determines

**When can a piece of a chain be replaced inside every experiment?**
Keep both ends of every line. An MPO can have a simple periodic fusion
rule and still need arbitrarily many coefficients once the ends are exposed.
This note gives a finite test for a proposed dimension, identifies the least
coefficient space, and tests which local operations survive fusion. The
[weak Hopf appendix](#weak-hopf-recognition) gives a paper proof of a
recognition criterion. The [verification list](#verification) states exactly
which results Lean checks.

For the converse to Wang's Theorem 1 see [the exchange equations](which-solvable-tensors-come-from-bialgebras.md).
The empty sides give a bialgebra and recover the smallest auxiliary
solution. For his eventual-period conjecture see
[the two-step argument](two-steps-to-the-ribbon-twist.md).


## Which notion of equivalence?

The experiments fix the physical basis, the order of sites, the right
preparations, the left readings, and which cuts can be independently
opened. The theorem compares equality for these marked experiments.
A specified relabelling can be applied first. The minimal space keeps
exactly the linear relations common to all tests.

| Allowed test | What a segment must retain |
| --- | --- |
| Unchanged MPS exterior on each side | Its action on the reduced bond |
| In addition, any positive number of MPO layers | Also one open application |
| Two layers fused across an operator $X$ | The same fused label suffices precisely in the commutant test below |
| Independently opened intermediate cut | Apply that test with independent boundary labels on the pieces |

These conclusions do not require one-site injectivity. They do require
measurements of complex amplitudes or equivalent linear data. A list
of periodic fusion multiplicities supplies much less information.

## A test on neighboring rectangles

Write one site as $T=\sum_{i,j}|i\rangle\langle j|\otimes T_{ij}$ on
$U\otimes W$, with physical space $U$ and bond space $W$. Use complex
vector spaces throughout. Each entry of the following array is a number
once the exterior indices are fixed.

```text
      i₁   i₂   i₃          physical output
      │    │    │
 α₁ ──T────T────T── β₁
      │    │    │
 α₂ ──T────T────T── β₂
      │    │    │
      j₁   j₂   j₃          physical input
```

Use the physical pairs $p=((i_1,j_1),\ldots)$ as a row index and the bond
pairs $q=((\alpha_1,\beta_1),\ldots)$ as a column index. Denote the
contraction by $Z(p,q)$. Put **all** rectangles with $1\le |p|\le n$ and
$1\le |q|\le m$ into a single matrix. Call its rank $r(n,m)$ and the
supremum of these ranks $r$. Separate ranks at individual sizes miss
relations between sizes.

**Open-boundary realization theorem.** A $k$-dimensional coefficient space
can read all one-layer endpoints and split every word into two layers exactly
when

$$r(k+1,k+1)\le k.$$

More precisely, assign a vector $b_{IJ}$ to every pair of equal positive
length physical strings. For each bond entry $(a,b)$, a fixed linear
functional must give the $(a,b)$ entry of $T_{i_1j_1}\cdots T_{i_nj_n}$
at **every** length. Matrix entries suffice by bilinearity for arbitrary
left and right insertions. A single linear map must satisfy

$$\delta b_{IJ}=\sum_K b_{IK}\otimes b_{KJ}.$$

Finite dimension is possible exactly for finite $r$, with minimum $r$. In every case the space $B$ spanned by the complete rows
has a unique such coproduct and a multiplication by concatenation.
Every realization spanned by its word vectors maps onto it by a unique
word-preserving linear map. This map intertwines the coproducts, and also
the multiplications whenever concatenation is represented. At the minimum
it is an isomorphism. The same statements apply to labelled families by
taking a direct sum on the bond and retaining the block labels.

**Proof.** Suppose $r(n,m)=r(n+1,m+1)$. On columns through $m+1$, the
rows through $n$ already span those through $n+1$. Prefixing a physical
pair multiplies each matrix on $W^{\otimes j}$ by a fixed matrix. Thus
the span contains every longer row. On these unrestricted rows the
columns through $m$ now span those through $m+1$. Appending a layer
multiplies matrices on each physical space. The same argument finishes
the proof that the rank stays constant forever. Until it stops, every
diagonal step gains at least one dimension, starting with the empty table
of rank zero. This proves the finite bound.

Take $B$ to be the span of rows on all stacks. Each proposed realization
reads every row by iterating the splitting rule, hence every relation
between its word vectors holds in $B$. This gives the unique surjection
and the lower bound. Column evaluations separate $B$. Their pairwise products
as physical operators are evaluations on concatenated columns. Hence
applying two column evaluations to a proposed split gives zero on every
relation among rows. Such pairs separate even algebraic tensors in
infinite dimension, by restricting to the finite spans of their factors.
Thus the proposed $\delta$ is well defined. Splitting
twice sums two intermediate strings in either order. Splitting at a
horizontal cut separates the intermediate string into two independent
parts. Thus $\delta$ is coassociative and multiplicative. ∎

The empty physical word would retain the full identity pairing on the
bond, including inactive summands. No unit, counit, semisimplicity or
canonical form is assumed here. Rows form an algebra by joining sites.
In finite dimension its dual $A=B^*$ is a coalgebra by cutting sites, and
an algebra by stacking layers.
Confusing these two directions would replace the physical
intermediate-index sum by the wrong product.

**Why a proposed dimension matters.** Even a one-dimensional crossing
$T=z$ of modulus one has table $Z(n,m)=z^{nm}$. This is a Vandermonde
matrix. If $z$ has order $h$, its joint rank is $h$, with
$r(n,m)=\min(n,m,h)$. Otherwise the rank is infinite. The cutoff
$k+1$ is sharp and there is no bound in terms of the two local
dimensions alone. At order $h$ the example already comes from the
cyclic group of order $h$, by pairing a generator with the character
sending it to $z$. Thus even finite weak Hopf realizability cannot be
decided by a fixed finite Boolean combination of real polynomial tests
on all complex inputs. On this circle it picks out the roots of unity,
an infinite countable set.

## What survives a local intervention?

Let $\rho_L(f)_{IJ}=f(b_{IJ})$ for a boundary label $f\in A$. Suppose
$A$ has a unit $\varepsilon$, set $P=\rho_L(\varepsilon)$, and write
$X$ for an arbitrary operation on the $L$ physical spins. An insertion
between the layers gives the open coefficient

$$z^X_{IJ}=\sum_{K,H}X_{KH}\,b_{IK}\otimes b_{HJ}.$$

If it lies in $\delta B$, one can obtain its value on any two boundary
labels from their fused label alone. In finite dimension the converse
also holds by duality. Here is the exact test.

$$
\boxed{\ \forall I,J,\ z^X_{IJ}\in\delta B
\quad\Longleftrightarrow\quad
[PXP,\rho_L(f)]=0\quad\text{for all }f\in A.\ }
$$

**Proof.** Fuse the unit above $f$, then below it. Equal fused labels
force $PX\rho_L(f)=\rho_L(f)XP$, equivalent to the commutator test.
Conversely, under that equality,

$$z^X_{IJ}=\delta\left(\sum_K(PX)_{IK}b_{KJ}\right).$$

Evaluate both sides on $f,g$. The two matrices are
$\rho_L(f)X\rho_L(g)$ and $PX\rho_L(f)\rho_L(g)$, which coincide.
Simple pairings separate tensors. ∎

Every $X$ passes exactly when each $\rho_L(f)$ is a scalar multiple of
$P$. Indeed a matrix unit at the seam exposes $b_{IK}\otimes b_{HJ}$.
Putting the unit on opposite sides equates
$P_{IK}\rho_L(f)_{HJ}$ and $\rho_L(f)_{IK}P_{HJ}$.
If $P=0$ all readouts vanish. Otherwise fix one nonzero entry of $P$.

For a contiguous insertion no padded tests are needed. Extra exterior
words multiply $z^X$ by elements of $\delta B$ on the left and right.
For separated support, expand the operation in matrix units, leaving
the gaps unmarked. Each gap enters linearly via $\delta b_w$. At finite
rank it suffices to test empty gaps and positive gaps of length at most
$r$ by the span argument. For independent marks on both sides of a cut
apply the test to the tensor product of the two boundary actions. A
periodic closure that fixes or correlates the two labels supplies fewer
tests. An insertion failing a test can still be evaluated by retaining
its two open labels at the seam.


## What has to be kept at a cut?

Give a right input $e$ and record the vector $p(w)e$ of all left readings.
For example $p(w)e=P A_w E e$ for an MPS, with arbitrary $P,E$. One cut exposes a bond vector.
Two cuts expose the way a segment acts on bond vectors. The two spaces
usually have different dimensions.

* **One cut.** Form $H$ from the span of functions $h_{v,e}(u)=p(uv)e$,
  including empty prefixes and suffixes. The input is $h_{\emptyset,e}$,
  the output evaluates at the empty prefix, and the word acts by
  $(x_w h)(u)=h(uw)$. Thus $x_w h_{v,e}=h_{wv,e}$ and $x_w x_t=x_{wt}$.
  In any realization send a bond vector $y$ to $u\mapsto P A_u y$.
  The reachable span of $A_v E e$ maps onto $H$ and its kernel consists
  exactly of the reachable vectors never read by any prefix. This proves
  minimality. Two systems give the same readings on all words exactly
  when these reduced systems intertwine by a linear isomorphism preserving
  inputs and outputs. It is unique since the input orbits span.
* **Two cuts.** To replace a segment $I$ between unchanged exteriors
  $u,v$, keep the operator $x_I$ on $H$. It records every $p(uIv)e$.
  These measurements separate its entries since $h_{v,e}$ span and
  evaluations at $u$ separate functions. This explains why the dimension
  of a space of segment coefficients can exceed the bond dimension.
* **A segment with a symmetry acting on it.** To keep the original
  readings and allow arbitrarily many open MPO layers on that segment,
  keep just

$$
   g_I=(x_I,z_I),\qquad z_I=\sum_J b_{IJ}\otimes x_J .
$$

**Minimality with arbitrary exteriors.** The span $G$ of these pairs for
positive $I$ is the least linear coefficient space that reads every
unchanged exterior and allows another layer to split off by the rule
$\alpha g_I=\sum_J b_{IJ}\otimes g_J$. Indeed this last vector has
components $z_I$ and $(\delta\otimes 1)z_I$ after reassociating.
So the rule respects every linear relation and is coassociative. Conversely
if $y_I$ are competing coefficients, reading all exteriors gives a linear
map $q:y_I\mapsto x_I$ by separation. Applying $q$ before and after a
single layer gives the map $y_I\mapsto g_I$. On spanning families this is
the unique word-preserving surjection, and it intertwines the actions.
Also $z_{IK}=z_I z_K$ by splitting the intermediate string. Consequently
$G$ is an algebra under componentwise multiplication and its action
preserves multiplication. One may therefore join separately retained pieces. A joined
coefficient need not recover independent labels at a discarded cut.

The direction of the action matters. The rule $\alpha$ is a left
$B$-coaction without a counit requirement. Contracting its first leg
gives a **right** $A$-action on the segment coefficients. Boundary
functionals on $G$ therefore carry a **left** $A$-action, exactly the
order in which matrices act on physical states.


A bare segment suffices precisely when projection $G\to\operatorname{span}
\{x_I\}$ is injective. A counital action additionally requires that the
physical support fix the words, $(\varepsilon\otimes 1)z_I=x_I$. Fixed boundary measurements do not give access to a hidden bond basis.
The kernel of observation is a space of bond vectors. The Jacobson
radical is an ideal of the word algebra. Even a nonzero radical can be
fully visible with open ends.

All bare cut statements include $p(\emptyset)$ as specified data. When only
positive lengths are measured one may use the same chosen value, for example
zero, to compare two languages. Every test $p(uIv)e$ for a positive segment
is independent of that choice. A supplied realization with a different
empty value may need augmentation for this convention.


## One noninvertible example

On two physical symbols choose $T_{00}=E_{00}$, $T_{11}=E_{11}$,
$T_{01}=T_{10}=0$ on a two-dimensional bond. Closing the ends projects
onto the two uniform strings. The two open readings distinguish those
strings separately. At any stack height a nonzero word gives a tensor
power of just one of the two projections. The joint rank is two already
on a single site and layer.

Feed in $(|0\rangle+|1\rangle)^{\otimes L}$. Its bare cut and bare segment
both have dimension one. The two open readings after one layer are the
amplitudes of the two components of a GHZ state. At length two the
required data are

| Word | Bare | First reading | Second reading |
| --- | ---: | ---: | ---: |
| $00$ | 1 | 1 | 0 |
| $11$ | 1 | 0 | 1 |
| $01$ or $10$ | 1 | 0 | 0 |

These three rows are independent. They exhaust all possibilities at every
length, so three coefficients are necessary and sufficient. If one
assumed a counital action on the input, the last row would be lost.

Now insert SWAP between two layers on these two sites. It fixes both
uniform strings, hence passes the commutator test. Open a cut between
the two sites and choose the two readings independently. The projection
onto $01$ is now available. SWAP moves it to $10$ and fails the test.
Thus a single cut changes which local operations survive fusion.


## Why periodic fusion can miss the obstruction

An attractive shortcut is to compress a single open line and infer the
rest from periodic fusion. Take $T=I\otimes(I+E_{12})$. Every closed word
gives twice the identity operator. One-layer word products span only
$I,E_{12}$, and the radical element $E_{12}$ is measured by open ends.
At length $n$ its corner entry is $n$. Stack $m$ layers and choose this
corner on each one. The result is $n^m$. These polynomials are linearly
independent as functions on positive lengths. No fixed finite coefficient
space works, even though a one-layer compression and a trivial periodic
fusion description both exist. The periodic operator $2I$ is nonunitary.

Failure on one layer need not persist. For example the scalar $T=-1$
has only one one-layer coordinate, $(-1)^n$. Squaring it produces the
independent constant function. The two coordinates together suffice.
More generally the obstruction for a fixed image has a simple form.
For a surjection $\pi$ from the positive free algebra on letters $a_{ij}$,
use $\Delta a_{ij}=\sum_k a_{ik}\otimes a_{kj}$ and extend by products.
A splitting on the specified image exists precisely if

$$
   (\pi\otimes\pi)\Delta(\ker\pi)=0 .
$$

Over a field this is the coideal inclusion, by taking bases adapted to
the kernel. The forward implication applies the split to zero. The reverse
implication factors the displayed map through $\pi$. Coassociativity and
multiplicativity descend by surjectivity. The rectangle theorem tests a
stronger question. It permits a different, larger algebra and still
decides, for any proposed bound, whether *some* such algebra suffices.


## What symmetry data are classified?

The complete rectangle table fixes $B$, its marked words and coproduct,
and the individual bond modules for the supplied blocks. In formulas,
a one-line representation sends $b_{IJ}$ to the original word matrix
$T_{i_1j_1}\cdots T_{i_Lj_L}$. Stacking two such representations
uses $\delta$ and the given block labels. No reduction of a nilpotent
extension is justified by equality of periodic traces.

For two realizations with the same marked data, their minimal operator
spaces are related by a unique linear isomorphism carrying every
$b_{IJ}$ to its counterpart. It preserves both cuts automatically.
The exterior tests for a fixed state then give the unique corresponding
segment isomorphism by the paired construction. Conversely an
isomorphism preserving the words, the readings and these operations
gives identical marked contractions by composition. This is an
equivalence for ordered open experiments. In particular it requires
the same one-line preparations and readings, identified by a specified
linear change if needed. An arbitrary isomorphism of fusion rings
cannot supply them.

**Junctions.** In a weak Hopf model the product of two unital bond
modules is supported on
$(\psi_a\otimes\psi_b)\delta(1_B)(W_a\otimes W_b)$.
All compatible junctions from and to that support can be found by
solving the intertwining equations for a basis of $B$. A proposed
junction need only be checked on generating letters, including dual
directions when they are needed. A complete splitting using prescribed
simple channels exists precisely when the multiplicities of every
simple constituent of the supported product agree with the prescribed
ones. Indeed finite-dimensional $C^*$-algebras are sums of matrix
algebras. Isometric splittings differ by unitaries on multiplicity
spaces. The product of three modules has the same support under either
bracketing by coassociativity and the weak unit law. The change between
the two composite isometric decompositions is the associator in
those bases. Its pentagon holds because both routes are changes
between the same initial and final decompositions.

These statements determine a concrete category of supported modules
and the possible maps. They give no distinguished basis of junctions.
If particular maps are marked, their matrix elements are additional
data. In a reachable and observable reduction a junction descends
by restriction and quotient exactly when it sends the reachable
space into the corresponding reachable space and the reachable
unobservable kernel into the corresponding kernel. Equality of maps
after descent is equivalent to equality between all reachable right
preparations and separating left readings. The same test applies to
adjoints when required. A nonorthogonal reduction does not automatically
respect adjoints.

**Limits.** Linear closure without a star or a weak unit need not give
semisimplicity, dual objects or orthogonal splittings. The classification
does not infer a Hamiltonian symmetry from an arbitrary tensor, identify
gapped phases, or infer open data from a periodic family. To impose
a specified physical symmetry condition one still has to check it on
the represented operators. For example, preserving a subspace with
orthogonal projection $R$ requires $(1-R)\rho(f)R=0$ for every relevant
label. This is a linear test on their span. For star-closed labels it
is equivalent to commutation with $R$.


## A dynamical consequence of opening all ends

There is a distinction between stacking layers on different copies of a
bond and repeatedly applying the **same** operator to the same physical
and bond registers. The latter probes the spectrum of a crossing.

The [separate proof of the period formula](two-steps-to-the-ribbon-twist.md)
addresses Wang's conjecture (E21). In any finite $C^*$-weak Hopf model
each rectangle obeys $T_{i,j}^{N+2}=T_{i,j}^2$, where $N$ is the order
of the ribbon twist of the double. Indeed the rectangle is the image
of the canonical element under the two tensor-power representations.
These maps can be nonunital, which poses no problem for positive powers.

Conversely the least common period after two steps for the finitely
many enlarged rectangles at a rank plateau is exactly the twist order
of the **minimal** weak Hopf model. Their evaluations jointly separate
the two factors, hence their tensor product. Any identity of these
rectangle powers holds on the universal crossing, whose least period
is the twist order. Either direction uses all exterior entries. A
single unmarked periodic operator can miss entire charge sectors.

This also gives an inexpensive obstruction before attempting a rank
calculation. A Jordan block at a nonzero eigenvalue, an eigenvalue
other than zero or a root of unity, or a zero Jordan block of size
greater than two rules out such a model. Passing this obstruction
alone is insufficient.


## Scope and primary sources

The criterion here concerns exact open experiments on fixed finite
physical and bond spaces. The following comparisons explain which
parts are classical and where the argument makes additional claims.

* The one-cut residual argument is classical. See [Kiefer](https://arxiv.org/abs/2009.01217),
  Theorems 3.6, 3.7 and 4.3 and the historical remarks there.
  Vector outputs and labelled preparations use the same linear proof.
  The [uniform MPS with a boundary paper](https://arxiv.org/abs/2512.11968),
  Theorem 3, instead constructs a generalized canonical form under
  stability and translation-invariance conditions after blocking.
* [Molnár et al.](https://arxiv.org/abs/2204.05940), Theorem 3.1 and
  its translation-invariant converse on page 9, already dualize the
  word algebra to a coalgebra. Definitions 4.1–4.2 and §4.1 give the
  pre-bialgebra and MPO dictionary. Definitions 5.1–5.2 set out the
  weak axioms. This note tests an arbitrary tensor for a finite
  coefficient space on both axes and, separately, for an actual
  weak Hopf realization. The row algebra of positive words can lack
  a unit or a counit.
* [Garre-Rubio, Lootens and Molnár](https://arxiv.org/abs/2203.12563),
  (2), (7) and Appendix A, assume simultaneous arbitrary-boundary
  closure and compatibility. The existing TNLean chapter 30 proves
  corresponding decompositions under spanning hypotheses. Here the
  dimension can increase when closing under stacks or under actions
  on a segment. The test counts the increase even when one-layer
  closure fails.
* [Liu et al.](https://arxiv.org/abs/2509.03600), §§II–III and
  Appendices D–E, treat structures beyond weak Hopf algebras, including
  nonunital cases. Their Theorem IV.1 is a sufficient construction of
  MPDO renormalization fixed points. No converse to that theorem is
  claimed.
* The closest model reconstruction is [Banica](https://arxiv.org/abs/math/9804016),
  Definitions 1.1–1.3 and Theorem 1.1. He characterizes the minimal
  ordinary Hopf model of an invertible vertex tensor by two-sided
  faithfulness and iterated inverse transposes. Theorem 5.1 treats
  twisted biunitaries. See also [Banica and Bichon](https://arxiv.org/abs/0807.3827),
  Theorem 2.1 and Proposition 2.2, on Hopf images. The use of both
  orientations and the strategy of taking the observable quotient
  have clear precedents. The additional questions here are how to
  recover the missing inverse on proper supports and how to test a
  specified finite dimension in the weak setting.
* [Böhm and Szlachányi](https://arxiv.org/abs/math/9810070), (2.1)–(2.4),
  Propositions 3.3 and 4.2 and Theorem 4.5, reconstruct from a multiplicative
  partial isometry on two copies of one space with pentagon conditions.
  [Wang](https://arxiv.org/abs/2409.17215), (8)–(9) and Appendix C.2,
  derives partial isometries and commuting projections from a given
  weak Hopf model. The reverse direction here starts with two possibly
  different spaces and a rectangular array of the given crossing.

**Proposed contributions.** The neighboring-rectangle criterion for
exact arbitrary-boundary realization, the minimal segment construction
with simultaneous exterior and layer tests, the criterion for discarding
a marked intervention, and the local weak Hopf recognition argument are
the claims to compare with prior work. The comparison does not determine mathematical priority.


## Weak Hopf recognition

**Status.** This appendix is a mathematical argument independent of the
Lean results. The local recognition and minimal subquotient assertions
below are proposed here for examination. No claim of priority or formal
verification is made.

### The question and the answer

The physical space $U$ and bond $W$ are nonzero finite-dimensional Hilbert
spaces with fixed metrics. A model consists of a finite-dimensional
$C^*$-weak Hopf algebra $A$, its dual $B$, and unital star representations
$\phi:A\to\operatorname{End}U$ and $\psi:B\to\operatorname{End}W$, such that

$$
 T=(\phi\otimes\psi)t,\qquad t=\sum_i a_i\otimes b_i
$$

for dual bases. The model refers to this local tensor with its entire
open boundary. No canonical form or faithful one-site representation is
assumed. A nonunitary change of bond metric is a separate choice.

Say the crossing has **full marginals** when the partial traces on both
legs of both $P=TT^\dagger$ and $Q=T^\dagger T$ are invertible. This says
no one-leg input or output direction vanishes against every partner on
the other leg. The joint support can be proper. The projection in the
two-symbol example has full marginals.

**Recognition theorem.** For crossings with full marginals, perform the
following operations.

1. Require the local projection and slide identities below on $T$.
2. Compute the crossings with the two dual lines by the linear formulas
   below. Reject if any required reconstruction fails. This gives a
   specified operator $\widetilde T$ on spaces of dimensions
   $2\dim U,2\dim W$. Find the two positive matrices in the double
   reversal equations. Any solution gives the same answer.
3. Require the same local tests on this enlarged crossing, with the
   resulting Hilbert metrics. Require also that its open rectangle
   table have finite rank.

These conditions are necessary and sufficient. For a dimension bound
$k$, replace the last rank test by $\widetilde r(k+1,k+1)\le k$.
The least model has dimension $\widetilde r$. It is unique up to a unique
isomorphism respecting both representations. It is obtained as a
specified weak Hopf subquotient of every model after removing common
unused direct summands. All linear constructions and the finite rank
test use exact arithmetic. The positive solution tests ask for positive
definite matrices in linear spaces.

The distinction between a positive word and its reversed orientation
matters. A pair of dual lines is enough to see all necessary adjoints,
even when the antipode does not square to the identity. If positive
words already span both paired spaces of a model, one can use the
original table alone and the adjoint test given below.


### Local tests and their necessity

Require $T$ to be a partial isometry with full marginals. On $U_1,U_2,W$
require an orthogonal projection $E$ on $U_1\otimes U_2$ satisfying

$$
  T_{1W}P_{2W}=E_{12}T_{1W},\qquad
  Q_{1W}T_{2W}=T_{2W}E_{12}.
$$

Here and below, omitted legs carry identities. Compute the only candidate

$$
 E=(I\otimes\operatorname{Tr}_W Q)^{-1}
       \operatorname{Tr}_W(T_{2W}^\dagger Q_{1W} T_{2W})
$$

by multiplying the second identity on the left by $T_{2W}^\dagger$.
Require $E_{12}$ and $E_{23}$ to commute. Impose the same conditions
with the two axes exchanged, giving $F$ on $W_1\otimes W_2$. Taking
adjoints of the two slide equations shows $[E_{12},P_{1W}]=0$ and
$[E_{12},Q_{2W}]=0$, and likewise for $F$.

Here are the weak Hopf conventions. Write
$\Delta 1=\sum 1_{(1)}\otimes 1_{(2)}$ and use the target and source
maps

$$
 \Pi_t(x)=\sum\epsilon(1_{(1)}x)1_{(2)},\qquad
 \Pi_s(x)=\sum 1_{(1)}\epsilon(x1_{(2)}).
$$

Write $A_t,A_s$ for their ranges. These are $A^L,A^R$ respectively in
Böhm, Nill and Szlachányi [I](https://arxiv.org/abs/math/9805116).
The dual star formula gives
$t^*=(S_A\otimes1)t=(1\otimes S_B)t$.
The antipode identities give $tt^*t=t$ and

$$
 p=tt^*=(\Pi_t^A\otimes1)t=(1\otimes\Pi_t^B)t,
 \qquad q=t^*t=(\Pi_s^A\otimes1)t=(1\otimes\Pi_s^B)t .
$$

In particular the two leg spaces of $p$ are exactly $A_t,B_t$, and
similarly for $q$ and the source algebras. See I, (2.19a,b). Pairing
the third leg against $x\in A$, the two slides become I, (2.8a,b),

$$
 x_{(1)}\otimes\Pi_t(x_{(2)})=1_{(1)}x\otimes 1_{(2)},\qquad
 \Pi_s(x_{(1)})\otimes x_{(2)}=1_{(1)}\otimes x1_{(2)}.
$$

Thus in a model $E=(\phi\otimes\phi)\Delta_A1$ and
$F=(\psi\otimes\psi)\Delta_B1$. Neighboring projections commute by
the weak unit law. If each representation is faithful on both its
bases, the marginal conditions follow. A vector killed by a marginal
of a projection is killed by every slice on that leg, whose span here
contains the identity.


### Why full marginals suffice for visibility of the bases

This step removes a possible hidden hypothesis on the representations.
It applies within any model of a crossing with full marginals.

Let $e$ be the central support in $A_t$ of the restriction of $\phi$,
and $f$ the analogous projection in $B_t$ for $\psi$. First $e$ is
central even in $A$. To see this, decompose the unit object of
$\operatorname{Rep} A$ into simple summands $\mathbf1_i$. They are
indexed by minimal projections $e_i$ in $A_t\cap Z(A)$, by I,
Proposition 2.15 and Böhm and Szlachányi
[II](https://arxiv.org/abs/math/9906045), §3.4, Lemma 3.3 and (3.44).
On a supported tensor product the target algebra acts on the first
factor. Hence if $e_i U\ne0$, the projection $e$ acts as identity on
$(e_i U)\boxtimes(e_i U)^\vee$. Rigidity puts $\mathbf1_i$ inside
this product since its inclusion corresponds to the identity on the
nonzero object $e_iU$. The unit representation is faithful on the
target algebra, where it is the left regular action. Thus $e e_i=e_i$.
If $e_i U=0$ then $e e_i=0$ by definition of support. This proves
the assertion. The same argument works on the source algebra by
putting the dual first, and on the other axis.

The following short calculation matches the supports of the two axes.
On target bases put

$$
   j_A(a)(x)=\epsilon_A(ax),\qquad
   j_B(b)(y)=\epsilon_B(by).
$$

These are inverse algebra anti-isomorphisms. Indeed $j_A(a)$ belongs
to $B_t$ since $\epsilon_A(ax)=\epsilon_A(a\Pi_t x)$, and I, (2.21a)
gives $(j_A(a)b)(x)=b(ax)$. Also
$j_B j_A(a)=\sum\epsilon_A(a1_{(1)})1_{(2)}=a$ by commutation
of the bases. Interchanging the two axes gives the inverse identity.
In particular $j_A$ and $j_B$ match the central idempotents. Moreover

$$
  (e\otimes1)p=(1\otimes j_A(e))p
$$

by left $A_t$-linearity of $\Pi_t$ or by pairing both sides against
$x$. Because $e$ acts identically on $U$, the represented $P$ is
unchanged by $1\otimes\psi(j_A(e))$ on the left. Its full marginal on
$W$ forces this last one-leg matrix to be the identity. Thus
$f\le j_A(e)$. Interchanging the axes gives $e\le j_B(f)$, so equality
holds in both. Since $e$ is central in $A$, the two functionals
$x\mapsto\epsilon_A(ex)$ and $x\mapsto\epsilon_A(xe)$ agree. Thus
$f$ lies also in $B_s$, by I, Lemma 2.14. Likewise $e$ lies in $A_s$.

The same calculation on $q$, with
$j^s_A(a)(x)=\epsilon_A(xa)$ and right multiplication in place of
left multiplication, gives central projections on both source bases
belonging also to the target bases. On each axis the two support
projections now agree. Each lies in both bases and acts as identity,
so each dominates the other. These are hypercentral projections.

Consequently one can discard the common unused summands. For instance
$\Delta(e)=(e\otimes1)\Delta(1)=(1\otimes e)\Delta(1)$ and $S(e)=e$
by the base formulas. Thus $eA$ is a weak Hopf summand with unit $e$.
The dual summand is $fB$, since $(fb)(x)=b(ex)$. Restriction preserves
the crossing and leaves both representations faithful on both bases.


### Computing the crossings with dual lines

In view of the preceding step we may work on the common visible
summand. Every operation that follows is specified by $T$.

1. The leg spans of $E=\sum_i e_i\otimes f_i$ are the represented
   $A_s,A_t$. They must be unital subalgebras. Compute the counit
   separately on these spaces by
   $(\epsilon\otimes1)E=(1\otimes\epsilon)E=I$. Each restriction is
   unique since the legs span. The two spaces need not be represented
   faithfully as a *joint* sum. No identification on an accidental
   intersection of their images is required. Compute

$$
 S(x)=\sum_i\epsilon(e_i x) f_i\quad(x\in A_s),\qquad
 S(y)=\sum_i e_i\epsilon(y f_i)\quad(y\in A_t).
$$

These are $\Pi_t|_{A_s}$ and $\Pi_s|_{A_t}$, respectively, by I,
Lemma 2.9 and Theorem 2.10. Only products within a single base occur.

2. The algebraic dual representation on $U^\vee$ is
   $a\mapsto\phi(S_A a)^{\mathsf T}$. Put $X=(T^\dagger)^{t_U}$,
   with $t_U$ the partial transpose on $U$. This is the crossing
   on $U^\vee,W$. Apply the just computed base maps followed by
   transposition on the $U$-leg of $P,Q$ to get $P',Q'$, respectively.
   Require those legs to lie in the indicated base spaces. Solve

$$
 XY=P',\qquad YX=Q',\qquad Q'Y=Y=YP'.
$$

Any two solutions agree by inserting $X$ between them. In a model
the image of $t^*$ in the algebraic dual and original representations
is a solution. These are algebraic idempotents and need not be
orthogonal in the initial coordinates.

3. Put $D=Y^{t_U}$. It is the evaluation of
   $(S_A^2\otimes1)t=(1\otimes S_B^2)t$. The four diagonal blocks
   of $\widetilde T$ have the following values, indexed by the two
   choices of direction on each line.

| | $W$ | $W^\vee$ |
| --- | --- | --- |
| $U$ | $T$ | $(T^\dagger)^{t_W}$ |
| $U^\vee$ | $X$ | $D^{\mathsf T}$ |

4. Solve for positive definite $G_U,G_W$ in

$$
  (G_U\otimes I)T=D(G_U\otimes I),\qquad
  (I\otimes G_W)T=D(I\otimes G_W).
$$

Use $G_U^{\mathsf T},G_W^{\mathsf T}$ as Gram matrices on the dual
summands, with orthogonal direct sums. In a model use the images of the
positive implementers of $S^2$ from I, Proposition 4.9. These metrics
make the dual representations star representations, since
$S(a^*)=S^2(S(a)^*)$.

Any positive solutions work. For two solutions on one leg,
$R=G'G^{-1}$ commutes with both $D$ and $T^\dagger$ on that leg,
by the equations and their adjoints. The ratio of the two metrics
on that dual leg is $R^{\mathsf T}$. It commutes with both blocks
involving that dual leg. Its positive square root in the first metric
therefore gives an isometric identification commuting with the entire
enlarged crossing. The other leg is identical.

Thus any model supplies the prescribed enlarged tensor with all the
local properties required in the theorem. Its table factors through
the same paired spaces, giving the rank lower bound.


### From the local tests to a quantum groupoid

Write $R$ for the crossing being reconstructed. In the general algorithm
it is $\widetilde T$. Use $U,W,T,P,Q,E,F$ temporarily for its legs,
crossing and projections. At finite rank the perfect pairing of the
rectangle table gives two algebras $A,B$ with dual multiplications
and coproducts. Write $\phi_n,\psi_m$ for the evaluations as physical
and bond matrices at lengths $n,m$. They are algebra maps, jointly
separating on each axis. On the canonical tensor $t$ the evaluation is

$$
 T_{n,m}=\prod_{i=1}^n\prod_{j=1}^m T_{ij}.
$$

Products are written in increasing order. Factors on disjoint legs
commute, so either site-first or layer-first order gives the same
operator. The cut identity is
$(\phi_i\otimes\phi_j)\Delta_A=\phi_{i+j}$,
and likewise on $B$.

**Adjoints.** For a doubled crossing both evaluated algebras are closed
under taking Hilbert adjoints simultaneously at every length. Indeed
the linear anti-automorphism on block diagonal matrices

$$
 \theta_U(a\oplus b)=b^{\mathsf T}\oplus
                      (G_U a G_U^{-1})^{\mathsf T}
$$

takes the enlarged crossing to its Hilbert adjoint when applied on the
first leg. The exchanged formula holds on the second. This follows
blockwise from step 4 above. In the twice-dual block use that
$G_U\otimes G_W^{-1}$ is positive and commutes with the original
crossing, hence also with its adjoint. Applying $\theta_U$ to the
product on one physical line through any number of layers reverses the
product on this line. Other factors commute since they are on distinct
bond lines. Therefore the adjoint of a one-site row is the same linear
combination of one-site rows at every height. Products give the result
for all rows. The argument for columns is identical.

More generally one can use the following finite adjoint test on an
undoubled tensor. If the rank stabilizes at $n,m$, require the joint
images of $A$ through length $n+1$ and $B$ through height $m+1$ to be
closed under adjoints. This is necessary if positive words span both
spaces in a model. It suffices for the remainder of this proof.
The first $n$ evaluations already separate $A$. Thus the joint image
defines a star on $A$, and $(1\otimes\phi_1)\Delta_A$ respects it
because its composites with $\phi_i\otimes1$ for $1\le i\le n$ do.
Iteration gives the result at every length. Apply the same argument
on the other axis. Either way, finite-dimensional faithful joint
images make $A,B$ finite-dimensional $C^*$-algebras. The coproducts
preserve star by the cut identity and joint separation.

**Projections at the ends.** Put $D_n=E_{12}\cdots E_{n-1,n}$ and let
$C_m$ be the corresponding product of $F$'s. Both start at the identity
for length one. The local tests give

$$
 T_{n,m}T_{n,m}^\dagger=D_n C_m P_{1,1},\qquad
 T_{n,m}^\dagger T_{n,m}=D_n C_m Q_{n,m}^{\rm corner}.
$$

Here the last $Q$ refers to a single crossing. For one layer cancel the
last crossing against its adjoint and slide its $P$ across the preceding
crossing. The resulting $E$ commutes with all earlier sites. Induction
leaves $P$ at the first site. The reverse calculation leaves $Q$ at the
last site. Both products are commuting products of projections. In
particular $T_{n,1}$ has support inside $D_n$ on both sides. For two
neighboring layers the same slide now holds on the entire chain,

$$
 T_{n,1}(W_1)D_n P_{1,W_2}=F_{12}T_{n,1}(W_1),\qquad
 D_n Q_{n,W_1}T_{n,1}(W_2)=T_{n,1}(W_2)F_{12}.
$$

In the first identity move $P$ past disjoint crossings to site one.
In the second move $Q$ to the last site. This proves the rectangle
formulas by the same induction on layers.

**Weak unit and counit.** The unit of $A$ acts at length $n$ by $D_n$.
Indeed all columns are supported there. Conversely the partial trace
over $W$ of $T_{n,1}T_{n,1}^\dagger$ has full range there by the
invertible marginal of $P$. Its range lies in that of the represented
unit. Similarly the unit of $B$ acts as $C_m$. The one-line
representations are unital. The weak unit law follows by evaluating at
three positive lengths,

$$
 D_{i+j+k}=(D_{i+j}\otimes I_k)(I_i\otimes D_{j+k})
$$

in either order, where $I_l$ denotes the identity on $l$ lines. The
same law for $C$ gives the weak counit law on $A$ by duality. The
ordinary coalgebra counits are evaluation on the opposite units.


**Antipode.** The rectangle formulas make $t$ a partial isometry by
joint separation. Put $p=tt^*$ and $q=t^*t$. The one-site slides
propagate to

$$
  t_{13}p_{23}=(\Delta_A 1)_{12}t_{13},\qquad
  q_{13}t_{23}=t_{23}(\Delta_A 1)_{12}.
$$

For the first identity evaluate at lengths $i,j,m$. Remove $C_m$
against $T_{i,m}$ and commute $D_j$ through it. Move the remaining
corner $P_{i+1,1}$ past disjoint factors until it meets $T_{i,1}$.
The slide supplies exactly the missing $E_{i,i+1}$. The second identity
uses the last virtual leg with $Q_{i,m}^{\rm corner}$ and $T_{i+1,m}$.
The evaluations separate tensors.

The perfect pairing defines a unique linear $S$ by
$(S\otimes1)t=t^*$. Pair the third leg of the first equation against
$x\in A$, then apply the ordinary counit on the first leg. This gives
$x_{(1)}S(x_{(2)})=\epsilon(1_{(1)}x)1_{(2)}$. The second equation
with the counit on the second leg gives
$S(x_{(1)})x_{(2)}=1_{(1)}\epsilon(x1_{(2)})$. The identity $t^*tt^*=t^*$
gives $S(x_{(1)})x_{(2)}S(x_{(3)})=S(x)$. The defining equation for
$S$ also gives $b^*(x)=\overline{b(S(x)^*)}$, the required dual star.
This proves all weak Hopf axioms.

Finally every one-site slice, hence every evaluated product, preserves
the original direct summands of the enlarged crossing. Restricting the
two one-site representations recovers the original $T$. The constructed
model has the enlarged rank as dimension, which proves sufficiency
and optimality.

### Uniqueness and what happens to other models

Take any model with its unused central summands removed as above. Inside
$A$ let $A_0$ be the span of positive products of coefficient functionals
of $W$ and its algebraic dual. Define $B_0$ in $B$ in the same way
from $U$. Coefficients of a dual representation are exactly the
adjoints of the original coefficients with transposed labels. This uses
$b_{ij}^*(a)=\phi(S_A(a))_{ji}$ for $b_{ij}(a)=\phi(a)_{ij}$.
Thus the spaces are star closed. The matrix-coefficient coproduct
preserves them. The antipode preserves them since it exchanges
orientations up to $S^2$, which acts by an inner automorphism.

They also contain their original source and target algebras. For example
$(1\otimes\psi)t$ has its first-leg coefficients in $A_0$. Multiplying
by its adjoint in either order gives the images of $p,q$, whose first
legs span $A_t,A_s$ by faithfulness of $\psi$ on both bases. This
includes the unit. Thus $A_0,B_0$ are weak Hopf star subalgebras.

Restrict the original pairing to $A_0,B_0$. Its two kernels are precisely
the word relations in the enlarged table. They are ideals by duality with
the opposite coproduct, coideals by duality with the opposite product,
and stable under antipode and star by duality. They vanish under the
counits and the original representations. The two quotients are
therefore paired weak Hopf star algebras, of common dimension
$\widetilde r$. Their canonical tensor gives the original crossing by
pairing one-line coefficients. This also proves minimality directly.

In a minimizing model both orientations of the words span each side
and the pairing on these spans is perfect. Matching words gives the
unique isomorphism. It preserves products and coproducts by
concatenation and cutting, star by the fixed dual labels, and hence the
antipode by uniqueness. This is an isomorphism preserving the marked
representations. The assertion gives no identification of ambient
categories larger than these subquotients.


### Degenerate legs and invisible sectors

For any crossing, including one without full marginals, existence of a
model of dimension at most $k$ is equivalent to existence of an
orthogonal direct-sum extension of the two legs to dimensions at most
$2(\dim U+k),2(\dim W+k)$ that passes the local tests, the finite
adjoint test, and the rank test with bound $k$. Require every crossing
to preserve the indicated summands and the original crossing to equal
$T$. Necessity follows by adjoining the unit representations on both
axes, which are faithful on the bases, and then both duals. The enlarged
positive coefficient spans in the original model are closed under star,
so the joint adjoint tests hold by evaluating their products. For
sufficiency reconstruct and restrict. This is a bounded existence test
with additional unknown matrices. It does not assert uniqueness on
unseen sectors.

**A reason to add the reversed line.** Take
$T=\operatorname{diag}(E_{11},E_{22},E_{12})$ with three physical
labels and two bond values. Every nonzero path gives one of the same
three matrix units. At any height it gives its tensor power. The
positive rank is three. A star algebra containing the given matrices
already contains $E_{21}$. The least weak Hopf model has dimension
four, attained by the pair groupoid with $B=M_2$,
$\delta E_{ij}=E_{ij}\otimes E_{ij}$, $\epsilon(E_{ij})=1$ and
$S(E_{ij})=E_{ji}$. The crossing has full marginals. Thus even with no
one-leg null direction a forward rank alone can undercount the least
reversible model.


## Verification

The ten Lean modules live in
[`TNLean/MPS/Operator/Boundary`](../../TNLean/MPS/Operator/Boundary).
Run these from the repository root with the pinned toolchain and
dependencies. The five targets import the other five modules.

```bash
scripts/lake_build_locked.sh -- lake build \
  TNLean.MPS.Operator.Boundary.BoundaryResiduals \
  TNLean.MPS.Operator.Boundary.RectangleIntervention \
  TNLean.MPS.Operator.Boundary.DoublePeriod \
  TNLean.MPS.Operator.Boundary.TwistOrder \
  TNLean.MPS.Operator.Boundary.ExchangeReduction
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
python3 docs/new-results/check-open-rectangles.py
```

The diagnostic uses SymPy (tested with 1.14). It is an exact check on
examples. It is independent of the general proofs.

In the namespace `MPOTensor.Rectangle` the principal declarations are

| File | Lean-checked content |
| --- | --- |
| `RectangleRank` | `rank_eq_succ_iff`, `finite_and_finrank_imageSpace`, `finite_imageSpace_iff` for actual stacked tensor words |
| `RectangleCoproduct` | `exists_realization_iff`, `existsUnique_stackCoproduct`, `ReadsBoundaries.existsUnique_quotient`, `quotient_mul`, `quotient_comul` |
| `RectangleIntervention` | `IsStackCoproduct.inserted_mem_range_iff` and `IsStackCoproduct.all_insertions_iff` for any fixed positive length and a two-sided stack unit |
| `RectangleAction` | `IsStackCoproduct.exists_minimal_action`, `IsWordAction.coassoc`, `IsWordAction.exists_quotient`, `IsWordAction.intertwines` |
| `BoundaryResiduals` | `map_response_eq_cutSpace`, `exists_equiv_cutSpace`, `readsContexts_iff`, `exists_segmentAction`, `ReadsContexts.existsUnique_quotient`, `ReadsContexts.finrank_le` |
| `RectangleBialgebra` | `Unital.modelBialgebra`, `Unital.comul_word`, `Unital.readout_letter` |
| `ExchangeReduction` | `Exchange.regular`, `Exchange.exists_exchange_iff`, `Exchange.regular_of_minimal`, `Exchange.jordan_not_regular` |

`BoundaryPairing` proves the underlying linear extension and tensor
separation statements in `MPOTensor`. The [period note](two-steps-to-the-ribbon-twist.md)
details the conditional results in the two remaining files.
The general weak Hopf recognition appendix, the interpretation of
supported junctions and independent cuts, the gap reduction and the
literature comparison are paper arguments. They are not Lean theorems
in this change.
