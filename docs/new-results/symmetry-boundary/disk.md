# A disk and its energy window

Write $\mathcal C$ for a finite unitary fusion category, $\bar a$ for the
dual of $a$, and $d_a$ for its positive spherical dimension. Work in
blocked units with $X$ containing each simple at least once. The input
sector is

$$
    \mathcal H_Q(L)=\mathrm{Hom}_{\mathcal C}(Q,X^{\otimes L})
       \simeq \mathrm{Hom}_{\mathcal C}
       (\mathbf1,X^{\otimes L}\otimes\bar Q)
$$

with $Q\ne0$ fixed. Equip the first space with the inner product
$\mathrm{tr}_Q(f^*g)$. Bending by the standard coevaluation is unitary
for that choice. The [interval construction](intervals.md) gives these
spaces for open endpoints and for central sectors. A cyclic seam requires
a specified half-braiding on $Q$. The term *cap* below means the extra
leg $\bar Q$.

## The claim

Let $H_L=\sum_t h_t$. Each term is self-adjoint and acts by a morphism
on an arc $I_t$ of at most $R$ active sites. Its action across a seam
uses the specified half-braiding. Allow the marked arc algebra at the
cap as well, counting its terms against a neighboring end site. Use
**morphism norms** before restricting to the chosen total sector. Assume

$$
    \sup_i \sum_{t:\,i\in I_t}\|h_t\|\le J .
$$

Scalar constants can be restored at the end. For all sufficiently large
$L$ there is a local Hamiltonian on a rectangular Levin–Wen disk and an
isometry $V$ onto its constraint space such that

* $V$ intertwines each term with an operator of bounded support, with
  range depending on $R$ and the blocking, independent of $L$.
* On a proper boundary arc the algebra acting on the constraint space is
  the represented endomorphism algebra of its exterior legs. Both the
  lift and the converse preserve the boundary location. Unmarked arcs
  give exactly the symmetric interval action. A marked arc also permits
  action on the cap.
* If $E_1$ is the least energy of $H_L$, all eigenspaces of the ambient
  Hamiltonian through $E_1+W$, $W\ge0$, equal $V$ applied to the original
  eigenspaces for any penalty strength $\Delta>16J+W$.

The construction also works as a folded chain of finite-dimensional
spins with no plaquettes. That version is used for the
[thermodynamic argument](spectrum.md). The two-dimensional version uses
the usual bulk of the string-net model with center $Z(\mathcal C)$.
The bulk admits a gapped boundary. For this separate choice of
boundary condition omit the marked caps and ancillary spaces and pin
every external leg to the unit. This leaves one state on the disk,
with gap at least the penalty strength for the commuting projection
Hamiltonian alone.

## The local action

Use the square-lattice realization of Jones, Naaijkens, Penneys and
Wallick [§4, in particular Definition 4.3 and Lemma 4.5](https://arxiv.org/abs/2307.12552).
Each vertex carries the direct sum of the four-leg intertwiner spaces.
The constraints match internal edge labels and project each plaquette
onto vacuum flux. They commute. On matched configurations the evaluation
of a rectangle with $p$ plaquettes, multiplied by
$(\sum d_a^2)^{-p/2}$, maps its joint ground space unitarily to the disk
skein space. We use the standard convention of bending incoming
exterior legs to outgoing duals and ordering them around the disk. This
accounts for the reversed order on the bottom and left edges in their
Definition 4.6.

Each external leg initially ranges over $Y=\bigoplus_a a$. To put any
fixed object $T=\bigoplus_a \mathbb C^{m_a}\otimes a$ there, attach an
ancilla of dimension $\max_a m_a$ and pin the pair consisting of label
$a$ and ancilla index to the allowed values $1,\ldots,m_a$. The pin
commutes with the internal constraints, since plaquette moves leave
external labels unchanged. This avoids a multiplicity restriction,
including when $\mathcal C=\mathrm{Vec}$. Put one active leg at each
of $L$ consecutive perimeter vertices, then the cap. A spare vertex
can adjust the parity of the perimeter. Pin every unused leg to the
unit. Choose both side lengths larger than $2R+6$. For large $L$ these
choices are possible since the number of perimeter vertices is
$2m+2n-4$ for an $m$ by $n$ rectangle. The evaluation just described
identifies the legal space with $\mathcal H_Q(L)$.

Here is the gluing argument for arcs, including corners. A proper
consecutive set of perimeter vertices induces a path. On that path
enforce only the matches between its own vertices. For each fixed
choice of remaining legs, including all the stubs facing the interior,
tree evaluation identifies this matched space with the morphisms out
of the unit to the ordered remaining legs. To see this, glue one edge
at a time. Semisimplicity gives the direct sum over the shared simple
$x$ by insertion of a resolution of the identity. Distinct summands
are orthogonal. For equal labels the contraction of the two inner
products divides the product of the two categorical traces by $d_x$,
by the scalar endomorphism rule on $x$. This is precisely the pair of
factors $d_x^{-1/2}$ in the vertex inner products. Thus tree evaluation
is unitary in the weighted skein norm of equation (4.4) of that paper.

Convert the weighted exterior norm to the ordinary one by multiplying
each label component by $\prod_i d_{a_i}^{-1/4}$. Apply a morphism on
the selected exterior legs, tensoring identities on all stubs, and
undo the conversion and the tree map. Equivalently, the exterior
coefficient from $a$ to $b$ acquires the factor
$(\prod_i d_{b_i}/\prod_i d_{a_i})^{1/4}$. Extend by zero on rejected
local pins and mismatched internal path edges. Call this operator
$\Gamma(f)$. It is supported on the path, respects adjoints and has
norm at most $\|f\|$. Bending or changing the root is unitary by
sphericality. This argument uses paths of vertices, so both exterior
legs of a corner belong to the same site.

On the matched space, gluing this tree into the whole diagram before
evaluation is exactly the same contraction as acting on the exterior
after evaluation. This follows by expansion in the same resolution of
each shared simple. In particular all stubs keep their old labels.
Taking adjoints gives the reverse intertwiner. Writing normalized
evaluation as $U$, the code projection is $U^*U$. Thus $\Gamma(f)$ reduces the code and acts there by $f$.
For a straight side this is also the content of Lemma 4.7 of the
cited paper. Moving the cap through a bounded prefix, acting across
the old cut and moving it back costs only that prefix and the cap.
The lift of a morphism on the larger marked arc need not be transparent
to that seam.

**Converse.** Let $U$ be the tensor product of the exterior objects on
an arc of whole vertices and $V'$ the complementary product. On the disk,

$$
 \mathrm{Hom}(\mathbf1,U V') \simeq
   \bigoplus_a \mathrm{Hom}(a,U)\otimes\mathrm{Hom}(\bar a,V').
$$

The two represented endomorphism algebras are mutual commutants, by
ordinary matrix algebra on these summands. Missing summands are omitted.
A physical operator disjoint from the complementary perimeter vertices
commutes with their path lifts. Those lifts reduce the code, so after
compression it commutes with the full represented algebra on $V'$.
It therefore acts by an endomorphism on $U$. For a fixed unmarked
interval sufficiently far from the cap in a long chain, every summand
needed for faithfulness occurs on the other side. Tensoring with identities
describes inclusions of intervals. The converse concerns the disk code.
The thin folded chain uses overlapping upper and lower vertex supports
and is used only for the forward simulation.

## Protecting a window

Write $Q_i$ for the local violation projections, with legal space their
common kernel. For a raw lift $\Gamma(h_t)$ let $p_t$ be the product
of $1-Q_i$ over all constraints touching its support. Use

$$
 K_t=p_t\,\Gamma(h_t)\,p_t,\qquad
 \widetilde H=\sum_t K_t+\Delta\sum_i Q_i .
$$

Each $K_t$ commutes with every $Q_i$. A touching violation annihilates
both sides of $K_t$, and a disjoint constraint commutes with all its
factors. The sandwich preserves both the code action and the norm bound.
No two $K_t$ need commute. The extra collar has constant width.

Take a unit vector in a simultaneous sector with $b\ge1$ violations.
Mark sites $1,L$ and the active sites at vertices touched by violations.
There are at most four active sites per violated constraint. In the
folded version mark one site adjacent to each turn. Every arc crossing
a turn contains that site. In either
geometry there are at most $4+4b\le8b$ marked sites. Discard every term
whose specified arc meets a mark. Their total norm is at most $8Jb$.
For the retained terms each $p_t$ acts as identity on the vector. On a
remaining arc the matched path construction represents the whole arc
algebra, since all its interior matches and external pins hold. The
retained energy on this arc is bounded below by the minimum of its
sum of terms in the full arc algebra. This argument bounds each arc
separately and requires no independence of the reduced states.

All those minima are simultaneously attainable on the legal disk.
Choose for each arc a simple label $a$ and an isometry from $a$ into
the arc object attaining the minimum. Fill all but one discarded site
with the unit. The spare site can join the two remaining products
$U,V'$ to any chosen simple $q$ of $Q$. Indeed
$\bar U\otimes q\otimes\overline{V'}$ is nonzero. Choose a simple
summand. It also occurs in $X$.
Rigidity gives $\mathrm{Hom}(q,U X V')\ne0$. Composing with the chosen
isometries and normalizing gives a legal trial vector. This includes
the case of no retained terms.

Thus the retained energy cannot fall below $E_1-8Jb$, since restoring
the omitted terms on the legal trial vector costs at most $8Jb$.
Restoring them on the defective vector costs another $8Jb$ in the
opposite direction. Its energy including penalties is at least

$$
                 E_1+(\Delta-16J)b .
$$

This proves the assertion by simultaneous decomposition with the
violation projections. In particular there is no volume factor in the
penalty. The proof uses no frustration-free assumption.

On the legal space the entire spectrum agrees. Only inside the indicated
window does this identify **all** ambient eigenvectors. In that window
one obtains the same matrix elements of corresponding observables,
including insertions of spectral projections. Compression to a low-energy
window generally fails to preserve products. The algebra statement above
is on the full code. Arbitrary charged operators, unrestricted high-energy
syndromes and an equivalence of the two full ambient Hilbert spaces are
outside the assertion.

## Folding into one dimension

Arrange the $L$ sites and the cap on a circle. Insert one unit next
to the cap if needed to make the count $2m$ even. Fold at two opposite
bonds away from the cap. Starting at the first fold, the order is
$U_1\cdots U_m V_m\cdots V_1$. This choice of where to start reading
the circle is just spherical rotation of a morphism out of the unit.
It moves no charge through the marked seam.
A column carries the direct sum over its two horizontal
labels $p,q$ of $\mathrm{Hom}(p,U_i q V_i)$. Matching adjacent labels
and pinning the two outer labels to $\mathbf1$ gives precisely

$$
 \bigoplus_{p_0=p_m=\mathbf1,\ p_1,\ldots,p_{m-1}}
 \bigotimes_{i=1}^m\mathrm{Hom}(p_{i-1},U_i p_i V_i)
 \simeq\mathrm{Hom}(\mathbf1,U_1\cdots U_m V_m\cdots V_1).
$$

The isometry is composition in the fusion tree, using the ordinary
isometry bases on simple input labels. Bulk columns have
$U_i=V_i=X$. A term on either row acts by composition on its consecutive
columns with both horizontal endpoints fixed. A term through a turn
uses a bounded prefix or suffix of columns, where the outer horizontal
label is pinned to the unit. For the first turn use spherical rotation
to make its exterior arc consecutive. These are the same tree
operations as before. They act by zero on mismatches in the chosen
columns. The proof of the window bound applies with the two extra
marks described above.

All column dimensions are uniformly bounded. If a common dimension
is wanted, embed each column into a fixed spin and add onsite pins.
Match tests on adjacent columns can be made conditional on their
onsite pins, with all violation projectors diagonal in the label
decomposition. Such a defect still touches at most four sites.

For a prescribed observation point receding from the cap, both folds
can be kept far from it. In fact put $s=\lfloor m/16\rfloor$. Among
the $m$ pairs of opposite bonds, exclude folds within $s$ of either
the cap or the observation point. Also exclude pairs reflecting the
observation point within $s$ of the cap on the other row. Each test
removes at most $2s+2$ pairs. For the reflection test, moving the
fold one step moves the reflected point two steps around the circle.
Some pair therefore remains for large $m$. Call the observed row the
upper row. In a growing run around the origin both rows now have
only $X$ legs. The cap and optional unit take up at most two
consecutive columns, so interaction ranges stay bounded.
