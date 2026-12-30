# Exact PEPS gluing and the optimal angle with one exterior fixed

The intersection problem is local. Consider three disjoint regions with
no bond directly joining the first to the third. When is the physical
space of the union exactly the intersection of the two pair spaces, each
extended by the identity on the missing sites?

[Pérez-García, Verstraete, Cirac and Wolf, Lemma 2(2)](https://arxiv.org/abs/0707.2260)
give a sufficient condition using injectivity of the middle and one
outer tensor. Middle injectivity alone suffices. More generally there
is a necessary and sufficient **linear** test if the right tensor is
fixed and the left tensor can be arbitrary, including singular. The
quantifier matters. Failure witnesses some left tensor, which need
not be the left tensor of interest.

Intersection results for
[$G$-injective PEPS, Theorem 5.4](https://arxiv.org/abs/1001.3807)
and [MPO-injective PEPS](https://arxiv.org/abs/1409.2150)
exploit structure shared by the tensors. Our test allows completely
unconstrained left attachments and need not hold in either class.
The [one-boundary angle test](peps-one-boundary.md) suffices for
exact gluing and also bounds the physical angle. The linear test here
addresses equality of spaces. At fixed right data it implies some
strictly subunit bound uniform in the left attachment. The next
optimization gives the best such bound. It may deteriorate as the
right data vary.

## The linear test

Write $M:L\otimes E\otimes R\to H$ for the middle tensor. Its exposed
leg is $E$. Fix the right tensor with physical space $F$, and let
$Z\subseteq R\otimes F$ be the span of its right-hand amplitudes with
the external virtual index free. Set
$$
 W=E\otimes R\otimes F,\qquad Y=E\otimes Z,\qquad
 K=\ker(M\otimes I_F)\subseteq L\otimes W.
$$
The left tensor gives any subspace $X\subseteq B\otimes L$ with
arbitrary finite physical space $B$. Under $I_B\otimes M\otimes I_F$
let $U,V,D$ be the images of $X\otimes W$, $B\otimes L\otimes Y$
and $X\otimes Y$ respectively.

**Theorem.** The following three tests are equivalent.

1. $D=U\cap V$ for all left attachments.
2. $D=U\cap V$ for one left tensor built as follows. Let
   $\pi:W\to W/Y$ be the quotient map. Choose a basis $(k_p)$ of $K$,
   view each $k_p$ as rows $k_p(l)\in W$ indexed by a basis of $L$,
   and take $A_{jpl}=[\pi k_p(l)]_j$ in any quotient coordinates.
3. There is a linear map $T:W\to W$ solving
   $$
     T W\subseteq Y,\qquad T|_Y=I,\qquad (I_L\otimes T)K\subseteq K. \tag{1}
   $$

Conditions (1) are affine-linear. The projection equation $T^2=T$ is
automatic. With a splitting $W=Y\oplus Y'$ the only unknown is a map
$Y'\to Y$ with $(\dim Y)\operatorname{codim} Y$ scalar parameters.
An orthogonal projection can be too restrictive.

**Proof.** The first test includes the second. For the second, take
a section $s:W/Y\to W$. With the specified probe, $s\pi k_p$ and
$s\pi k_p-k_p$ give left and right lifts of the same vector, indexed
by $p$. A joint lift has rows $D'\pi k_p$ for a single linear map
$D':W/Y\to Y$. Its difference with the right lift gives
$(I_L\otimes T)k_p\in K$ with $T=I-s\pi+D'\pi$. This solves (1).

Conversely, the two lifts of a common image differ by a vector in
$B\otimes K$. Apply $T$ in each row. The right lift stays unchanged,
the difference stays in $B\otimes K$, and the left lift is now in
$X\otimes Y$. This proves the first test. In particular when $M$ is
injective, $K=0$ and any projection onto $Y$ works.

## The exact angle test

Set $P=M\otimes I_F$. Let $y=\dim Y$, $q=\dim(W/Y)$, and
$\delta=\|P_UP_V-P_D\|$, with orthogonal physical projections.
The definition retains the specified joint image $D$. An extra common
vector orthogonal to $D$ forces $\delta=1$.

**Theorem.** Fix $0\le\varepsilon<1$. The following are equivalent.

1. Every left attachment has $\delta\le\varepsilon$.
2. Every left tensor with $q$ external labels and physical dimension
   $$
        h=\min\{q\dim L,\lfloor\sqrt{2yq+1}\rfloor\}
   $$
   has $\delta\le\varepsilon$.
3. There is **one** linear $T:W\to Y$, fixing $Y$ pointwise, with
   $$
       (1-\varepsilon^2)\|P (I_L\otimes(I-T))x\|^2\le\|Px\|^2
       \qquad(x\in L\otimes W). \tag{3}
   $$

This is exact for the fixed right tensor, with no condition number
and no injectivity assumption. The earlier factorization criterion
controlled every choice of *both* exterior tensors. Here one may use
the actual right image and optimize. There is no assertion that all
left attachments are realized in a given lattice model.

For implementation choose coordinates on $Y$ and a complement in $W$.
There are $yq$ free complex entries in $T$. Put $G=P^*P$,
$N=I_L\otimes(I-T)$. For fixed $\varepsilon$ the Schur complement
form of (3) is
$$
   \begin{pmatrix}
      G & \sqrt{1-\varepsilon^2}\,N^*P^*\\
      \sqrt{1-\varepsilon^2}\,PN & I
   \end{pmatrix}\succeq0 .
$$
The bottom block is invertible even for singular $G$. One can replace
$P$ by any factor of $G$. Feasibility forces (1). Conversely a solution
of (1) makes $Px\mapsto PNx$ well-defined on the range of $P$,
hence bounded in finite dimension. This proves the qualitative
equivalence with the existence of some $\varepsilon<1$.
One may first solve (1), then minimize the operator norm of this
induced map on the resulting affine family. In particular, if $c$ is
the least norm and (1) is feasible, the worst defect equals
$\sqrt{1-1/\max(1,c)^2}$. The minimum exists since the attainable
maps form a closed affine subspace. This reasoning needs no inverse
of $G$ on the full boundary.

### Why the common correction is necessary

Write $r=1-\varepsilon^2$. The physical inequality is equivalent to
$$
    \forall x\in U\quad\exists z\in D\quad\forall v\in V,\qquad
        r\|x-z\|^2\le\|x-v\|^2. \tag{4}
$$
For necessity take $z=P_Dx$ and use Pythagoras. For sufficiency
minimize over $v$, giving $\|P_V(x-z)\|\le\varepsilon\|x-z\|$.
If $x\perp D$, then $P_Vx\perp D$, so subtracting $\|z\|^2$ on
both sides after squaring suffices. A solution of (3) gives (4)
by acting with $T$ on each row of a left lift, since it fixes
every right lift.

Conversely let $Q=W/Y$ and fix a linear section $s:Q\to W$. Take
any stack $(u_i)_{i=1}^h$ in $L\otimes Q$. Use its entries
$[u_i(l)]_j$ for the left tensor. Left lifts include the stack
$(su_i)$, omitting identities on $L$. Joint lifts are precisely
$(Fu_i)$ with one common map $F:Q\to Y$. Minimizing (4) over all
right lifts gives
$$
   \exists F\quad r\sum_i\|P(s-F)u_i\|^2
      \le\sum_i\|(I-P_{P(L\otimes Y)})Ps u_i\|^2. \tag{5}
$$
Here $P_{P(L\otimes Y)}$ is the orthogonal projection onto
$P(L\otimes Y)$. One common $F$ works pointwise by the next lemma.
Now set $T=I-(s-F)\pi$ and substitute $u=\pi x$ in (5).
The complementary projection on the right annihilates $P(x-s\pi x)$,
so the right side is at most $\|Px\|^2$.

### Compression lemma

For linear maps $R,H:D_0\to H_0$ with $H_0$ Hilbert, replace
$P(s-F)$ and the comparator on the right of (5) by $R+B_a$ and $H$.
The family $a\mapsto B_a$ is linear in $p$ complex parameters.
Testing stacks of length $\min(\dim D_0,\lfloor\sqrt{2p+1}\rfloor)$
suffices for one common $a$ on all inputs.

* **Input dimension.** The Gram matrix of the stacked coordinate
  rows determines both sums at every parameter. A square root
  compresses the stack to $\dim D_0$ rows.
* **Parameter dimension.** For $m$ rows choose a least-squares
  minimizer $a$ and write $S=R+B_a$. Preserve the complex normal
  equations $\sum_i\langle S u_i,B_v u_i\rangle=0$ for a basis
  of parameters $v$. Also preserve the real number
  $\sum_i(r\|S u_i\|^2-\|Hu_i\|^2)$. Under mixing the rows with a
  matrix $C$ these values are real-linear in $C^*C$. If $m^2>2p+1$,
  a nonzero Hermitian direction $J$ preserves them. With $\lambda$
  an eigenvalue of maximal modulus take $C^*C=I-J/\lambda$.
  This is positive semidefinite and singular. Fewer rows suffice
  and the normal equations still certify the minimizer. Iterate
  and pad by zeros.
* **Simultaneous choice.** For finitely many inputs the attainable
  tuples of residual vectors form a closed affine space. The set of
  coordinatewise upper bounds on their squared norms is closed by
  bounded subsequences and convex by convexity of the squared norm.
  If the coordinatewise target lies outside, strict separation gives
  nonnegative weights that contradict the stack test after scaling
  each input by the square root of its weight. Include a basis of
  $D_0$ in each list to bound the residual maps in one compact set.
  Finite intersection now gives a single admissible map.

The ingredients have classical counterparts. See
[Grover, Theorem 1](https://arxiv.org/abs/1705.07288) for matrix
approximation in operator norm via density matrices, and
[Huang and Palomar](https://doi.org/10.1109/TSP.2009.2031732)
for Hermitian rank reduction in semidefinite programs. The reduction
here keeps one *optimal difference* and all the normal equations.
This permits singular comparators without a positive regularizer.
The PEPS step is the realization of arbitrary stacks by actual left
attachments, with the quantifiers in (5).

### Sharpness of the parameter bound

Here is an analytic construction outside Lean. Fix positive $y,q$,
$d=\lfloor\sqrt{2yq+1}\rfloor\ge2$, $\dim L\ge qd$, and take
$E=F=\mathbb C$, $R=Y\oplus Q$ with dimensions $y,q$. Even an
**injective** $M$ can require left physical dimension $d$.

Choose $yq$ traceless $d$-by-$d$ matrices $S_{aj}$ whose expectation
values determine a Hermitian matrix up to a scalar. Use $E_{ik}$
for all $i<k$, then pair the $d-1$ diagonal differences
$D_i=E_{ii}-E_{dd}$ as $D_1+\mathrm iD_2,D_3+\mathrm iD_4,\ldots$,
padding by zeros. These require exactly $\lceil(d^2-1)/2\rceil$
slots. Vanishing expectations kill all off-diagonal entries and
make all diagonal entries equal. There is no common nonzero kernel
vector since its rank-one projector would be scalar.

Use $q$ mutually orthogonal copies of $\mathbb C^d$ in $L$ and form
$$
   Jv=q^{-1/2}\sum_j |j,v\rangle\otimes|j\rangle_Q,\qquad
   Av=\sum_{a,j}|j,S_{aj}v\rangle\otimes|a\rangle_Y .
$$
Then $J$ is isometric and $A$ injective. With $\Pi$ the projection
onto $\ker A^*$ put
$$
   M(w,z)=(A^*w+J^* z,\ \Pi w,\ z),\qquad
   (w,z)\in(L\otimes Y)\oplus(L\otimes Q).
$$
This map is injective. The right image consists of the first two
summands with last coordinate zero.

Suppressing the physical spectator $B$, fix a left subspace
$X\subset B\otimes L$. Vectors of $U$ modulo $D$ have representatives
$(J^*z,0,z)$ for $z\in X\otimes Q$. Orthogonalize by subtracting
the projection onto $D$. For $\|z\|=1$ the squared cosine is
$\|b\|^2/(1+\|b\|^2)$ where $b=(I-P_D)(J^*z,0,0)$.
Consequently $\delta\le 1/\sqrt2$. Equality requires
$z=(I_B\otimes J)v$ for a unit $v\in B\otimes\mathbb C^d$ and
$(v,0,0)\perp D$. In particular each $Q$ component of $z$ is
in $X$. Tensoring these components with each basis vector of $Y$
forces
$$
       \operatorname{Tr}(\rho S_{aj})=0,\qquad
       \rho=\operatorname{Tr}_B |v\rangle\langle v| .
$$
Thus $\rho=I/d$ and $\dim B\ge d$. Conversely take a maximally
entangled $v$ and let $X$ be the span of the $q$ components of $z$.
The equations give all the required orthogonalities. For any smaller
fixed $\dim B$ the bound is uniformly strict by compactness of the
finite union of Grassmannians. The joint image has constant dimension
on each because $M$ is injective. This establishes sharpness for
the indicated family. For example $y=3,q=4,\dim L=20$ takes the
guaranteed test height from $80$ to $5$, and $4$ cannot suffice.

## Consequences for actual PEPS

The separation condition ensures that the three images are precisely
the physical open spaces, including an unrestricted spectator for
sites outside the union. For strips, the test uses only the internal
layer and the next layer. When attaching a longer prefix on the left,
the right tensor and the splitting of the middle bonds are unchanged.
Solving (1) on consecutive triples therefore identifies the entire
open space, without any error estimate.

For the [bounded-rectangle gap test](peps-open-patches.md), suppose the
$1\times 2$ overlaps in the shortest column tests are injective. Each
full internal column is their union, hence injective for positive bond
dimensions by the [overlap union lemma](https://arxiv.org/abs/1804.04964).
It passes (1). The row tests already give exact gluing within each pair
of columns. Thus the common kernel is the open space of the union.
For a nonzero closed PEPS on the full graph the ground state is unique
up to scale. The gap bound is unchanged. No injectivity of the first
or last column is required. This extra hypothesis rules out the copy
tensor counterexample in the bounded-rectangle note.

## Classification when both attachments may vary

Assume now that $Y$ in the first section need only be a right
attachment, and the middle tensor has **no exposed bond** ($\dim E=1$).
This includes internal strips extending between the two physical edges
of a rectangle. Put $K_0=\ker M\subseteq L\otimes R$ before adjoining
spectators. For each $f\in L$ define the right fibre
$$
  U_f=\{v\in R:f\otimes v\in K_0\}.
$$

**Theorem.** Every pair of exterior tensors, with arbitrary finite
physical dimensions and external labels, glues exactly if and only if

* $K_0$ is spanned by the product vectors it contains, and
* any two fibres $U_f,U_g$ are comparable by inclusion.

It suffices to test each right hyperplane with a one-dimensional
physical spectator, paired with the single left tensor in the previous
theorem. For a nontrivial exposed space the two conditions, applied on
$L\otimes(E\otimes R)$, still suffice. Necessity in that setting is not
asserted. In fact only subspaces of the form $E\otimes Z$ are tested.

This is the finite-dimensional **nest bimodule** class. For background
see [Davidson and Levene, Proposition 2.3](https://arxiv.org/abs/math/0509182),
on reflexivity and totally ordered operator images. In finite dimension
there are only finitely many distinct fibres in a chain. Grouping the
products by these fibres writes the space as a sum of rectangles with
nested right factors. Taking the span of the left factors corresponding
to each right factor or a larger one gives a reverse chain on the left.
In bases adapted to the two chains the allowed matrix entries form
nested rows. Conversely a space with that form has both properties.
The correspondence with standard operator-algebra terminology is
explanatory. The gluing proof uses elementary linear algebra.

**Proof.** For the right hyperplane $\ker\phi$, (1) gives a projection
with complement $v\phi$, $\phi(v)=1$. Thus for each nonzero $\phi$
some rank-one idempotent $v\phi$ preserves the kernel on the right.

Two incomparable fibres admit functionals $\phi,\psi$ with $\phi$
nonzero on the first but killing the second and $\psi$ doing the
reverse. Apply the rank-one assertion to $\phi+\psi$. Its image vector
must belong to both fibres, contradicting $(\phi+\psi)(v)=1$.

To construct a projection onto an arbitrary subspace $Y$, start with
$T=I$ and maintain $T|_Y=I$. Whenever the range exceeds $Y$, choose
$\phi$ killing $Y$ with $\psi=\phi T\ne0$. Replace $T$ by
$T(I-v\psi)$ with $\psi(v)=1$ as above. The image dimension drops.
Each update subtracts a product vector in $K_0$ from the image of any
kernel vector. Taking $Y=0$ proves generation by products.

For the converse choose the smallest fibre on which $\phi$ is
nonzero. A vector $v$ in it with $\phi(v)=1$ works on all product
generators at once. This gives the rank-one assertion, hence the
projection construction. Adding any right spectator takes each fibre
to its tensor product with that spectator and preserves product
generation. Equation (1) now handles all attachments.

### A finite test

There is no need to scan a continuum of hyperplanes. At nonzero $K_0$
solve for a single $v$ in
$$
 (I_L\otimes v\phi) K_0\subseteq K_0\qquad(\phi\in R^*). \tag{2}
$$
These are homogeneous linear equations. Use bases of the kernel,
its annihilator and the right dual. Failure to find a nonzero $v$
rejects the kernel. Otherwise take **any** nonzero solution and any
$\psi$ with $\psi(v)=1$. Intersect the kernel with $L\otimes\ker\psi$
and repeat. Zero is accepting. At most $\dim R$ reductions are needed.

Indeed, the smallest nonzero fibre of a nonzero nest supplies a
solution. Any solution belongs to every nonzero fibre. Projecting
by $I-v\psi$ retains generation in both directions since each
subtracted vector is a product in $K_0$. For $f\ne0$ each nonzero
fibre loses the same line of $v$ and previously zero fibres stay zero.
This preserves comparability in both directions. Each step strictly
reduces the right support dimension since $v$ was in the right support.

### Examples and the angle limitation

* The line $\mathbb C|00\rangle$ passes. It is generated by a product
  and has nested fibres.
* The span of $|00\rangle,|11\rangle$ is product generated, but the two
  nonzero coordinate fibres are incomparable. The right hyperplane
  with normal $(1,1)$ exposes an extra intersection vector.
* The line $\mathbb C(|00\rangle+|11\rangle)$ has zero fibre for every
  nonzero left factor. Its fibres are nested but it fails generation.

Even when every attachment glues, angles can approach the obstruction
value one. Take $M$ to discard the $00$ coordinate and keep the other
three, and both attachments to be the line of $(1,t)$ for $t>0$.
The two planes in coordinates $01,10,11$ have normals $(-t,0,1)$ and
$(0,-t,1)$. Their projection defect is $1/(1+t^2)$. The limiting
angle example is a direct calculation outside Lean.

## Verification

In namespace `TNLean.PEPS.Overlap`,
[BoundaryKernel.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryKernel.lean)
proves `Glues.of_splitsRows`, `glues_testLeft_iff`,
`glues_all_iff_testLeft`, `Glues.of_injective` and
`HasFactorization.splitsRows`.
[RegionOverlap.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/RegionOverlap.lean)
proves `Triplet.intersection_of_splits`, `Triplet.intersection_of_injective`,
`Triplet.martingale_of_correction` and `PairBound.of_correction`.
[StripGap.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/StripGap.lean)
proves `StripCover.intersection_of_splits` and
`StripCover.intersection_of_injective`.
[FinitePatches.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/FinitePatches.lean)
proves `StripCover.HasBoxes.of_corrections`,
`StripCover.gridGround_eq_of_splits`,
`StripCover.gridGround_eq_of_injectiveSeams` and
`StripCover.finite_unique_gap`.

[BoundaryOptimizer.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryOptimizer.lean)
proves `uniform_residual_of_size`, `angle_iff_distance`,
`hasCorrection_iff_test`, `testHeight_eq`, `hasCorrection_iff_all`,
`HasCorrection.splitsRows` and `SplitsRows.exists_correction`.
Lean checks the quadratic inequality formulation. The Schur
complement translation, least-norm expression, and sharpness
construction are analytic arguments in this note.

[BoundaryNest.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryNest.lean)
proves `glues_all_iff_isNest`, `isNest_iff_hyperplane_probes`,
`FullColumn.isNest_cut_iff`, `FullColumn.rank_cut_lt`,
`passes_iff_isNest` and `Triplet.intersection_of_passes`.
The Lean test is a mathematical predicate with proved correctness.

Run `python3 -S docs/new-results/check-peps-exact-gluing.py` for a
separate exact rational implementation. It checks two elimination
choices on all 512 coordinate masks of size three by three after
invertible changes of both bases, 230 of which are nests. It also
contracts the three physical images for the three example kernels
and checks excess intersection dimensions against the projection test.
For seven pairs $(y,q)$ it checks the sharpness construction's
traceless equations and injectivity of $A$ by exact realification.
These checks concern the linear systems, without floating-point SDP solves.
