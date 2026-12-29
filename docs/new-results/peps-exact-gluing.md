# Exact PEPS gluing with one exterior fixed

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
addresses equality of spaces. No lower bound on a singular value or
uniform angle estimate is implicit in it.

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
proves `Triplet.intersection_of_splits` and `Triplet.intersection_of_injective`.
[StripGap.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/StripGap.lean)
proves `StripCover.intersection_of_splits` and
`StripCover.intersection_of_injective`.
[FinitePatches.lean](../../TNLean/PEPS/ParentHamiltonian/Gap/FinitePatches.lean)
proves `StripCover.gridGround_eq_of_splits`,
`StripCover.gridGround_eq_of_injectiveSeams` and
`StripCover.finite_unique_gap`.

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
