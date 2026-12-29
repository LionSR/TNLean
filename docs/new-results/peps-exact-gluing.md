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
