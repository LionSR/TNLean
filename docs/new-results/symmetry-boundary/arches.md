# A chain with no absorbed charge

We construct a translation-invariant pure state with absorption
algebra $\mathbf1$ for **every finite unitary fusion category**
$\mathcal E$. This supplies the critical part of the
[realization theorem](classification.md). We need only a
nearest-neighbor frustration-free interaction. Its GNS vacuum is
simple and every nontrivial inserted simple has zero threshold
without a zero eigenvector.

One label on a matched pair does two jobs. Its random value makes
the infinite state pure. The dimension weights of its distribution
detect every nontrivial bulk line. Both properties matter. An
unlabelled coherent sum with a fixed total displacement can lose
purity in a bulk limit.

## What goes on a site

A site is the sum of a blank and a left and right bracket,
respectively denoted $0,+,-$. The corresponding objects are
$$
       \mathbf1,\qquad U=\bigoplus_{a,t} a,\qquad
                       \bar U=\bigoplus_{a,t}\bar a .
$$
Here $a$ ranges over the simple objects. The optional index $t$
distinguishes $m$ identical copies. Require at least two possible
labels $(a,t)$ in total. Thus **one copy suffices whenever the
category is nontrivial**. In the trivial category use two. In the $+,-$ subspace fix the normalized
cup
$$
 r=\sum_{a,t}\frac{d_a}{\sqrt{mD}}\,
      \frac{\operatorname{coev}_a}{\sqrt{d_a}}
           :\mathbf1\to U\bar U,\qquad D=\sum_a d_a^2 .
$$
The cup lands in $a_t\bar a_t$. Its squared norm before normalization
is $d_a$. Thus the orthogonal summands of $r$ have probabilities
$d_a^2/(mD)$. The tag read on a bracket is the pair $(a,t)$.

On two sites impose the following orthogonal constraints. Each is
a projection penalty onto the complement of the stated allowed
subspace **within the indicated summands**. All remaining summands
are unconstrained.

* Within $0+$ and $+0$ keep the symmetric graph of the canonical
  unit identification. Do the same for $0-$ and $-0$.
* Within $00$ and $+-$ keep exactly the image of the isometry
  $(1,r)/\sqrt2$.

Thus a blank can move through a bracket. Deleting a neighboring
matched pair inserts two blanks. The vector parts of those two
patterns agree by applying $r$, with no extra scalar. This uses
the Motzkin moves and boundary selection of
[Bravyi–Caha–Movassagh–Nagaj–Shor, Theorem 1 and Eq. (2)](https://arxiv.org/abs/1203.5801)
and the colored construction in
[Movassagh–Shor, the Hamiltonian and boundary projectors](https://arxiv.org/abs/1408.1657).
Here a **single normalized categorical cup** represents the entire
pair. Sign words have equal weight irrespective of pair count.
This differs from giving equal amplitude to each individually
colored word.

A balanced word means that every partial sum of its signs is
nonnegative and the total is zero. Such a word $w$ specifies a
unique nested noncrossing matching. Inserting $r$ on each pair
and the blank on each zero gives an isometry $v_w$ from the tensor
unit. The local moves erase every such word. For any vector $\xi$
satisfying all projection constraints, on **each** interval $J$
and each balanced word on it,
$$
       P_w\xi=(v_w v_0^*)P_{0^J}\xi .                           \tag{1}
$$
Here $P_w$ reads only the signs and $v_0$ denotes all blanks. Just
move blanks past brackets, erase an innermost pair, and repeat.
Only operators in the interval algebra occur. In particular (1)
also holds in charged representations. Its right side is supported
on the single categorical copy $v_w v_w^*$.

## Selecting an infinite state

On $N$ sites let $\Omega_N$ be the normalized sum of the $v_w$
over balanced words. Its signs are uniform on this set and the
bulk projections annihilate it. Indeed the moves preserve the set
and match the vector amplitudes. Boundary terms selecting precisely
this ground state are given [here](open_models.md).

Average the vector states over positions, using blank padding beyond
the sample. Take any weak limit. Call it $\eta$. It is translation
invariant and satisfies every projection constraint. Its signs are
independent and uniform on the three symbols.

To prove the last assertion, among the $3^N$ sign words at least
$3^N/(2N+1)$ return to zero, since the sum distribution is symmetric
and unimodal by convolution. Every returning word has a balanced
cyclic rotation, by starting at a minimum. Thus the Shannon entropy
of the uniform balanced word is $N\log3-O(\log N)$. For each fixed
$k$ partition the sample into disjoint $k$-blocks with at most $2k$
leftover sites. Subadditivity bounds the sum of the block deficits
from $k\log3$ by $O(\log N)$. Average over the $k$ possible offsets.
Concavity makes the entropy of the position-averaged $k$-block law
tend to $k\log3$. This proves the claim for every $k$.

The [tag argument](tags.md) proves the following facts.

1. The only vector state in the GNS representation satisfying all
   the projection constraints is $\eta$.
2. Its representation is irreducible. Hence the only zero-energy
   vectors are multiples of the cyclic vector.
3. In an inserted sector, any vector satisfying the constraints has
   the same sign and tag probabilities. When testing it against a
   local field, only equal total displacements on the field interval
   contribute.

These statements concern this bulk representation. They do not say
that every ground state in a different representation agrees with it.

## Testing a central line with one enclosing pair

Let $z\ne\mathbf1$ be simple in $Z(\mathcal E)$, $Z=Fz$, and suppose
$\xi$ in its charged Hilbert space satisfies all the projection
constraints. Test against a vector $T_x\Omega$ prepared by any
field $x:Y^I\to Y^I Z$, where $Y$ is the site and $\Omega$ is
the cyclic vector. On enlargement to the right, $Z$ is transported
through the added sites by its half-braiding.

Resolve the two sign words on $I$. By the tag argument their
displacements must agree. Almost surely we can enclose both in
a common balanced interval $J$ by reading the same exterior signs,
then in a larger interval $J'$ with a **single additional enclosing
pair**. Here extra balanced pieces may occur on the two sides
between $J$ and that pair. Use successive lower levels of the
two-sided recurrent walk. To be explicit, take one record level
below both interior minima, the last visit to that level before
$I$ and the first visit after it. The path between them is
balanced. At the next lower level the path between the analogous
visits consists of an up step, a balanced interior and a down
step. This prescription uses finite exterior cylinders, disjoint
upon specifying their full sign patterns. Sum by countable
additivity and Cauchy–Schwarz.

In each such matrix element, (1) projects both the input and output
onto their matched copies on the larger interval. First compress
the field on the balanced interior between the outermost brackets.
This leaves some map $v:\mathbf1\to Z$. The remaining coefficient
after including the outermost pair is
$$
       (r^*\otimes1_Z)(1_U\otimes c^z_{\bar U})
                         (1_U\otimes v\otimes1_{\bar U})r
       =\frac1D\sum_a d_a^2\Phi_{\bar a}(v) =0 .                 \tag{2}
$$
Here $\Phi_{\bar a}$ is the normalized left partial trace of the
line through $\bar a$. Orthogonality of the colors gives the first
equality, without reading the tag of this enclosing pair. In particular,
selecting the offset must not condition this pair on its color. For the
last equality, [averaging over the regular object](collars.md)
projects onto morphisms of the center from the unit to $z$.
No nonzero such morphism exists. Equivalently use the closed-line
test with $O_a=d_a\Phi_{\bar a}$. The two ways of placing $v$
across $\bar a$ satisfy the open pairing identities in the
unnormalized categorical trace. The transfer order uses
$\overline{ab}=\bar b\bar a$. Thus the same regular average as for
a physical symmetry ring measures what survives one surrounding
pair.

Thus $\xi$ is orthogonal to the dense local charged preparations
and is zero. An intertwiner from the vacuum to this sector would
send $\Omega$ to a vector satisfying every constraint, so no simple
other than the unit is absorbed.

For clarity the positive Hamiltonian in each sector is the form
sum of the local projection terms. Each local preparation is killed
by all sufficiently distant terms, since the vacuum is killed by
each term. The positive form sum defines a self-adjoint operator
on the completion with the local preparations in its operator
domain. On them it acts by the commutator sum. The [analytic core
argument](charged.md) gives equality with the sector Hamiltonian.
Consequently the kernel is the common kernel used above. The
[residual theorem](residual.md) now supplies zero thresholds.
When the center is nontrivial it gives the whole positive spectral
ray, with no assumption about exact conformal symmetry.
