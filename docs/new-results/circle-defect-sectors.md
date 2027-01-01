# What changes when the boundary changes?

The [circle theorem](circle-defect-classification.md) compares
unmarked bulks. The same example works with much more information.
For a finite symmetry family, keep the bulk and the **entire vector
of gapless sector partition functions**, with the labels of the
actual braided category. Also keep the invariant fields and their
products. Forget the gapped boundary.

**Claim.** On circles with rational squared radius, take the set of
these data for all finite full fusion subcategories containing a
noninvertible simple. Two such sets agree exactly when $N=ab$ agrees,
writing $R^2=a/b$ in lowest terms. This includes cases with multiple
noninvertibles, different junctions and defects that only preserve
the stress tensor. The vector comparison uses the usual annular
sewing action specified below. For the invariant fields the original
[circle hypotheses](circle-defect-classification.md#the-experiment)
suffice.

The restriction on the set is important. If one keeps these extra
data also for the **trivial** category, its only entry is already
the full torus partition function. For a circle this fixes the radius
up to T-duality, by looking at the lowest excitation.

## A vector you can write by hand

There is a simple example *using shifts* that shows why this happens.
On the circle $R^2=a/b$ restrict the invariant charges to
$K=a\mathbb Z\oplus b\mathbb Z$. With the spin pairing the dual
lattice is $(1/b)\mathbb Z\oplus (1/a)\mathbb Z$. Use coordinates
$(m,w)=(i/b,j/a)$, and let $u,v$ label $i,j$ modulo $N=ab$.
The whole vector of gapless sectors is

$$
 Z_{u,v}=\frac{1}{|\eta|^2}
    \sum_{i\equiv u,\ j\equiv v\pmod N}
      q^{(i+j)^2/(4N)}\bar q^{(i-j)^2/(4N)} .
$$

The bulk has fusion group $(\mathbb Z/N)^2$ with spin $uv/N$
in turns. The formulas for the sectors and the bulk involve only
$N$. The gapped boundary takes the sum over
$u\in b\mathbb Z/N,\ v\in a\mathbb Z/N$ to give the ordinary circle
partition function. At $N=6$ the choices are, for instance,

| Squared radius | Sectors to sum |
| --- | --- |
| $6$ | all $u$, $v=0$ |
| $3/2$ | $u=0,2,4$ and $v=0,3$ |

Thus the two sums differ although the **same six-by-six array of
functions** was used. In particular no issue of identifying a
category from $S,T$ arises. We have an explicit isometry of the
metric groups. The same formula works for arbitrary positive
integers $a,b$ even with a common divisor. The bulk size in this
example is then the unreduced product. This is the discriminant
[calculation for shifts](finite-shift-defects.md#the-family-and-its-condensations).

## Transporting invariant fields

Let $V:R\to S$ be one of the simple comparison interfaces. A full
finite family $\mathcal C$ on $R$ containing $V^\dagger V$ gives
a family $\mathcal D$ on $S$ by taking summands of $V X V^\dagger$.
See the [transport construction](circle-defect-bulks.md#two-useful-operations).
This is an order isomorphism between the families containing
$V^\dagger V$ and the families containing $V V^\dagger$. Transport
back. Each $V^\dagger V X V^\dagger V$ belongs to $\mathcal C$
and contains $X$, proving the assertion.

Let $r=d_V^2$ and $A=D_V/\sqrt r$. Then $A^\dagger A$ and
$A A^\dagger$ are averages over the two groups of absorbed shifts.
Both are orthogonal projections. All vectors invariant under
$\mathcal C$ lie on the isometric support of $A$. For such a vector
$\psi$ we have

$$
          D_{V X V^\dagger} A\psi=r d_X A\psi.
$$

Each summand $Y$ of $V X V^\dagger$ acts with norm at most $d_Y$.
Indeed on each energy space the adjoint-preserving action of a
finite fusion algebra is contractive in its faithful regular
representation norm. In the fusion basis this norm for $Y$ is
$d_Y$, since $N_Y^\dagger N_Y=N_{Y^*Y}$ has a strictly positive
eigenvector of eigenvalue $d_Y^2$. Taking real inner products with
$A\psi$ in the displayed equality now forces equality for every
summand. Thus $A\psi$ is invariant under $\mathcal D$. Transport
back gives the inverse isometry $A^\dagger$.

In fact for normalized summands acting on $x$ with outputs
$v_i$ of norm at most $\|x\|$, and nonnegative weights of sum one,

$$
 \sum_i w_i\|v_i-x\|^2
 \le 2\|x\|\left\|x-\sum_i w_i v_i\right\|.
$$

Expand the squares and use Cauchy–Schwarz. This gives the saturation
step, including an error bound. The estimate and isometry from the
two finite decomposition rules are proved in
[ChargeTransport](../../TNLean/Algebra/ChargeTransport.lean).

The isometry matches both Virasoro actions. It matches products too. On
the lattice retained by the two shift averages the map $A$ is the
current and vertex identification, with the standard cocycle
correction in the opposite-sign case. See the
[local calculation](finite-shift-defects.md#local-operators).
Restrict it to the invariant fields. As usual we use the invariant
field algebra where the unitary lines are transparent to these
fields. Equivalence of the vacuum action and transparency under
unitary local sewing is explained by Chang, Lin, Shao, Wang and Yin
[(2.16), Figures 17–18](https://arxiv.org/pdf/1802.04445#page=21).

## Transporting every gapless sector

For the statement about the full vector require annular sewing for
the connecting interfaces. Concretely, use the linking two-category
with diagonal parts $\mathcal C,\mathcal D$ and off-diagonal parts
generated by $V$. The sum of all the spatial seam spaces on both
sides has the usual unital action of its tube algebra, commuting
with both Virasoro actions. We require finite multiplicities at
fixed weights. An annulus between two seams carries a connecting
interface and a junction. Gluing these annuli must agree with
composition. No equality of sector multiplicities on the two
circles is assumed.

The two corners of the tube algebra are full. This is Neshveyev
and Yamashita [Theorem 4.3 and Corollary 4.4](https://arxiv.org/pdf/1511.06332#page=13).
Here is the finite version of the argument. Starting at a seam $x$
insert a cup $1\to V^\dagger V$ on the right of $Vx$, reaching
the seam $Vx V^\dagger$. Return by inserting a cap on the left of
$V^\dagger Vx V^\dagger$. The composite annulus has through label
$V^\dagger V$ and the coupon factors through the unit in that
label. Splitting the label leaves $d_V$ times the identity annulus.
The reverse direction is identical. Thus both diagonal identities
lie in the ideal of the opposite corner.

Every simple representation of the linking algebra restricts to a
simple representation of each corner, and restriction is a bijection
on simple classes. Under the tube correspondence these identifications
come from restricting the same half-braiding to the corners. In
particular the relabelling is braided. See also Kong and Zheng
[Theorem 2.5.1 (5)–(7)](https://arxiv.org/pdf/1507.00503#page=12).
The braiding on an object is its half-braiding evaluated at the other
object, so restricting to one component preserves it.

Decompose the two-circle representation under the *linking* algebra,
weight by weight. Restrict to either corner. The simple modules
change by the correspondence, but their **multiplicity spaces do
not change**. These are exactly the gapless spaces $\mathcal V_z$
in the [tube dictionary](circle-defect-classification.md#why-these-are-bulk-and-boundary-data).
Consequently all sector partition functions agree under a single
braided equivalence. This conclusion concerns graded multiplicities.
The product assertion above is for the invariant fields. We have
not deduced arbitrary charged operator products from partition
functions.

## Why all nonpointed families match

Suppose $N$ is fixed and the radii are different up to reciprocation.
For nonsquare $N$, any family containing a noninvertible contains
all shifts in $C[a]\times C[b]$ by its simple lines and their
adjoints. For square $N=n^2$ there are distinct factorizations only
for $n\ge6$. In that case both projections of a transported finite
group preserve the two axes, by the
[rotation argument](circle-defect-rotations.md#equality-of-the-exact-collections).
Thus every noninvertible in such a finite family uses a swap and has
the same full [stabilizer](circle-defect-measurements.md#which-shifts-can-a-simple-line-absorb).
Again the family contains these shifts.

The interface of ratio $S/R=a'/a$ absorbs a subgroup of these
shifts. Transport therefore applies to every such family. The
resulting family is still nonpointed. For nonsquare $N$ its centre
has nonintegral dimensions. For square $N$ a swap between the two
shift coordinates at radius one takes a pure momentum charge to
a pure winding charge. The same holds through the three comparison
interfaces, for sufficiently divisible nonzero momentum. No sum of
ordinary shifts and reflections at a non-self-dual point has such a
matrix element. Transport back gives the inverse bijection.

Conversely, different products are separated already by the centres.
The witnesses for nonsquare $N$ and square $n\ge3$ are centres of
nonpointed duality categories. At $n=2$ the
[odd-prime witness](circle-defect-rotations.md#the-odd-prime-witness)
cannot have a shift and reflection presentation. Its transported
family is therefore nonpointed as well. At $n=1$ the set is empty,
and at every other rational squared radius it is nonempty. This
proves the claim.

## A cofinal comparison

For nonsquare rational squared radii there is an additional
consequence. When the products have the same squarefree part, the
positive-sign interface gives an order isomorphism between
**cofinal subposets** of finite families on the two sides. Simply
require the corresponding absorbed shifts on each side. Cofinality
is the [finite enlargement argument](circle-defect-bulks.md#why-condensations-lose-the-square-factors-as-well).
Thus even with matching gapless vectors at each paired level and
products on the neutral sectors, this cofinal comparison forgets
the square factors. The converse follows from the dimension field
obstruction to cofinality of the bulks. No identification of
the two gapped boundaries is part of the comparison.

The transport and classification here are mathematical arguments,
using the stated sewing inputs and cited categorical theorems.
