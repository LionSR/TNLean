# How much can a finite symmetry exclude?

An invariant field is one that a symmetry line can cross without
changing the correlator. For the [sewn circle](circle-defect-classification.md#the-experiment)
we use the vacuum action of each line on its state. See Chang,
Lin, Shao, Wang and Yin [(2.16), Figures 17–18](https://arxiv.org/pdf/1802.04445#page=21)
for the usual unitary local sewing argument.

**One finite symmetry excludes every invariant primary with
$0<\Delta\le2$ if and only if $R^2$ is rational.** This includes
the marginal radius change. Here a symmetry can be a full finite
fusion category, and dimensions refer to primaries of the two
Virasoro algebras. We do not count descendants of the identity,
such as the stress tensors. This is a statement about the
invariant sector. Charged excitations remain present in the
gapless theory, and no stability claim under arbitrary changes
of Hamiltonian is implicit.

## Two sharp bounds

For a finite symmetry category define the gap to be the least
positive scaling dimension among its invariant primaries. The
scalar gap restricts further to spin zero. Each column below
gives the largest possible gap, optimizing over **one finite
family at a time**. All entries are attained.

| Radius in units of the self-dual radius | All spins | Scalars |
| --- | ---: | ---: |
| $R^2$ irrational | 2 | 2 |
| $R^2$ rational, $R$ irrational | 4 | 8 |
| $R=p/q$ rational in lowest terms, $pq\ge6$ | 4 | 8 |
| $R=p/q$, $pq=4$ | 16 | 32 |
| $R=p/q$, $pq=1,2,3,5$ | 36 | 72 |

The [cost calculation](circle-defect-gap-costs.md) gives the
*least bulk size* attaining each of these optima. It is important
to specify one family. At radius one, for instance, every finite
group leaves a primary of dimension at most 36. Two suitably
chosen finite groups **together** can leave only the vacuum
Virasoro module.

## What happens to the currents?

The shift-invariant fields lie in the oscillator space of charge
zero. Its Virasoro primaries have weights $(j^2,k^2)$, with
$j,k\ge0$ integers, each once. Inverting a left or right current
multiplies the corresponding primary by $(-1)^j$ or $(-1)^k$.
To see the sign, identify the zero-charge oscillator factor with
the same factor at the self-dual circle. The vector is the
magnetic-weight-zero vector in the spin-$j$ representation.
A Weyl element exchanges the two spinor coordinates up to a sign,
acting by $(-1)^j$ on the monomial $x^j y^j$.

If $R^2$ is irrational, all internal simples are shifts and
simultaneous inversion up to shifts. They always fix $J\bar J$,
of weights $(1,1)$. If $R^2$ is rational and $R$ irrational,
we can additionally reverse one current by the duality line,
after dividing by its vacuum dimension. All lines still fix
the primary of weights $(4,0)$ and the scalar of weights $(4,4)$.
These exhaust the possibilities for the actions on charge zero,
by the [thermal classification](circle-defect-lines.md#classifying-a-simple-line-by-positivity).

The bounds follow already, and they are attained. To remove the
charged states below the prescribed cutoff, include a sufficiently
large finite shift group in addition to inversion and, when
available, the duality line. The
[finite enlargement](circle-defect-bulks.md#why-condensations-lose-the-square-factors-as-well)
still gives a finite family. Only $j+k$ even survives in the
first case and only $j,k$ both even in the second. For example
at squared radius $6$, $J\bar J$ changes sign under the duality
line. The neutral primary at weight four does not.

## What happens at rational radius?

Write $n=pq$. Transport to the self-dual circle by the interface
$V$ of the [rotation proof](circle-defect-rotations.md).
Every nonpointed finite family already contains $V^\dagger V$.
A pointed family at $n>1$ fixes $J\bar J$ and cannot improve the
bounds. At $n=1$ take the identity transport. Thus we need only
finite subgroups $H$ of $G=SO(4)$ containing $K$. The
[transport isometry](circle-defect-sectors.md#transporting-invariant-fields)
matches invariant fields in both directions and preserves both
weights. Every such $H$ can be used.

The projections of $H$ to $SO(3)\times SO(3)$ have images $P,Q$
containing rotations of order $n$. Enlarge to the full inverse
image of $P\times Q$. Enlarging can only remove invariant states.
Conversely every such product works after aligning the two axes
of the order-$n$ elements with those of $K$. All these statements
concern actual finite groups with the anomaly inherited from the
symmetries. No anomaly-free gauging of $H$ is required.

The full inverse image contains the central element acting by minus
one on the two half-integral spin factors taken as a pair. Explicitly
its lift is $(-1,1)$, which multiplies a half-integral left spin
by $-1$. Thus only integral spins $j,k$ survive. The multiplicity
of primaries of weights $(j^2,k^2)$ is

$$
                      m_P(j)m_Q(k),\qquad
 m_P(j)=\dim(\text{spin-}j)^{P}.
$$

Here $j$ is a rotation representation label. The conformal spin
of the field is $j^2-k^2$. The formula uses the
[self-dual decomposition](circle-defect-lines.md#the-enhanced-point).

A cyclic or dihedral rotation group has an invariant at **every
even** $j$, by the magnetic-weight-zero vector. The tetrahedral
group is contained in both exceptional groups below. For the
remaining cases average the spin character
$\chi_j(\theta)=1+2\sum_{s=1}^j\cos(s\theta)$ over the rotations.

| Rotation group | $m(0)$ | $m(1)$ | $m(2)$ | $m(3)$ | $m(4)$ | $m(5)$ | $m(6)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Octahedral $S_4$ | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| Icosahedral $A_5$ | 1 | 0 | 0 | 0 | 0 | 0 | 1 |

For $S_4$ the angles $0,\pi,2\pi/3,\pi/2$ have counts $1,9,8,6$.
For $A_5$ the angles $0,\pi,2\pi/3,2\pi/5,4\pi/5$ have counts
$1,15,20,12,12$. These weights are classical invariant theory.
Compare Xu [(2.4)–(2.5)](https://arxiv.org/pdf/2608.13872#page=7)
for the chiral icosahedral algebra.

If $n\ge6$ only the cyclic and dihedral cases are possible, so
both projections have invariant spin two. Use two dihedral groups
with rotation order at least three and divisible by $n$, to exclude
spin one. At $n=4$ all allowed groups have invariant spin four,
and two $S_4$ groups attain that minimum. At $n=1,2,3,5$ all have
invariant spin six, and two $A_5$ groups attain it. In each case
the least forced chiral weight is $j^2$ and the least forced
scalar dimension is $2j^2$. This proves the table.

## Which fields are invisible to all the tests?

It matters whether we intersect the fixed spaces of every finite
family, or also admit individual finite-dimensional lines whose
powers need infinitely many distinct simples. Here dimension means
quantum dimension. Use the same boundedness and sewing tests.

The following table specifies the full invariant subspace in terms
of the zero-charge primaries $(j^2,k^2)$ and their descendants.

| Circle | All finite families jointly | All the simple lines |
| --- | --- | --- |
| $R^2$ irrational | $j+k$ even | $j+k$ even |
| $R^2$ rational, $R$ irrational | $j,k$ both even | $j,k$ both even |
| $R=p/q$, $pq\ge6$ | $j,k$ both even | $j=k=0$ |
| $R=p/q$, $pq\le5$ | $j=k=0$ | $j=k=0$ |

Indeed all finite shifts together force charge zero. The first
two rows now follow from the sign calculation. In the third row
all transported finite groups preserve the two axes, so act on
charge zero by independent signs. Both sign changes are tested
by inversion and the duality line. A single family with invariant
space just the vacuum module is impossible by the first table.

**Two finite families suffice in the last row.** Choose a full
product preimage as above with each rotation group $S_4$ or
$A_5$ as appropriate, and another obtained by generic rotations
about the two axes of $K$. At $n=1$ fix arbitrary axes. Both
groups contain $K$. In each coordinate two distinct conjugates
of the chosen rotation group generate a dense subgroup. Indeed
these finite groups are maximal among finite rotation groups.
An infinite proper closed subgroup of $SO(3)$ preserves an axis,
since its Lie algebra has dimension one and is normalized by the
group. Neither of the two polyhedral groups preserves an axis.
The two products therefore generate densely in both coordinates
independently, and their inverse images generate densely in $G$.
At every weight the action is continuous. Only the two-sided
Virasoro vacuum module is fixed, by the self-dual decomposition.
Use the same transport map for both families. This proves the
last row and the minimum count of two.

**One simple line can suffice outside the finite families.**
Let $n>1$. Put $A=D_V/\sqrt n$ and take $X=V^\dagger U_g V$.
Choose the two projected rotations of $g$ about axes neither
parallel nor perpendicular to the corresponding axis of $K$.
Take angles in turns such that the two angles and one are
linearly independent over $\mathbb Q$. This gives a simple line
of dimension $n$ by the trivial-intersection test in the
[rotation proof](circle-defect-rotations.md).

The equation $D_X\psi=n\psi$ implies $\|A\psi\|=\|\psi\|$ and
$U_g A\psi=A\psi$ by saturation of the inner product
$\langle A\psi,U_g A\psi\rangle$. Also $A\psi$ is $K$-fixed.
By density of irrational torus rotations the powers of $g$ fill
a two-torus in closure. Conjugating this torus by a generator of
$K$ gives a second distinct axis in each factor. The two independent
rotation circles about distinct axes generate the full Lie algebra
in each $SO(3)$, so the closed subgroup is all of $G$.
Thus $A\psi$ belongs to the vacuum Virasoro module. The same
holds for $\psi=A^\dagger A\psi$. Conversely this module is fixed
by every normalized line. The chosen $X$ cannot lie in any finite
category, by the finite gap bound.

At $n=1$ every simple line is invertible and fixes some nonzero
chiral current, so one simple is insufficient. At irrational $R$
the indicated extra invisible primaries obstruct detection even
by all lines satisfying the hypotheses.

This gives a finite-dimensional comparison with the two remote
detectability proposals of Choi, Lam and Rayhaun
[§§1–2, (2.2)](https://arxiv.org/pdf/2610.40818#page=15).
Their question allows broader line systems, including
infinite-dimensional defects. The obstructions here concern
precisely the specified sewn lines. The gap bounds and density
arguments are mathematical proofs, with
[exact character checks](check-circle-defects.py).
