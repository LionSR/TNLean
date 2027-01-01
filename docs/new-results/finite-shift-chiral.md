# Which invariant fields do two theories share?

The [full comparison](finite-shift-spectra.md) asks for all products.
Here we ask a weaker question suggested by the symmetric subspaces
in Chatterjee, Ji and Wen [§IV.B, after (69)](https://arxiv.org/pdf/2212.14432).

**Can one choose a finite shift group on each side so that the two
algebras of invariant fields agree?** Preserve the vacuum, both
stress tensors and all products inside the invariant algebras. The
groups can differ. We allow the trivial one.

We will need a single bit of spectral information on each anyon of
the marked shift bulk. It says whether some state in that sector has
right conformal weight zero. No threshold or comparison of positive
energies enters this test. At a rational point the result of the test
is a finite quadratic group. Its Witt class, together with the number
of bosons, decides the question.

## A circle by hand

At squared radius $2$ a purely left-moving charge satisfies $m=2w$.
Thus among the sixteen spatial twists of order dividing four, the
ones admitting a purely left-moving state are multiples of $(2,1)$.
Call the multiple $k$.

| $k$ | Phase after four shears | Phase of a purely left-moving state after one shear |
| --- | --- | --- |
| $0$ | $1$ | $1$ |
| $1$ | $-1$ | $e^{\pi i/4}$ |
| $2$ | $1$ | $-1$ |
| $3$ | $-1$ | $e^{\pi i/4}$ |

Indeed the possible left-moving charges are $(2,1)(k/4+j)$ for
integer $j$. Their spins are $2(k/4+j)^2$ up to integers. The first
column of phases multiplies under addition of $k$. The second gives
the quadratic group $\mathbb Z/4$ with $q(k)=k^2/8\bmod1$.

At squared radius $8$, the same calculation at order sixteen gives
$\mathbb Z/16$ with $q(k)=k^2/32$. The two groups differ. They have
the same Witt class. Restrict the second group to even $k$ and
identify $k$ with $k+8$. The phase descends to the first group by
$k\mapsto k/2$. This operation removes the isotropic subgroup
$\{0,8\}$ after taking its orthogonal complement. It explains why
the two circles can have the same invariant fields.

## Reading the group from twists

Write $L$ for the full charge lattice, $B$ for its spin pairing and
$s(x)=B(x,x)/2$. The purely left-moving lattice is
$C=L\cap\ker p_R$. It is primitive since $p_R$ is linear. The
restriction of $B$ is even positive definite. Its discriminant group
and spin are

$$
 C^\vee=\{v\in C\otimes\mathbb Q:B(v,C)\subseteq\mathbb Z\},\qquad
 D_C=C^\vee/C,\qquad q_C(v+C)=s(v)\bmod1 .
$$

At level $n$ mark each sector in $L/n^2L$ containing some state with
$\bar h=0$. These are precisely the image of $C$ modulo $n^2L$,
since a right oscillator would increase $\bar h$. Project the marks
to the flux group $A=L/nL$. Their image $P$ is $C/nC$ by primitivity.
The two phase measurements are available from the bulk topological
spin $\theta$ and the projection $\pi$ to $A$. Set
$t(\pi z)=\theta(z)^n$.

**Readout theorem.** Keep the fluxes

$$
 R_n=\{a\in P:t(a+b)=t(a)t(b)\text{ for every }b\in P\}.
$$

For each such flux, read $\theta$ on **any marked lift**. This gives
exactly $(D_C[n],q_C)$, the part of the discriminant group killed by
$n$, with its restricted quadratic form. Elsewhere in $P$ the marked
lifts of a flux have different spins.

**Proof.** Represent $a$ by $u\in C$. Polarizing $t$ says precisely
$B(u,C)\subset n\mathbb Z$. Thus $u\mapsto u/n+C$ is an isomorphism
from $R_n$ onto $D_C[n]$. The marked lifts have phases
$\exp(2\pi i s(u/n+y))$ for $y\in C$, and

$$
 s(u/n+y)-s(u/n)=B(u,y)/n+s(y).
$$

Independence of $y$ is exactly the same divisibility condition. This
also proves that the measured phase is $\exp(2\pi i q_C(u/n+C))$.
The proof of [chiral recovery](../../TNLean/Algebra/ChargeChiral.lean)
uses the equivalent integral presentation
$D_C=\operatorname{Hom}(C,\mathbb Z)/B(C,-)$.

The marks can be obtained from the resolved partition functions.
After the vacuum factors are removed, retain the coefficient of
$\bar q^0$. With nonnegative multiplicities this vanishes exactly in
the unmarked sectors. For a spatial twist alone use the same criterion
to get $P$. On $R_n$, every term of that coefficient has the same
ordinary twist phase. Thus the spatial functions also suffice.

### When can the test stop?

The groups $D_C[n]$ grow under divisibility and reach $D_C$ at
any multiple of its exponent. Thus the family has a largest readout
although the bulk orders themselves are unbounded. For $n\mid m$ the
map on these fluxes sends $u$ modulo $nC$ to $(m/n)u$ modulo $mC$.
The phase is unchanged.

There is a stopping rule at any fixed prime $p$. Increase $k$ until
the **polarization** of the observed form at $n=p^k$ becomes
nondegenerate. At that point the full $p$-part has appeared. Indeed
the pairing on $D_C$ is perfect. The annihilator of $D_C[p^k]$ is
$p^kD_C$, by inclusion and equal cardinality. If a larger $p$-power
remains, $p^kD_C$ contains an element of order $p$. This produces a
nonzero radical. Otherwise its intersection with $D_C[p^k]$ is zero.

One needs a bound on the possible primes to certify completion this
way. For **any** finite list of levels let $N$ be a common multiple.
Compare squared radii $1$ and $1+N^2$. For integral squared radius
$r$ the two chiral lattices are generated by $(r,1)$ and $(-r,1)$.
Hence both sets of marks modulo every listed $n^2$ agree under the
identity. All the marked bulk groups, their spins and their natural
maps agree as well.
This works even for arbitrary subgroups of the level-$N$ shifts.
Their charge kernels $K$ contain $NL$, so $K^*\subseteq(1/N)L$. Corresponding
pure vectors of the form $k(\pm r,1)/N$ differ by an element of
$NL\subseteq K$. But $N^2<1+N^2<(N+1)^2$ for $N>0$. The two
metrics have different rational square classes.

## Why the Witt class is enough

For a rational torus take rational target metric $G$ and rational
antisymmetric background $\Theta$. Let $U=\mathbb Q^d$ with quadratic
form $g(z)=2z^TGz$. Define the two chiral coordinates by

$$
 u=\tfrac12(G^{-1}(m-\Theta w)+w),\qquad
 v=\tfrac12(G^{-1}(m-\Theta w)-w).
$$

This is a rational linear isomorphism after allowing rational charges.
The lattice of integral charges spans $U\oplus U$, and

$$
 Q=g(u)+g(v),\qquad 2s=g(u)-g(v).
$$

Thus $C$ is a full lattice in the first $U$ with squared length $g$.

**Comparison theorem.** At fixed $d$, the following conditions are
equivalent for two rational tori.

1. Some finite shift groups leave isomorphic local field theories
   invariant.
2. The two target metrics are isometric over the rationals.
3. The two discriminant groups obtained by the readout have the same
   Witt class.

For the first equivalence, finite shifts select exactly finite-index
sublattices. Every such sublattice is selected by all characters of
the quotient. The neutral current algebra survives. The
[Cartan and vertex argument](finite-shift-defects.md#local-operators)
therefore still identifies equality of the invariant fields with an
additive isometry of these sublattices preserving $Q,s$. Every point
of $U\oplus0$ has a nonzero multiple in the sublattice, and $Q=2s$
characterizes this subspace. Extending a matching rationally gives an
isometry of the first copies of $U$. Conversely, apply a rational
isometry on both copies and intersect the two charge lattices. The
intersection has finite index in each, by clearing denominators.
This explains why $\Theta$ drops out of this comparison. See the
[formal comparison](../../TNLean/Algebra/ChargeSectors.lean).

The second equivalence is the rational and Witt equivalence theorem
for even lattices of the same signature. We recall the argument.
A common full sublattice yields both discriminant forms by passing
from a form $D$ to $H^\perp/H$ for an isotropic subgroup $H$.
Conversely, Witt agreement gives a Lagrangian subgroup in
$D_C\oplus(-D_{C'})$. Its preimage in the dual of $C\oplus(-C')$
is even unimodular of signature $(d,d)$ and hence split. Over
$\mathbb Q$, Witt cancellation identifies the positive spaces. This
uses the ordinary classification of even indefinite unimodular lattices.

Rational congruence in higher dimension involves more than the
determinant. For instance $G=I_2$ and $G'=3I_2$ have the same
determinant square class. An isometry would give a rational solution
of $x^2+y^2=3$. Clearing denominators in lowest terms and reducing
modulo three forces both numerators, then the denominator, to be
multiples of three.

### Prior results and scope

Möller and Rayhaun [Definition 2.4 and Proposition 2.6](https://arxiv.org/pdf/2410.18166#page=13)
establish the lattice comparison. Their [Example 5.6](https://arxiv.org/pdf/2410.18166#page=43)
and [Theorem 5.21 and Example 5.25](https://arxiv.org/pdf/2410.18166#page=46)
treat orbifold equivalence for the circle and for more general rational
theories, including free ones. The new step studied here is how the
marked shift bulks and chiral flags supply the finite quadratic form
directly. Rational and Witt equivalence are prior results.

This also settles a larger comparison. Allow any invariant theory
whose holomorphic fields form a **strongly rational conformal
subalgebra** of the original left chiral algebra. If two such
invariant theories agree, then the two chiral lattice vertex algebras
share a strongly rational conformal subalgebra. By
[Definition 4.3 and Proposition 4.5](https://arxiv.org/pdf/2410.18166#page=35)
their lattices are rationally isometric. In the reverse direction
the finite shifts already supply matching invariant fields with
strongly rational holomorphic parts. Indeed their left lattices have
finite index in $C$. This argument allows symmetries that move the
currents. Whether an arbitrary invariant field theory satisfies
the rationality hypothesis is a separate question.

The rationality restriction matters. On a circle with irrational
squared radius, $C=0$ and the same is true on the right. The marks
then give no information about the radius. The energy test at order
three still applies.

## Keeping every chiral mark

The previous comparison uses the Witt class of the readout. Keeping
all the marks is stronger. At rational points they determine the
**genus of the integral gluing** in the following precise sense.

For each $n$ compare the flux group $L/nL$, the repeated twist $t$
and the subset of fluxes admitting a purely left-moving state. A
matching at every level exists exactly when for every prime $p$ there
is a $\mathbb Z_p$-linear isometry for $B$ carrying
$C\otimes\mathbb Z_p$ onto $C'\otimes\mathbb Z_p$. Here $\mathbb Z_p$
is the ring of $p$-adic integers. One gets the same criterion using
the marked bulk groups with both left and right flags.

Indeed, reduce the local isometries and combine them by the Chinese
remainder theorem. They preserve spin, since $2s(x)=B(x,x)$ and
$\mathbb Z_p$ is torsion-free even at two. The right sublattice is
the orthogonal complement of the left. This also gives compatible
maps on all subgroup condensations. For the reverse direction take
$n=p^k$. A matching reduces to a matching at every lower power. There
are finitely many choices at each depth. Select one admitting lifts
to arbitrarily high levels, and continue. The resulting compatible
sequence gives the required $p$-adic isometry by inverse limit. The
flags recover the completed chiral submodule since it is closed.
The same argument applies at orders $p^{2k}$ on the marked bulks.

Two circles already separate the comparisons. Squared radii $2$ and
$8$ have a common invariant theory and different discriminant orders.
Squared radii $15$ and $5/3$ have the same marks at every order.
The [local matrices](finite-shift-probes.md#why-the-sign-matters)
map the two purely left-moving generators to each other and likewise
the right generators up to sign. Yet their minimum nonzero energies
differ. Here no common determinant sign across different primes is
marked. The [higher-rank example](finite-shift-defects.md#why-the-same-labels-are-essential)
also has identical scalar partition functions.
