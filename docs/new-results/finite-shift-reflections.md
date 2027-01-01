# What if we include every invertible line?

Consider two circles, one at squared radius $2$ and the other at $3$.
Each has central charge one. In our units the self-dual radius is one.

**Counterexample.** The two circles have the same system of finite
invertible internal symmetries with all associator classes. They
therefore have the same corresponding symmetry topological orders,
with their canonical electric boundaries and the restrictions to
subgroups. They have different local theories. The answer persists
for *every* pair of radii off the self-dual point that are neither
equal nor reciprocal.

The word “invertible” matters. For example the fundamental defect that
reverses one chiral current at squared radius $a/b$ in lowest terms
has quantum dimension $\sqrt{ab}$. For our two circles it already
distinguishes $2$ from $3$ if this current action is specified. See
Fuchs, Gaberdiel, Runkel and Schweigert (FGRS)
[§4.1, (4.6)–(4.10)](https://arxiv.org/pdf/0705.3129#page=8).
The comparison here does not exhaust all noninvertible symmetries in
[TNLean #11725](https://github.com/LionSR/TNLean/issues/11725).

## What is being compared?

Include the group of effective unitary internal symmetries preserving
the two stress tensors. For every finite subgroup $F$ include the
fusion category of those lines, with its associativity isomorphisms.
A choice of pairwise junctions represents this by a class
$[\omega_F]\in H^3(F,U(1))$ since each product of invertible simples
has a one-dimensional fusion space. Take its Drinfeld centre as bulk.
The category specifies the canonical boundary, and inclusion of a
subgroup $H$ gives the electric algebra of functions on $F/H$.
In particular it specifies the corresponding condensations.

The comparison identifies subgroups inside the same abstract group,
and classes for all of them at once. Below we give a common cochain on
the entire shift and reflection group that represents all the finite
classes by restriction. No choice of a continuous basis in a family
of junction spaces is required. We forget the spectra and products
of local fields on the gapless boundary.

## Which symmetries are there?

On a nonspecial circle the only chiral currents of weight one are the
left and right boson currents. Indeed a further left current would need
$m=R^2 w$ and $mw=1$, hence $R^2=1$. The right argument is identical.
An internal symmetry can only change the signs of the two currents.
Changing just one sign would interchange momentum and winding up to
reciprocal scales $R^2$ and $1/R^2$. Integrality in both directions
again requires $R^2=1$.

Changing both signs is the geometric inversion of the field. A
symmetry fixing the currents is a character of the charge lattice by
the vertex products. Thus the group is

$$
 T\rtimes\{1,-1\},\qquad T=(\mathbb R/\mathbb Z)^2,
$$

with the minus sign acting by inversion. This is the unitary part
of the ordinary-radius group in FGRS
[(4.10)–(4.11)](https://arxiv.org/pdf/0705.3129#page=9).
Their self-dual radius is $1/\sqrt{2}$. The [recognition test](finite-shift-recognition.md)
states the effectiveness and sewing hypotheses on symmetry lines.

A finite subgroup consists of shifts $A$ alone, or of those shifts
and a single coset of reflections. Every reflection is conjugate in
the full group to geometric inversion, since every shift has a half.
Its order-two anomaly is trivial. For example the spatial inversion
seam has no continuous zero mode. The two fixed points supply ground
states of equal left and right weights and the two oscillator towers
have half-integer modes. Every spin lies in $\frac12\mathbb Z$.
Two Dehn twists therefore give phase one. Equivalently, the geometric
inversion is an on-site involution in the lifted rotor regulator
using centred angles and integer links.

The shift anomaly is common by the
[open junction calculation](finite-shift-lattice.md#the-entire-centre-from-one-open-end).
The following lemma explains why there can be no further mixed
ambiguity. It also gives a test for other MPO symmetries.

## A detection lemma for reflections

Let $A$ be a subgroup of $F$. Assume that every element outside $A$
squares to one and every product of two outside elements belongs to
$A$. Compare two ordinary scalar associators on $F$.

**They agree up to one global gauge if and only if** their classes
on $A$ agree and the following number agrees at each $x$ outside $A$,

$$
 I(x)=\omega(x,1,x)\,\omega(x,x,x).
$$

No normalization of the input junctions is needed. The product
cancels changes of the two junctions. In a normalized gauge this is
the sign under two shears. In fact in flux $x$ the projective
multiplier restricted to $(x,x)$ is $\omega(x,x,x)$, so the square
of the time action has that value. For normal MPO representations
the associator is the scalar relating the two fusion reductions
on long physical words, in the convention of
[(46)–(48)](https://arxiv.org/pdf/2502.20257#page=7).

Here is a proof. Write phases additively in $\mathbb R/\mathbb Z$.
Take the difference $w$ of the associators. We can assume $w=0$ on
$A^3$ by extending a two-cochain arbitrarily from $A^2$. We can
normalize $w$ without disturbing this condition, for example by adding
the coboundary of $w(x,1,1)-w(1,1,y)$ in variables $x,y$. Our sign
convention is

$$
 \delta b(x,y,z)=b(y,z)-b(xy,z)+b(x,yz)-b(x,y).
$$

If $A=F$ we are done. Otherwise choose a reflection $r$.

1. Subtract $\delta b$ with $b(x,y)=w(x,yr,r)$ for $y$ outside $A$
   and zero otherwise. This sets $w(a,b,z)=0$ for $a,b\in A$ by
   the pentagon on $(a,b,zr,r)$ when $z$ is outside.
2. Using the new $w$, subtract the coboundary of $-w(xr,r,y)$ for
   $x$ outside $A$, zero otherwise. This kills $w(a,r,z)$ without
   changing the previous zeros. The pentagon on $(a,b,r,z)$ then
   kills $w(a,br,z)$ as well.

Now $w$ vanishes when its first argument is a shift. It is constant
on the other coset in that argument, by the pentagon with a shift
first. Put $c(x,y)=w(r,x,y)$ and write $\epsilon_x$ for the sign
of the coset. The remaining equations say

$$
 c(x,y)+c(xy,z)=\epsilon_x c(y,z)+c(x,yz),\qquad
 c(x,x)=0\ \text{for every reflection }x .
$$

These are easy to use as group laws. Multiply lifts by

$$
 (x,u)(y,v)=(xy,u+\epsilon_x v+c(x,y)).
$$

Every lifted reflection squares to one. Hence conjugation by a fixed
lifted reflection inverts every lifted shift. Inversion can be an
automorphism only on an abelian group. The lifted shifts are therefore
abelian. Their extension by the phase circle splits since the circle
is divisible, hence injective among abelian groups. A chosen section
extends to all lines using the fixed lifted reflection, which inverts
the section. Consequently

$$
 c(x,y)=k(x)+\epsilon_x k(y)-k(xy)
$$

for some $k$. The original residual $w$ is the coboundary of the
function $-k(y)$ when $x$ is a reflection and zero otherwise. This
proves the lemma. It works also for $\mathbb C^\times$ coefficients
as in Lean. For circle-valued input a complex gauge can always be
divided by its modulus.

This proves the counterexample. In particular, even if all these
invertible symmetry data are kept, the [common shift sectors](finite-shift-chiral.md)
at $2$ and $3$ are inequivalent, since $3/2$ is not a rational square.
The [two-column measurement](finite-shift-spectra.md#the-test-by-hand)
distinguishes the circles by a minimum of $1/2$ versus $1/3$.

## A single formula for all the junctions

Use $e(t)=\exp(2\pi i t)$. Write a symmetry as
$g=(a_g,b_g,\epsilon_g)$ for shifts in $\mathbb R/\mathbb Z$ and sign
$\epsilon_g$. Multiplication adds the shift of $g$ to the signed
shift of $h$, and multiplies the signs. Choose real lifts of the
coordinates, zero at the identity. Write

$$
 C(g,h)=a_g+\epsilon_g a_h-a_{gh}\in\mathbb Z.
$$

In the right endpoint convention a common associator is

$$
 \Omega_R(g,h,k)=e\big(\epsilon_g b_g C(h,k)\big).
$$

The carry identity
$C(g,h)+C(gh,k)=\epsilon_g C(h,k)+C(g,hk)$ proves the pentagon.
More explicitly the coboundary of the exponent is integral by the
same identity and integrality of $b_g+\epsilon_g b_h-b_{gh}$.
This agrees on all shifts with the open endpoint formula. On a
reflection $g$, $C(g,g)=0$, so $I(g)=1$. The lemma now applies
to every finite subgroup. For a finite subgroup with an irrational
reflection offset one can conjugate the chosen reflection to inversion.
Equivalently the formula accepts real lifts as written.

**An open physical measurement.** In units of one turn, on a string
of sites send each rotor angle to $\epsilon_g t-b_g$ modulo one,
and send every *internal* lifted difference to $\epsilon_g$ times
itself. This determines an integer update of every internal link.
Multiply the resulting ket by $e(a_g Q)$, where $Q$ is the sum of the
output differences in turns. On fusing $g,h$ the only discrepancy
is $e(C(g,h)Q)$. Since the carry is an integer this leaves $Y(C(g,h))$
at the right end and its inverse at the left, with $Y(u)=e(ut)$.
The interval operator satisfies

$$
 D_g Y(u)=e(\epsilon_g b_g u)\,Y(\epsilon_g u)D_g.
$$

Taking $u=C(h,k)$ gives exactly $\Omega_R$. The left end gives the
inverse phase. Tracing around the ring cancels these factors.

## One finite MPO, including both orientations

After choosing a reflection origin take $a_g=A_g/n$, $b_g=B_g/n$,
with $0\le A_g,B_g<n$ and $n\ge2$. Centre the fractional remainders
in the [clock decomposition](finite-shift-lattice.md#a-finite-mpo-inside-the-compact-rotor)
in $[-1/2,1/2)$ so inversion negates them almost everywhere.
Keep the site clock $c$ and outgoing link $h$, both modulo $n$.
If the next clock is $v$, set

$$
 q=[v-c]_n+nh,\qquad T_g c=[\epsilon_g c-B_g]_n,\qquad
 q'=[\epsilon_g q]_{n^2}.
$$

In the finite alphabet the output is $(T_g c,\lfloor q'/n\rfloor)$
and the coefficient is $\zeta^{A_g q'}$ for
$\zeta=e(1/n^2)$. This gives a permutation with phases on every ring.
The signed differences compose and the carries telescope, giving the
group law. On an open interval use only the internal bonds. The integer
links beyond this finite alphabet and the continuous remainders
are still needed for the [Hamiltonian](finite-shift-lattice.md#a-rotor-and-an-integer-link).

**Normal tensors.** Use bond label $i_g(c)=c$ unless
$\epsilon_g=1$ and $A_g=0$, in which case $i_g(c)$ is the single
bond label $*$. For input $(c,h)$ and a specified output letter, the
column $i_g(v)$ has only the possible row $i_g(c)$, with the value
just given if the output matches and zero otherwise. The rule is
independent of $v$ when the bond dimension is one.

If the sign is positive and $A_g\ne0$, the rows
$(\zeta^{A_g[v-c]_n})_v$ form an invertible circulant matrix. Its
Fourier eigenvalues are geometric sums with nonzero numerator
$1-\zeta^{n A_g}$. For negative sign, taking $h=0$ and output link
zero selects exactly $v=c$. A second choice of output link gives
all $v\ne c$ with nonzero entries. Thus at any fixed starting clock
there is a row nonzero at any prescribed next clock, and over all
starting clocks the rows span the full dual space. Length-two products
therefore span all matrix units. This proves normality and justifies
the use of the normal MPO comparison.

**Fusion tensors.** In the stack of $g$ above $h$ write

$$
 E_{g,h}(c)=|i_g(T_h c),i_h(c)\rangle,\qquad
 u_{g,h}=\epsilon_g\epsilon_h C(g,h).
$$

The stacked matrices have image in the span of $E_{g,h}(c)$. On
this subspace the left reduction sends

$$
 V_{g,h} E_{g,h}(c)=e(u_{g,h}c/n)|i_{gh}(c)\rangle.
$$

Set it to zero on the remaining basis vectors. If both bonds are
singletons the carry is zero. Otherwise the displayed input vectors
are distinct. Choose a right inverse by reversing the displayed
formula, choosing $c=0$ if the output bond is a singleton. For a
matrix element from $E_{g,h}(v)$ to $E_{g,h}(c)$ the product of the
two amplitudes differs from the $gh$ amplitude by
$e(u_{g,h}(v-c)/n)$. Hence $V$ intertwines on this subspace and the
pair reduces every positive word.

The triple stack has image on
$|i_g(T_h T_k c),i_h(T_k c),i_k(c)\rangle$. Applying $V$ twice gives
a ratio of the left fusion tree to the right fusion tree. The terms
depending on $c$ cancel by the carry identity. This is TNLean's
[left reduction convention](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/Associator.lean),

$$
 \Omega_L(g,h,k)=e(-\epsilon_g\epsilon_h C(g,h)b_k).
$$

The signs at the two ends matter. With $\lambda(g,h)=C(g,h)b_{gh}$
a direct substitution gives
$\Omega_L\Omega_R=e(-\delta\lambda)$. Thus reversing the end inverts
the class. As a quick check, for $n=3$ and the shift with
$A_g=B_g=1$ the product over $k=0,1,2$ of
$\Omega_R(g,g^k,g)$ is $e(1/3)$. The left reductions give $e(-1/3)$.
Either end gives the same equality test between two theories.

### Scope of the checks

The [junction split](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/ReflectionJunction.lean)
and [anomaly comparison](../../TNLean/MPS/FundamentalTheorem/OperatorGroup/ShiftReflection.lean)
use the scalar cohomology and MPO interfaces. The classification
of the circle symmetry group, the continuum seam calculation and the
explicit finite MPO are mathematical arguments. The
[exact tests](check-circle-defects.py) check the signs, reductions
and pentagon at small orders.
