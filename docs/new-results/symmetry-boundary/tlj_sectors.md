# The same spectrum in every simple bulk charge

Use the critical [TLJ state](tlj.md) at $k\ge2$. Write $\mathcal C$
for its even category, $Y=X^2$ for one site, $F:Z(\mathcal C)\to
\mathcal C$ for the forgetful functor and $I$ for its right adjoint.
For a simple central charge $Z$ take the canonical lift of translation
by one site, as in [Evans, §10.2, (36)–(37)](https://arxiv.org/abs/2611.27892).
Our claim about the joint support is

$$
                           S_Z=S_{\mathbf1}.                    \tag{1}
$$

In particular (1) of [the speed calculation](speed.md) holds with
the same function in every sector. Equality of these closed sets
is compatible with disjoint representations and different critical
exponents. It does not imply equality of finite-size energies.

## Why it suffices to use charges at an empty cut

For this state the absorption algebra is the unit by Evans,
Theorem 11.4. Thus [the joint addition rule](momentum.md) applies
to the original two-sided charges. Translation by a site is just
relabelling of tensors. On a common local interval the product of
two correspondence tensors is $(\xi\otimes1)\eta$, with the identity
on the second charge leg. The same formula after adjoining sites
agrees by the half-braiding equation. Product, projection to a
chosen fusion channel and translation therefore commute, so all
channel phases are one. It suffices to produce $(0,1)$ in sectors
generating the center, using multiplicative notation for momentum.
Here $0$ is a spectral threshold and need not be an eigenvalue.

Consider the summands of $I(\mathbf1)$, those with a vector
$\xi:\mathbf1\to FZ$. Normalize it to be an isometry. This is an
allowed charged tensor at a cut with **zero** intervening sites
in its own support. Embedding it in a larger interval uses (36)
of Evans. For $n$ sites of separation write

$$
       a_n=\langle \xi\otimes\Omega,U_Z^n(\xi\otimes\Omega)\rangle .
$$

The sign convention for translation is immaterial once these real
coefficients are identified.

## A lower bound from two dual points

Use Evans, Lemma 10.4 and (38)–(39), with the two endpoint objects
both the tensor unit. For clarity, one can do the sewing directly
in this case. In the free finite strip place the two empty boxes on
the dual lines between sites at time zero. Remove a small disk about
each, crossing no strand. This leaves an annulus with unmarked
boundaries. A loop separating the disks changes the shading,
so there are $2r$ such loops. A contractible circle contributes
$\delta$, and a pair of separating circles acts by $C_+^* C_+$
on the positive zero space. The endpoint bend has unit norm.
Thus the estimator, after division by the original loop value, is

$$
       \left(\frac{\mu_Z^2}{\delta^2}\right)^r
                  \quad\text{with value one for }r=0,
$$

by Evans §10.1 and Proposition 10.1. This also covers $\mu_Z=0$.
In particular it is nonnegative. Whenever the two points are
connected by a dual path no loop separates them. At fixed $n$
the ground-state limit therefore bounds $a_n$ below by the plane
probability of that connection.

This probability is at least $c n^{-\alpha}$ for some $c,\alpha>0$.
Here are details so no exponent formula is needed. Put dyadic
squares of radii $R,2R,\ldots,R_{\max}$ around each point, with
$R$ a large fixed integer and $R_{\max}$ between $4n$ and $8n$.
For each radius $r$ require a surrounding dual circuit in the
annulus of radii $r,2r$, made by crossing four overlapping rectangles.
Also require a horizontal dual crossing from the center line to
distance $5r$ in the band of half-height $r/2$. At the innermost
scale keep the central vertical dual segment intact over this band.
This costs a fixed positive probability, by suppressing bridges
there. The first crossing joins the segment to its circuit, each
later crossing joins consecutive circuits, and the last crossing
from the second center passes through the outer circuit of the
first. All crossings have a fixed lower probability by
[buffered box crossing](crossings.md). All events are decreasing
in the primal configuration. Positive association multiplies
these $O(\log n)$ lower bounds. One may work in a much larger
finite strip first.

The [spectral filter](propagation.md) now gives $(0,1)\in S_Z$
for every such $Z$. This is a lower bound on the *charged*
correlation. The decay argument of Evans, Proposition 11.1,
has the different purpose of excluding absorption.

## Generating the other charges

For $k\ge3$,
$FI(\mathbf1)=\bigoplus_b \bar b b$ contains both the unit and
label $2$, since $2\otimes2$ contains $2$. The latter generates all
even labels. Thus a fixed power of $FI(\mathbf1)$ contains every
simple of $\mathcal C$. By the projection formula

$$
 I(\mathbf1)^{m+1}\simeq I\big((FI(\mathbf1))^m\big).
$$

Indeed $I(FW\otimes V)\simeq W\otimes I(V)$ by adjunction and
rigidity. Every simple $Z$ therefore occurs in a power on the left,
since $\mathrm{Hom}(FZ,(FI(\mathbf1))^m)$ is then nonzero.
This proves (1) by the joint addition rule.

For $k=2$ the even category is the parity-graded category, with
$Y=0\oplus1$ in bit notation. The nontrivial summand at the empty
cut has underlying bit zero and sign half-braiding. Its coefficient
is the parity string of Pauli $Z$'s by (36). Use also the charge of
underlying bit one with trivial half-braiding. The tensor interchanging
the two bits with the extra charge attached has translation
coefficient $\omega(X_0 X_n)$ in Pauli notation. These coefficients
are equal to the string coefficients by Kramers–Wannier invariance
[Evans, Remark 11.5](https://arxiv.org/abs/2611.27892).
Hence both charges are soft at momentum one. They generate all
four sectors. This extra step matters because the induction argument
alone misses the second generator.

The proof of (1) uses only the state, positive energy in the sectors
and the periodic finite-range dynamics in the observable algebra.
It still gives equality for another such interaction with the same
ground state, using the common period and taking $n$ along that
progression. The explicit velocity requires the specified interaction.
