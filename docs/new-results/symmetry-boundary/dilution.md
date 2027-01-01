# Diluting a chain while keeping a pure vacuum

This is the change of inner state used in
[the path construction](joining.md). Work with a unitary fusion
category, a finite site $Y$ containing every simple and a pure
translation-invariant state $\eta$ on its observable chain. Assume
positive finite-range terms annihilate it and have just one common
zero vector in its GNS representation, up to scale.

On $\mathbf1\oplus Y$ we give a continuous family from all blanks
to all active sites carrying $\eta$, with the same three properties.
The terms can be chosen **independently of the density**. There is
no assertion about other representations. In particular one must
not infer a finite-dimensional space of ground states across all
representations from this construction.

## Keep the active sites in order

For the moment use the algebra $D_0$ conserving the number of
active sites. It is the fixed algebra under the circle action
multiplying the active summand by a phase. Each occupation word
$w$ on $n$ sites has a corner identified with the chain of
$m=|w|$ active sites by deleting the units. For density $p$
between zero and one put
$$
   \omega_p^0(O_{w,w'})=p^m(1-p)^{n-m}\eta(O_{w,w'}),
                          \qquad |w|=|w'|=m .                 \tag{1}
$$
Here on the right delete the blanks in source and target.
This is positive by the all-ones matrix in each count and
consistent under adding sites by translation invariance.
The occupations are independent Bernoulli variables.

Use the positive penalty for antisymmetry under the nearest-neighbor
exchange of $10$ and $01$. The exchange is the identity on $00,11$.
It never changes the order of the active objects. Include each
original term on its all-active block, zero elsewhere.
The state (1) kills all terms. It clusters for translates of two
fixed-algebra local operators. Indeed the number of active sites in
the intervening interval tends to infinity in probability. Conditional
on that number the active expectations are those of two operators
at the corresponding separation in $\eta$. Purity and locality give
clustering in $\eta$ by weak scalar convergence of translates.
Thus in the cyclic representation of (1) all fixed-algebra local
observables converge weakly to their expectations under translation,
by commuting through a local preparation.

We spell out why exchange invariance is strong here. In the cyclic
representation of (1), or of any extension to the full algebra,
the occupation law of any vector is absolutely continuous with
respect to the product law. For local preparations this follows
outside their support by commutation, and on the support all patterns
have positive probability. Pass to norm limits. A unit vector fixed
by every exchange must then have the original product law by the
Hewitt–Savage zero-one law applied to the density.

For this vector read off a conditional state on the ordered active
chain, labeling the first active site on the right of a fixed cut by
$1$. There are infinitely many sites on both sides almost surely.
For a finite block of active labels, take the sum over their possible
positions of the operator on those sites with the intervening units,
on the corresponding occupation projections. These are bounded
orthogonal sums in the weak closure. They commute with occupation
tests. Conditioning their matrix elements on the occupation sequence
gives a state for almost every sequence, by positivity and
consistency on a countable dense family of local tests.

Permuting any finite number of occupations separately on the two
sides of the cut does not change the labels or the acting operator.
Exchange invariance and the same zero-one law on the two halves
therefore make the conditional state constant almost surely.
The exchange across the cut on $10$ changes the labeling by one.
Since this event has positive probability, the constant active
state is translation invariant. Equal-count off-diagonal tests
are reduced to diagonal ones by a finite sequence of exchanges on
the input. Thus the restriction to $D_0$ of any such vector state
is translation invariant. In the cyclic space of (1) this gives
exactly (1), by the weak convergence above. In particular (1) is
pure on $D_0$. A nontrivial commutant projection applied to the
cyclic vector would produce the same state after normalization,
forcing the projection to be scalar by cyclicity.

## Recover a coherent phase

It would be wrong simply to average over phases on the full chain.
For example that can turn a coherent product state into a mixture.
We show that all extensions of (1) are invariant under one common
translation combined with a circle rotation. A fixed spatial change
of phases will remove that rotation.

Let $D_l$ consist of elements of gauge degree $l\in\mathbb Z$.
Use the GNS representation of the gauge average of (1), with
vacuum $\Omega$ and orthogonal spaces
$V_l=\overline{D_l\Omega}$. The average means composition with
the circle expectation onto $D_0$. The spaces span by local Fourier
expansion. Each nonzero $V_l$ is irreducible for $D_0$. Indeed,
for $v\ne0$ in it some $b\in D_l$ has $b^*v\ne0$ in $V_0$.
Then $D_l D_0 b^*v$ spans densely in $V_l$ by irreducibility on
$V_0$, and is contained in $D_0 v$.

Whenever $V_l$ is equivalent to $V_0$, take a unitary intertwiner
$u:V_0\to V_l$. The prescription
$$
                  R_l(b\Omega)=b u\Omega
$$
is isometric, since distinct degrees stay orthogonal and inner
products within each degree use only $D_0$. Its range contains
$V_l$ and hence $V_0$ by applying $D_{-l}$ and $D_0$, so it is
unitary. It commutes with the full algebra and shifts the degree
by $l$. Such a unitary is unique up to phase by its action on
$V_0$. Consequently the possible degrees form a subgroup and
conjugation by the translation implementer on the averaged space
acts on $R_l$ by a character. Write the character as $z^l$
by taking a root on a generator.

For any extension $\psi$ the pairing
$a\Omega,b\Omega\mapsto\psi(a^*b)$ for
$a\in D_0,b\in D_l$ is bounded by the product of the vector
norms by Cauchy–Schwarz. It gives a $D_0$ intertwiner. Thus it
vanishes for inequivalent degrees and otherwise is a scalar
multiple of $\langle R_l a\Omega,b\Omega\rangle$. Taking $a=1$
shows that **every** extension is invariant under translation
combined with a common gauge phase (choose the inverse if required
by the translation convention).

Choose an extreme extension at $p=1/2$, which is pure since
(1) is pure. To pass to any $0<p<1$, multiply the value on a
local matrix element $O_{w,w'}$ by
$$
      (2p)^{(|w|+|w'|)/2}
              (2(1-p))^{n-(|w|+|w'|)/2}.                    \tag{2}
$$
This is positive by diagonal conjugation. For consistency note
that adjoining a test for one active site anywhere to the right
of the support of any local operator multiplies its expectation
by $p$ in **any** extension at density $p$. Exchanges make the
expectation independent of the position, so average over positions
and use the vanishing variance of the sample mean. The left end
works identically. This proves consistency of (2) and of its
inverse, hence an affine bijection of extension sets. It intertwines
translations and rotations, so one phase works for all densities.
The chosen extensions are pure and locally continuous. At the
endpoints only the all-blank or all-active corner survives by
Cauchy–Schwarz.

Conjugate by on-site phases in geometric progression with the
ratio chosen to convert the combined translation into ordinary
translation. This local change acts on the exchange term by a
constant relative phase and leaves all-active tests unchanged.
The states are now translation invariant. Finally, in each full
cyclic space a common zero vector would, before the phase change,
give a translation-invariant restriction to $D_0$ by the occupation
argument. Weak scalar convergence for the pure state after the
phase change identifies that restriction with (1), since combined
translation on $D_0$ is ordinary translation. Every extension of
(1) is invariant under the combined translation. Apply weak scalar
convergence once more, now to all local observables. The vector
gives the original pure state, hence lies on the vacuum line.
At the endpoints there are only finitely many minority sites
almost surely in any vector state by local density. Their finite
permutation-invariant law is concentrated on the empty set.
The remaining kernel is the old one on the all-active subspace
or the single all-blank vector. This completes the construction.
