# Changing a charge at no energy cost

Imagine an excitation with energy $E$ and momentum $q$. Far to its
left prepare a charge $Y$ at arbitrarily small energy and momentum
approaching $p$. Fuse the two, selecting one possible outcome $Z$.
Two questions arise. Does the chosen outcome survive? Can this
procedure miss part of the spectrum of $Z$?

[The moving cup](charged.md) answers the first question. The second
turns on a finite graph and rotations of a circle.

## Statement

Use the hypotheses and notation of [the channel calculation](charged.md).
Use one common period fixing the simple classes. Choose a lift $s_Y$
of this shift on each simple correspondence and the ordinary shift
on the unit. This gives unitaries
$U_Y(y\otimes\xi)=s_Y y\otimes U\xi$ commuting with $K_Y$, by the
formula for the generator on its core. Write

$$
 S_Y\subset [0,\infty)\times\mathbb T,\qquad
 S_Y(E)=\{p:(E,p)\in S_Y\}
$$

for their joint spectral support and its section at $E$. We write
momenta as phases, so addition of momenta is multiplication.

Take a coisometry $f:YV\to Z$ with
$s_Z f=\chi f(s_Y\otimes s_V)$. There is an orthonormal basis of
such channels. Indeed conjugation by the shifts acts unitarily on
the multiplicity space, where the inner product is given by $fg^*$
in the simple output. Then

$$
 \begin{aligned}
  p\in S_Y(e) &\implies \chi p\, S_V(E)\subseteq S_Z(e+E),\\
  p\in S_Y(0) &\implies \boxed{\ \chi p\, S_V(E)= S_Z(E)\ } .
 \end{aligned}                                                  \tag{1}
$$

Both assertions hold at every energy. Equality is of closed sets.
There is no identification of spectral measures, multiplicities or
normalizable eigenvectors. Multiplying the lifts by phases changes
the origin of momentum and the factors $\chi$ consistently. One may
invert all momenta to use the opposite convention for the shift.

## Why a rotation into is a rotation onto

First use simultaneous approximate eigenvectors at $(e,p)$ and
$(E,q)$. They may be taken in the local core. The spectral theorem
gives arbitrarily small joint residuals, and graph norm approximation
preserves this since the shifts are bounded. After separating the
vectors $x,v$ by $j$ periods and applying $f$, the norm tends to
$\sqrt{d_Z/(d_Yd_V)}$ for unit inputs by (1) of
[the calculation](charged.md). The energy residual is treated there.
The shift residual, before applying $f$ and multiplying by $\chi$,
is the sum

$$
    s_Y^j(s_Y x-px)\otimes s_V v +
                       p\,s_Y^j x\otimes(s_V v-qv).
$$

Each term after projection has limiting norm bounded by the same
positive factor times the input error. Taking the separation large
and then the errors small proves the inclusion.

For $e=0$ fix $Y,p$ and draw an arrow $V\to Z$ for each
$Z\subset YV$. Give this arrow weight $d_V N_{YV}^Z d_Z$.
At each vertex $V$ the total arriving and departing weights are
both $d_Y d_V^2$, by rigidity and the dimension equation. Therefore
**each arrow lies on a directed cycle**. Otherwise the set reachable
from its target has inflow but no outflow.

Choose any channel at the other steps of a return path. At fixed
energy each step rotates a closed set into the next one. Going
around the cycle rotates the starting set into itself. All positive
powers of this last rotation do the same. Its inverse is a limit of
such powers by compactness of the circle. Consequently the composite
is onto. Since all the rotations are injective, each step is onto,
including the particular channel chosen first. This proves (1).

## Consequences

Call $Y$ soft if $S_Y(0)$ is nonempty. This includes a zero threshold
in continuous spectrum because the momentum space is compact.
Soft simples generate a fusion subcategory consisting entirely of
soft simples. Fusion follows from (1), and a dual occurs in a power
by [finite return](intervals.md). Taking the spectator to be the unit
gives $S_Y(E)=p\,S_{\mathbf1}(E)$ for any $p\in S_Y(0)$, using the
unit channel. In particular the soft momenta are a coset of the
closed subgroup $S_{\mathbf1}(0)$.

For instance if a Fibonacci charge $\tau$ is soft and the channel
phases are one, then $\tau\tau=\mathbf1+\tau$ gives
$p S_\tau(E)=S_\tau(E)=S_{\mathbf1}(E)$ at every energy.
Even though the charge has no inverse, it cannot add a new piece
to the spectrum or remove one. [A family with every sector soft](tlj_sectors.md)
uses the same argument.
