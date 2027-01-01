# Which charges suffice for a particular theory?

The [worst-case counts](finite-shift-probes.md) concern verifying a
proposal by upper bounds on the lightest twisted energies, given
a matching of the marked shift bulk. Here is an exact criterion for
an individual proposal and a chosen list of reference charges.

Two independent ambiguities can defeat the experiment.

1. **A real change of metric.** Check a finite set of linear conditions
   on a matrix. If a solution exists, the competing metrics can be
   arbitrarily close.
2. **A change of integral lattice.** Keep the metric fixed. Change the
   way the unmeasured chiral directions are joined to the measured
   ones. Only finitely many isomorphism classes need to be compared.

These conditions work for rational and irrational compact bosons.
In particular, for a rational theory one can always take the probes
purely chiral in a search for the smallest list.

## Precise statement

Fix the charge lattice $L$, the pairing $B$, the energy form $Q$,
and a list of charges $x_i$. Put $W=\operatorname{span}_{\mathbb Q}
\{x_i\}$ and $T=W^{\perp_B}$ in $V=L\otimes\mathbb Q$.
To test a charge at order $n$, use its label $[x_i]\in L/nL$
and the upper bound $Q(x_i)$. One can choose $n$ so all these
bounds are the true minima. Indeed a nonzero difference $nz$ has
length at least $n$ times the shortest nonzero lattice length. Make
this larger than twice the longest tested length.

**Criterion.** The list certifies the full oriented theory at some
finite order if and only if both tests below pass.

* There is no real infinitesimal isometry of $B$ changing $Q$ to
  first order and strictly lowering the cost of every tested charge
  it moves.
* Every lattice obtained by local isometries fixing $W$ pointwise
  is carried to $L$ by a rational isometry preserving $B,Q$. Use all
  local isometries with ordinary marked bulk data. If the extra
  determinant sign is checked, use just those of determinant one.

In the second test, “local” means at a prime, as defined below.
The final rational isometry is free to move the probes. The experiment
asks whether the theory is identified up to isomorphism.

If either test fails, one competing candidate can pass simultaneously at
**every** finite order, coherently under reduction, with thresholds
$Q(x_i)$. If both pass, select independent columns from the list
spanning $W$ and let $\Delta$ be the absolute determinant of their
signed Gram matrix. It is positive. One can take any
$n>2\max_i Q(x_i)$ divisible by $4\Delta^3$. Increase the order further if needed to
make every probe minimizing. In particular **one order is enough** even when optimizing over experiments at several orders.
Indeed, start with any successful experiment and choose a minimizing
lift of each measured label. These lifts must pass both tests.
They certify at a common large order using at most as many readings.

## The real test

In energy-orthonormal coordinates the matrix of $B$ is
$S=\operatorname{diag}(I_d,-I_d)$. Look for a real matrix $K$ with

$$
 K^T S+S K=0,\quad K+K^T\ne0,\qquad
 K x_i=0\ \text{or}\ x_i^T K x_i<0\quad\text{for each }i.
$$

This is a finite linear feasibility question. Branch on which
vectors are fixed and on a nonzero entry and sign of $K+K^T$.
By homogeneity strict inequalities can be scaled to unit margins.
In fact one may restrict to symmetric off-diagonal $K$, by the
converse argument below.

A solution gives spin isometries $E_t=(I+tK)(I-tK)^{-1}$ for small
positive $t$. Fixed probes are unchanged. For $z=(I-tK)^{-1}x$,

$$
 Q(E_t x)-Q(x)=4t z^T K z.
$$

The other costs decrease. The metric changes, so small $t$ gives
inequivalent candidates by local finiteness of the integral orbit.

Conversely suppose a different compatible energy $R$ passes on this
same real space. Write its left-right sign change as $S'$ so that
$R(x)=B(S'x,x)$. Both sign changes are self-adjoint for $B$.
Take the commutator $K=SS'-S'S$, which is skew for $B$ and symmetric
for $Q$. For every tested $x$,

$$
 x^T K x=R(x)-R(Sx)\le 0,
 \qquad R(x)+R(Sx)\ge 2B(Sx,x)=2Q(x).
$$

Equality in the first relation forces equality throughout and hence
$S'x=Sx$ by the equality case of the second. Thus $Kx=0$.
If the commutator vanished, the second inequality would give
$R\ge Q$ everywhere. Interchanging the forms gives $Q\ge R$,
a contradiction.

By the [missing-direction argument](finite-shift-probes.md#a-missing-direction),
passing this test forces $T$ to lie in one chiral space. Thus $T$
is definite or zero, $W$ is nondegenerate, and all complementary
directions have the same chirality.

For rational proposals there is a shortcut. When $T$ is purely right,
$W$ contains the whole left space and the remaining right directions.
Use integral multiples of a rational chiral basis of $W$ as probes.
Each saturates the spin bound, forcing every passing metric to have
the same left space and hence the same right space. The real test
then passes. Exchanging left and right treats the other case.
This replacement uses no more probes and leaves the arithmetic test
unchanged.

## The arithmetic test

Write $L_p=L\otimes\mathbb Z_p$. For each prime choose an isometry
$g_p$ of $B$ on $V\otimes\mathbb Q_p$ fixing $W$ pointwise,
with $g_pL_p=L_p$ at almost all primes. These are exactly the
independent orthogonal transformations of the missing space $T$.
Form

$$
 M=\{u\in V:u\in g_pL_p\text{ at every prime }p\}.
$$

Indeed choose an integer $a>0$ such that
$aL_p\subseteq g_p L_p\subseteq a^{-1}L_p$ for all $p$.
The Chinese remainder theorem on $a^{-1}L/aL$ gives a full lattice
$M$ with precisely those localizations. Evenness and unimodularity
are local conditions. Thus $M$ with $B,Q$ is another torus theory.
Here one uses the standard classification of indefinite even
unimodular lattices, which identifies its spin lattice with $d$
hyperbolic planes.

All the $x_i$ lie in $M$. Reducing the $g_p$ at prime powers and
combining by the Chinese remainder theorem identifies the marked
shift data at every order while fixing each tested charge. Its cost
is unchanged and the minimum can only decrease. If every $g_p$ has
determinant one, the finite matchings have consistent sign in oriented
integral bases of equal covolume. This proves the obstruction.

### From a single order to local isometries

Suppose the real test passes. Consider a passing candidate with
lifts $y_i$ of the matched labels costing at most $Q(x_i)$.
The [large-order estimate](finite-shift-probes.md#why-large-order-helps)
gives exact equality of the signed Gram matrices. The chosen
independent columns therefore map isometrically to a nondegenerate
subspace. Its orthogonal complement is definite or zero by the
signature. Every remaining $y_i$ differs from the forced linear
combination by a vector in that complement of square zero. Thus the
whole list matches.

Extend this isometry over $\mathbb Q$ by Witt's extension theorem.
Here one can simply diagonalize the nondegenerate probe space and
move successive vectors of equal nonzero norm by reflections.
For vectors $u,v$ of equal nonzero norm, at least one of $u-v,u+v$
has nonzero norm. Reflection in the first takes $u$ to $v$,
and reflection in the second takes $u$ to $-v$, corrected by a
reflection in $v$.

Transport the candidate back to $V$. Its probes are now exactly
$x_i$ and its positive form is $Q$ by the real test. Denote its
lattice by $M$. It remains to produce the local isometries above
from the finite matching. The following argument fixes the size
of the required order.

**Good primes.** If $p$ does not divide $n$, the chosen Gram
matrix is unimodular over $\mathbb Z_p$, and $p$ is odd. Start
with any integral spin isometry $L_p\to M_p$, available since the
two spin lattices are hyperbolic. Diagonalize the probe lattice
over $\mathbb Z_p$ using vectors of unit norm. This is possible
by polarization modulo $p$ and induction. Apply the successive
reflection construction to align the probes. One of $u\pm v$ has
unit norm since the sum of the norms is $4B(u,u)$. All corrections
are integral. If $T\ne0$, reflection in a unit vector of the
unimodular complement allows either determinant.

**Primes dividing the order.** Write $e=v_p(n)$,
$\delta=v_p(\Delta)$, $b=v_p(2)$. Then $e-b>2\delta$.
First lift the given matching modulo $p^e$ to a spin isometry
$F:L_p\to M_p$. Iterate the
[bulk lifting lemma](finite-shift-defects.md#the-full-marked-bulk-behind-the-phase)
at orders $p^e,p^{2e},\ldots$. The limit preserves the quadratic
form, including at two.

In integral coordinates on $M_p$, let $X$ be the matrix of the
$F$-images of the independent probes and $Y$ that of the desired
images. Both have Gram matrix $G$, and $X\equiv Y\bmod p^e$.
Write $*$ for the adjoint with the spin form on the ambient
space and the identity on the column index. Set

$$
 V_0=(X+Y)/2,\quad D=(Y-X)/2,\quad
 P=(V_0^*V_0)^{-1}V_0^*.
$$

Here $V_0$ is integral, $D$ is divisible by $p^{e-b}$ and
$V_0^*D=-D^*V_0$. Since $V_0^*V_0=G-D^*D$, its determinant has
valuation $\delta$. Thus $p^\delta P$ is integral. The operator

$$
 K=DP-P^*D^*-P^*(V_0^*D)P
$$

is skew-adjoint, satisfies $K V_0=D$ and has entries divisible
by $p$. Consequently $(I+K)(I-K)^{-1}$ is integral, orthogonal,
has determinant one and sends $X$ to $Y$. For the determinant,
$I+K$ and $I-K$ are adjoints. Composing with $F$ gives the required
map fixing $W$.

With the determinant condition, all these local signs at primes
dividing $n$ agree. The congruence at two distinguishes the two signs since
$4\mid n$. The integral bases used for $L,M$ have the same absolute
determinant by unimodularity, so changing to ambient coordinates
contributes a single global sign. Match that sign also at the good
primes. If the common sign is negative, compose on the left at
**all** primes with the same rational reflection in $T$. This only
changes $M$ by a rational isometry preserving $B,Q$, since $T$
is purely chiral. If $T=0$ all ambient maps fixing $W$ are already
the identity. This proves the criterion.

### Why only finitely many classes occur

Let $P$ be the lattice of the chosen independent probes. It has
absolute determinant $\Delta$. For any resulting $M$, the saturation
$M\cap W$ lies between $P$ and its dual. There are only finitely
many possibilities. Its orthogonal complement $M\cap T$ in $M$ is
definite and has the same absolute determinant as $M\cap W$, by
unimodularity and primitivity. In detail, restriction sends $M$
onto $(M\cap W)^*$ with kernel $M\cap T$, since a functional on
a primitive sublattice extends integrally. Interchange the two
sides to compute the same gluing index.

There are finitely many definite integral lattices of a given rank
and bounded determinant up to isometry. For example choose shortest
successive independent vectors. Their squared lengths are at least
one and their product is bounded by the determinant times a constant
depending only on the rank, by the
[volume bound](finite-shift-bounds.md#stability-under-errors-in-the-sector-energies).
This gives finitely many Gram matrices and finite-index extensions.
The possible gluings are subgroups of finite discriminant groups.
An isometry of the complementary lattice preserves $Q$ there because
$Q=\pm B$ on $T$. Extending by the identity on $W$ preserves $Q$
on the whole space.

Thus one can enumerate these possibilities and check the finite
matching at the displayed order, with the probes fixed. Even the
isomorphism comparison is finite, since a bound on the energies of
the images of a basis leaves finitely many choices. For arbitrary
real inputs, this is a statement with exact comparisons of real
numbers.

## A circle, including irrational radii

Here the criterion gives a short rule one can use by hand. With
ordinary marked bulk data, a **single upper bound** suffices exactly
at rational squared radii $a/b$ in lowest terms where $ab$ has at
most one distinct prime divisor. Otherwise two upper bounds are
necessary and sufficient. With the determinant sign, every rational
circle admits one.

Indeed a single probe that works has to minimize at a purely chiral
charge. At any other nonzero minimizing lift one can decrease its
energy by changing the radius. A chiral charge forces rationality.
The primitive left charge $(a,b)$ costs $2ab$ and has spin $ab$.
Choose $n>4ab$ divisible by $ab$. A passing lift has the same spin
and is purely left-moving. Its coordinates are coprime since at every
prime dividing their product the label is primitive. Hence its radius
is obtained by splitting the prime powers of $ab$ between numerator
and denominator. For at most one prime the only possibilities are
the original circle and its dual.

All such splittings really can occur. To match $(a,b)$ to $(c,d)$
with $cd=ab$ and both pairs coprime, work at each prime separately.
When $a$ and $c$ have the same valuation use
$\operatorname{diag}(c/a,a/c)$. Otherwise exchange the two source
coordinates and then use $\operatorname{diag}(c/b,b/c)$.
These maps are integral at the given prime and preserve $mw$.
They work for every multiple of the chiral charge, including when
other representatives tie for the minimum. Conjugating by a change
of sign of winding treats right-moving charges. This proves necessity.
For example $15$ and $5/3$ survive the same single chiral test.

**Exact readings have different costs.** If the experiment may reject
a lower energy, *one* exact reading suffices for every circle.
Use $(1,1)$ at $n>2(R^2+R^{-2})$. The measured energy is
$R^2+R^{-2}$ and forces the spin to be exactly one. The only integral
possibilities for the lift are $\pm(1,1)$. The energy then determines
the squared radius up to inversion.

## When six identical circles differ from five

At the product of $d$ self-dual circles with no antisymmetric
background, the minimum number of upper bounds for $1\le d\le8$ is
$\max(d,2d-5)$ with either marking. In particular six circles
already require seven readings. Here is the obstruction in binary
arithmetic.

Use $(u,v)=((m+w)/2,(m-w)/2)$. The pure lattices are $\mathbb Z^d$
with signed Gram matrices $\pm2I_d$, and the gluing is $2u\equiv
2v\bmod2$. Take all left basis charges as probes. If $d>5$ also
take the first $d-5$ right ones. The remaining transformations act
on a right coordinate space of dimension $h=\min(d,5)$.

After any local changes in that space, the corresponding pure
lattice, with pairing divided by $-2$, is positive integral
unimodular of rank $h$. It must be the standard lattice. Indeed
a Euclidean lattice of rank $h$ and shortest squared length $m_0$
has squared covolume at least
$m_0^h(3/4)^{h(h-1)/2}$. Project perpendicular to a shortest vector
and subtract the nearest integer multiple of that vector to bound
the next projected minimum below by $3m_0/4$. Induct. At $h\le5$
unimodularity gives $m_0\le (4/3)^{(h-1)/2}<2$. Split off a unit
vector and repeat.

The remaining gluing is an automorphism of the binary quadratic
group on $h$ coordinates, $q(z)=\operatorname{wt}(z)/4\bmod1$.
Every column has weight one modulo four. A column of weight five
would be the all-ones vector and could not be orthogonal modulo
two to any other odd column. Hence the gluing is a permutation
and lifts integrally. The criterion gives the upper bound.

At least $d$ probes are necessary. For $6\le d\le8$, suppose at
most $2d-6$ probes are used. After the real test, $T$ is purely
chiral, say right-moving, of dimension at least six. The reduction
modulo two of $T\cap\mathbb Z^d$ has dimension at least six by
primitivity. It contains a vector of weight six.

To see this, pad the parity checks with zero rows to get $d-6$ rows.
At $d=6$ take all positions. At $d=7$ omit a position equal to the
sum of all binary columns, which exists since seven is odd. At $d=8$
omit a pair summing to the total in $\mathbb F_2^2$. If the total is
zero use a repetition. With at least three distinct columns their
pair sums cover all nonzero values, and with only two distinct columns
a nonzero total is their sum.

For an integral lift $v$ of that weight-six vector, $v^Tv=2\bmod4$.
The reflection at two is integral and reduces to $I+vv^T$. A column
in the support has weight five, so the new gluing cannot come from
signed permutations of the pure lattices.
At every odd prime choose a reflection in a vector of $T$ of unit
norm. Such a vector exists, since the reduction has dimension at
least six, greater than $d/2$, and cannot be totally isotropic.
These reflections preserve the original local lattice since two is
invertible. Thus the signs can all be negative, so even the extra
determinant condition is met. This proves the lower bound.

## Scope of verification

[The necessity of descent](../../TNLean/Algebra/ChargeMetric.lean)
and [its realization by a Cayley transform](../../TNLean/Algebra/ChargeDeformation.lean)
are proved in Lean, including the equivalence with a competing
compatible metric on a fixed finite-dimensional real space. The
[bulk lifting step](../../TNLean/Algebra/ChargeBulk.lean) is also
formalized at every finite order. The passage to local lattices,
the test for gluings, the order bound and the sharp counts here are
mathematical proofs in these notes.
