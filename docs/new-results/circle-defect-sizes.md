# The possible sizes of a common symmetry bulk

Two fixed circles can agree on their invariant fields at some
bulk sizes and fail at others. Here is a rule involving only two
numbers.

For every rational number among $S/R$ and $SR$, reduce it to $p/q$
and write down $pq$. **The allowed sizes are exactly the positive
integer multiples of at least one number written down.** If both
numbers are irrational, no size works.

Size means total quantum dimension of the bulk, equivalently global
dimension of the finite symmetry category. Under the
[circle hypotheses](circle-defect-classification.md#the-experiment),
the rule holds for each of these requests, in increasing order of
information.

* The joint Virasoro spectra of the invariant sectors agree.
* The invariant fields match with their products.
* The invariant fields match and the braided bulks and all gapless
  sector series match, after forgetting which gapped boundary was used.

Use the physical invariant algebra for the second request and the
[annular sewing action](circle-defect-sectors.md#transporting-every-gapless-sector)
for the third. The realizations below use only ordinary shifts.
Necessity allows **any** finite full subcategories on the two
circles, including noninvertibles and enhanced symmetries. The
two categories are not required in advance to have the same size.

For example at squared radii $6$ and $3/2$ the two numbers are
$2$ and $3$. There is a match at sizes two, three and four, none
at five, and two constructions at six. At squared radii $6$ and $24$
the two numbers are $2$ and $12$, so precisely the even sizes work.

## Realizing every allowed multiple

For the ratio or product in question, take the
[charge map](circle-defect-lines.md#the-comparison-interfaces) $M$.
Its integral domain $K_M$ has index $pq$. For a multiple $t pq$,
choose a rectangular sublattice $L$ of index $t$ in $K_M$. The
annihilators of $L$ and $M L$ have order $t pq$ on the respective
circles. Their invariant vertex products agree, including the
standard phase correction for opposite current signs. The map
is an isometry for spin and both chiral energies, so it identifies
the two discriminant groups and all the coset sums on $L^*/L$.
These are the full sector vectors for the two shift families.
This proves sufficiency. Equivalently use the interface transport.

## What a common spectrum forces

Write $d$ for the common size. It is automatically the same on
both sides. In fact the [invariant projector](circle-defect-lines.md#one-generic-primary-tests-common-invariant-fields)
has high-temperature fraction tending to $1/d$. All terms except
the identity have zero vacuum overlap. The unprojected partition
functions have ratio tending to one by ordinary modular invariance
and a unique vacuum. Thus equality of projected spectra forces the
two sizes to agree.

All these sizes are integers. This follows from the classification
of simple line dimensions in the [bulk proof](circle-defect-bulks.md)
and [enhanced case](circle-defect-rotations.md). We already know
that at least one of the two rational relations holds. We now
strengthen this to **divisibility**.

### A single charge can test many sublattices

On a circle away from radius one a pointed family has a subgroup of
shifts $D$, possibly extended by a coset of reflections. Put
$L=D^\perp\subset\mathbb Z^2$. Its index $|D|$ divides $d$.
Every nonzero $x\in L$ gives an invariant Virasoro primary of the
same weights as its charge ground state. If there is a reflection,
take the fixed combination of $x$ and $-x$. For a regular charge,
both chiral momenta are nonintegral. The other circle must then
realize this primary by a genuine charge match, so

$$
 x\in K_M \quad\text{for one of the available maps }M .
$$

There are at most two different lattices $K_M$, each rectangular.
Here is a useful elementary observation. Given any finite list
of rectangular sublattices, there is a single $x\in L$ that belongs
to one of them if and only if that sublattice contains **all** of
$L$, simultaneously for every member of the list.

Here is a construction. Let $a_0,b_0$ generate the two coordinate
projections of $L$. Pick $x=(a_0,e b_0)$ and $y=(c a_0,b_0)$ in
$L$. Let $u$ be the product of all relevant primes **not** dividing
$e$. Use the single vector

$$
        x+u(y-cx)=(a_0, b_0(e+u(1-ec))).
$$

The last factor is a unit at every relevant prime. Modulo a prime
dividing $e$ it is $u$, and at the other primes it is $e$. Thus
the two divisibility tests on this one vector give precisely the
tests on the two projections of $L$. We can still add any sufficiently
divisible horizontal period. See the
[Lean construction](../../TNLean/Algebra/ChargeWitness.lean).

If $R$ is irrational, choose this witness to be regular. At fixed
winding only two momentum values need to be avoided. If $R=p/q$
is rational in lowest terms, a charge is exceptional exactly when
it belongs to

$$
                   E_R=p\mathbb Z\oplus q\mathbb Z .
$$

Indeed $(m q^2\pm w p^2)/(pq)$ is integral exactly on that lattice.
Add $E_R$ to the finite list. Unless $L\subset E_R$, the same
witness is regular. In all these regular cases a $K_M$ contains
$L$, so its index divides $d$, as required.

### When the radii are irrational

If one radius is irrational so is the other, by the rational
relation. If either family is pointed the preceding argument
applies. Otherwise both squared radii are nonsquare rationals.
Put $R^2=a/b,\ S^2=a'/b'$ in lowest terms and
$N=ab,\ N'=a'b'$. Every nonpointed family on the first circle
has global dimension divisible by $N$. Its invertibles include
the $N$ absorbed shifts and its other simples have squared
dimension $N$. The same holds for $N'$ on the other side.

Let $d_+$ and $d_-$ be the numbers written down for $S/R$ and
$SR$. At a prime where the two squared radii have valuations
$\alpha,\beta$, the valuations of $d_+,d_-$ are
$|\beta-\alpha|/2,\ |\beta+\alpha|/2$. Their sum is
$\max(|\alpha|,|\beta|)$, so

$$
               d_+ d_-=\operatorname{lcm}(N,N').
$$

Both numbers therefore divide $d$ in the remaining case.

### When the radii are rational

Write $R=p/q,\ S=p'/q'$ in lowest terms and $n=pq,\ n'=p'q'$.
At each non-self-dual radius we may assume either a nonpointed
family or a pointed family with $L\subset E_R$, since all other
cases were settled by the regular charge. In either case the family
contains the shifts $E_R^\perp$ by the
[rotation proof](circle-defect-rotations.md#transport-to-radius-one)
or by duality of finite subgroups. Transport the two families to
radius one. At radius one itself use identity transport.

The resulting groups $H,H'\subset G=SO(4)$ have order $d$ and
contain the cyclic groups $K=C[q]\times C[p]$ and
$K'=C[q']\times C[p']$ respectively, in the notation
$C[m]\subset\mathbb R/\mathbb Z$ for the $m$-torsion. By
[invariant transport](circle-defect-sectors.md#transporting-invariant-fields),
the invariant spectra on the self-dual circle coincide.

Set
$$
 u=\gcd(p,p')\gcd(q,q'),\qquad v=\gcd(p,q')\gcd(q,p').
$$
By coprimality $uv=\gcd(n,n')$ and
$$
 d_+=nn'/u^2,\qquad d_-=nn'/v^2.
$$
If either $u$ or $v$ is one, the other denominator gives a size
dividing $\operatorname{lcm}(n,n')$, and this divides $d$.

Suppose both exceed one. They are coprime, so $n,n'\ge6$.
The two projections of $H$ to the rotation groups preserve the
two Cartan axes, since each contains an order-$n$ rotation.
We will show that $H$ contains a conjugate of $K'$.

The [self-dual decomposition](circle-defect-lines.md#the-enhanced-point)
contains every irreducible representation of $G$ once as a
multiplicity space of a distinct pair of Virasoro primaries.
Thus equality of invariant spectra gives equality of the averages
of every irreducible character over $H,H'$. These finite groups
meet precisely the same $G$-conjugacy classes, with the same
counts. For an elementary proof, write $x,y$ for the real traces
of the two $SU(2)$ lifts. The triple $(x^2,xy,y^2)$ determines
the lifts up to simultaneous sign and conjugacy. The characters
span the polynomials in this triple, by the triangular
$SU(2)$ character recursion. Interpolate on the finite set of
triples. In particular, a generator of $K'$ has a conjugate in $H$.

In fact the characters with indices $j+k\le2d$ suffice for this
last step. Choose a real linear functional separating the finitely
many triples. Its first $d$ power sums agree, so the two multisets
of size $d$ agree by Newton's identities. In
[ChargeRotation](../../TNLean/Algebra/ChargeRotation.lean) the
separating polynomial is $(x+t y)^2$. For each pair of different
triples at most two slopes $t$ are forbidden. Multiplication by
$x+t y$ raises or lowers a character index by one, which proves
the bound on the required indices.

An element of order $n'$ in each projection of this conjugate
cannot reverse either preserved axis. Axis reversals have order
two in $SO(3)$. Consequently the conjugate cyclic group lies in
the same shift torus. Its coordinates have the original orders
or are interchanged. Indeed conjugation carrying an order greater
than two between rotations around the same axis normalizes that
axis, so changes the signs in the two chiral Cartans. On shift
coordinates this is simultaneous negation or interchange, or
both. Thus $H$ contains $K$ together with $K'$ or with its swap.
The subgroup they generate has order $nn'/u$ or $nn'/v$. This
is divisible by $d_+$ or $d_-$ respectively and divides $d$.
This finishes the proof.

## If both families must contain a noninvertible line

For nonsquare rational $R^2,S^2$ in the same rational squareclass
one can say more. The possible sizes with both families nonpointed
are **precisely the multiples of $2\operatorname{lcm}(N,N')$**.
Here the hypothesis ensures both $d_+$ and $d_-$ are defined.

To see the extra factor of two, consider the current signs as a
grading. The identity part consists of a finite shift group $D$
containing the $N$ absorbed shifts. For each nonempty sign, all
the simple lines are a single orbit under $D$. For invertible
lines use their quotient. For noninvertible lines $X,Y$ of the
same sign, $Y X^\dagger$ is a nonzero sum of shifts, and a summand
$t$ gives $Y\simeq T_t X$ by reciprocity. Each sign therefore
contributes global dimension $|D|$, since the stabilizer order
is the squared dimension of a simple. The signs form a subgroup
of order two or four. Hence $2N$ and likewise $2N'$ divide $d$.

Conversely put $M=\operatorname{lcm}(N,N')=Nk^2=N'k'^2$.
To realize size $2Mt$, take on the first side the shift group
annihilating
$$
 L=\{(ka j,kb l): j,l\in\mathbb Z,\ j+l\equiv0\pmod t\}.
$$
Include also the standard duality line $Y$. The index of $L$ is
$Mt$. The duality swaps $j,l$, so it preserves $L$. A shift
annihilating $L$ passes through $Y$ as a shift still annihilating
$L$, by transposing the charge map on a real lift. Together with
$Y^2$ this proves closure and the two-sign count $2Mt$.
Replace $a,b,k$ by $a',b',k'$ on the second side. The positive-sign
interface takes $L$ to the second lattice, because
$ka/R=kbR=\sqrt M$. Its absorbed shifts belong to the specified
families. Indeed $L$ is in the integral domain and the second
lattice in the integral range. The invariant fields on these
lattices match, including the duality action, since the common
ground phase is $(-1)^{Mjl}$ and the same oscillator sign is
reversed.

For the sector-vector comparison one can use the transported
family itself on the second side. Its bulk retains nonintegral
dimensions and thus the transported family is nonpointed.
The boundary transport preserves $d$ by Morita equivalence.

These arguments are mathematical proofs. The [thermal
test](../../TNLean/Algebra/ChargeCircle.lean), charge witness and
finite character recovery have Lean proofs. The identification of
the physical and categorical data used in these steps is part
of the mathematical argument above.
