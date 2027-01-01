# Why the enhanced point gives four cases

This finishes the [circle proof](circle-defect-bulks.md) for a
**rational radius** $R=p/q$ in lowest terms. Set $n=pq$, so the
product in the [classification](circle-defect-classification.md)
is $N=n^2$. The self-dual case is $n=1$.

The argument uses finite rotation groups twice. First we find the
possible dimensions of a simple line. Then we ask which finite
families can be embedded together, allowing a change of boundary.

## Transport to radius one

Let $V:R\to1$ be the comparison interface preserving the current
signs. Then $V^\dagger V$ and $V V^\dagger$ are the sums of the
shifts in the two groups

$$
 B=(p\mathbb Z\oplus q\mathbb Z)^\perp,\qquad
 K=(q\mathbb Z\oplus p\mathbb Z)^\perp
$$

at $R$ and at $1$, respectively. Both groups are cyclic of order $n$.
The [thermal proof at the enhanced point](circle-defect-lines.md#the-enhanced-point)
identifies all simple internal lines at $1$ with elements of
$G=(SU(2)\times SU(2))/\{\pm(1,1)\}$. Denote by $\pi$ its map
to $SO(3)\times SO(3)$, with central kernel of order two.

Each projection of $K$ to a rotation group is injective. Indeed a
shift $(u,v)$ acts on the two root currents by phases of
$u+v$ and $u-v$ in turns. On $K$ the coordinates have coprime
denominators dividing $q$ and $p$. An integral sum or difference
requires both to be integral.

Assume $n>1$. Every simple $X$ at $R$ occurs in some
$Z_g=V^\dagger U_g V$. To see this, take a simple summand $U_g$ of
$V X V^\dagger$ and use rigidity. Moreover

$$
 \dim\operatorname{End}(Z_g)=|K\cap g K g^{-1}|.
$$

Indeed reciprocity reduces this dimension to the inner product of
the two sums of group elements $U_g V V^\dagger$ and
$V V^\dagger U_g$.

* If the intersection is trivial, $Z_g$ is simple of dimension $n$.
  Each $b\in B$ stabilizes it on the left, since $T_b V^\dagger$
  and $V^\dagger$ agree on operators.
* Otherwise a nontrivial element in the intersection exhibits the
  same rotation axis before and after conjugation, in each projection.
  Thus both axes are preserved as unoriented lines. In the two
  Cartans, conjugation changes signs independently. On $(u,v)$ this
  gives either a simultaneous sign or a swap with simultaneous sign.
  The swap sends $K$ to a group intersecting $K$ trivially by
  coprimality. Only simultaneous signs remain. In this case $U_g$
  is a shift or a reflected shift and $Z_g$ is a sum of invertibles.
  Explicitly its action on the source charges in
  $p\mathbb Z\oplus q\mathbb Z$ is $n$ times a character, possibly
  followed by inversion. Extend the character to all charges by
  choosing roots. The operator is this extended symmetry times the
  sum of the shifts in $B$. Vacuum sewing gives the same equality
  on lines.

Thus **all noninvertible simples have dimension $n$ and are
stabilized by $B$**. The construction is the one underlying FGRS
[§4.3, (4.22)–(4.24)](https://arxiv.org/pdf/0705.3129#page=12).
Here completeness follows from the positive two-line tests and
closure under finite composition with $V$.

A finite nonpointed family contains $B$ by applying reciprocity to
a noninvertible simple and its reverse. Its global dimension is a
multiple of $n$ because the invertibles contain $B$ and all other
dimensions are $n$. Transport by $V$ identifies its centre with that
of a finite group $H\le G$ containing $K$, with the anomaly of the
actual $G$ action restricted to $H$. Conversely every such $H$ gives
a centre in the collection by transport with $V^\dagger$. For a
pointed family at $R$ one can first adjoin $B$, since shifts commute
and reflection inverts them. This last step can enlarge the bulk,
which suffices for the downward closure. At $n=1$ simply take all
finite subgroups of $G$.

## Equality of the exact collections

For $n\le5$ the coprime factorization $pq=n$ is unique up to
interchange, which is T-duality. For $n>5$, any finite $H$ containing
$K$ preserves the two axes separately. Indeed each projection
contains a rotation of order $n$. The only finite rotation groups
with such an element are cyclic and dihedral. We use the classical
[classification of finite rotation groups](https://math.uchicago.edu/~may/REU2020/REUPapers/Bui%2CAn.pdf)
throughout.

If $H$ comes from a nonpointed family, some $g$ must swap the two
shift coordinates up to signs. Otherwise all transported simples
would be invertible by the preceding calculation. More explicitly,
take a noninvertible $X$ and a summand $U_g$ of $V X V^\dagger$.
The groups $K$ and $g K g^{-1}$ generate the entire $n$-torsion
of the shift torus, since $p,q$ are coprime. Hence $H$ contains
the required $K'$ for *any* factorization $p'q'=n$. Transport
back using $K'$ to obtain the same bulk. All pointed families off
the self-dual point have the common description by shifts and
reflections. This proves sufficiency of equal $n$.

Here are tests separating the different $n$. Only the unmarked
bulk is used.

### The duality witness

The duality line for $R^2=p^2/q^2$, obtained by gauging and T-duality
as before, gives a Tambara–Yamagami subcategory on a cyclic group
of order $n^2$. Its centre has total quantum dimension $2n^2$.
It is nonpointed and has $2n^2$ invertible simples mapping onto that
cyclic group. In particular some invertible has order at least $n^2$.
See Gelaki, Naidu and Nikshych
[Proposition 4.1](https://arxiv.org/pdf/0905.3117#page=16).

This centre cannot come from shifts and reflections alone. Pure
shifts give pointed centres, and for a group containing reflections
the group of central invertible objects in the Drinfeld centre has
exponent at most four. Indeed its flux lies in the centre of the
group, and a central group element squares to one. After squaring
the object we have an ordinary one-dimensional character, which
also squares to one because reflections generate the group.

Nor can this centre occur at a larger $m>n$ in place of $n$. A
nonpointed boundary category of global dimension $2n^2<2m^2$ would
have exactly one noninvertible simple $X$ of dimension $m$. Then
$X^\dagger=X$ and $X^2$ contains every invertible once and also
$X$ with positive multiplicity, since there are only $2n^2-m^2<m^2$
invertibles. A tensor automorphism of the identity must be trivial.
Its scalar on $X$ equals its square and thus is one, and the same
then holds on every summand of $X^2$. Two half-braidings of the
same invertible object differ by such an automorphism, by tensoring
with its inverse. The centre would have at most $2n^2-m^2$
invertibles, a contradiction.

### The odd-prime witness

Choose an odd prime $\ell$. In $G$ take the product of two
order-$\ell$ rotation subgroups, one in each $SU(2)$, and adjoin
the class of $(j,i)$ in unit quaternion notation. Take both cyclic
groups along $i$. The new element squares to the identity in $G$
and inverts just the first cyclic factor. Thus

$$
 H_\ell=(C_\ell\rtimes C_2)\times C_\ell,\qquad |H_\ell|=2\ell^2.
$$

The involution is conjugate to the generator of $K$ at $n=2$,
since both lifts have trace zero in each $SU(2)$. Use this $H_\ell$
after conjugation. Its twisted double is nonpointed and has at least
$2\ell$ invertible simples, from ordinary electric characters.

No group of shifts and reflections gives this bulk. It would have
to have order $2\ell^2$. With a reflection such a group has a shift
subgroup of odd order $\ell^2$, trivial centre and just two ordinary
characters of degree one. Without a reflection its double is pointed.
For any other $m>2$ choose $\ell$ not dividing $m$. Then $m$ does
not divide $2\ell^2$, so a nonpointed boundary is impossible by the
divisibility already proved. This also separates $n=2$ from
$\mathcal B_\infty$.

### The quaternion witness

Take the quaternion group $Q_8$ in the left $SU(2)$ alone. Its
central involution acts by $(-1)^{m+w}$ on momentum and winding.
This is the shift with both coordinates $1/2$, of order-two anomaly
$-1$. Every nontrivial subgroup therefore has nontrivial restricted
anomaly.

No different pointed presentation of this bulk is possible. Indeed
by ENO Theorem 3.1 and Uribe
[Theorem 3.9](https://arxiv.org/pdf/1511.05522#page=20), a different
pointed Morita partner would require an abelian normal subgroup on
which the associator class restricts trivially. With the trivial
subgroup we recover the same group and anomaly up to isomorphism.
The group $Q_8$ is neither abelian nor generated by involutions,
excluding the ordinary shift and reflection presentation. A
nonpointed family at $n>1$ would give a pointed presentation
containing a nontrivial $K$ of trivial restricted anomaly. This
restriction is trivial since $K$ comes from ordinary gauging, or
by the coprime shift calculation. This too is impossible.

Together with the [nonintegral dimension test](circle-defect-bulks.md#reading-back-the-product),
these arguments distinguish every proposed value of $N$.

## Which distinctions survive condensation?

Let $P,Q$ be finite subgroups of $SO(3)$. Write $\widetilde{P,Q}$
for the full inverse image of $P\times Q$ under $\pi$. In this
section a group at the self-dual point always carries the restriction
of its physical associator class. Write $D^\omega(H)$ for the
braided centre of its pointed category.

The following groups suffice to generate the downward closure:

$$
 \widetilde{P,Q},\qquad
 P\text{ and }Q\text{ each containing an element of order }n .
$$

Indeed a transported group containing $K$ is contained in one
such group, taking its two projections. A pointed family can first
be enlarged by $B$ as above. Conversely we can arrange that
$\widetilde{P,Q}$ contains $K$. Conjugate the two rotation groups
independently to align the chosen order-$n$ axes with the two
projections of $K$. Take the full inverse image, so there is no
lifting obstruction. Conjugation acts by tensor equivalence through
the symmetry lines. Transport back and use the
[subcategory operation](circle-defect-bulks.md#two-useful-operations).

Cyclic and dihedral groups give the same cofinal supply for every
$n$. Enlarge their rotation orders to multiples of $n$. The
tetrahedral group lies in the octahedral and icosahedral groups.
Thus only two questions remain. Can we use the octahedral group
$S_4$? Can we use the icosahedral group $A_5$?

| $n$ | $S_4$ | $A_5$ |
| --- | --- | --- |
| $1,2,3$ | yes | yes |
| $4$ | yes | no |
| $5$ | no | yes |
| $6$ or more | no | no |

The table follows from the element orders. This proves sufficiency.
To prove necessity we have to detect both answers from the bulks
even **after** forgetting their boundaries.

### Two bulk witnesses

For $L=S_4$ or $A_5$ take the diagonal copy of $L$ in $G$, sending
a rotation to the class of $(g,g)$ for either lift $g$ to $SU(2)$.
If the entry is yes, the double of this group occurs in the
downward closure by using $P=Q=L$. Two facts show that an entry
of no forbids it.

1. Any repeated condensation of a twisted double is the twisted
   double of a **section** of the original group, meaning a quotient
   of a subgroup. See Davydov and Simmons
   [Theorems 2.19 and 2.20](https://arxiv.org/pdf/1603.04650#page=19).
   Sections of sections are sections, by taking inverse images.
2. Every pointed presentation of this witness has underlying group
   isomorphic to $L$. Use the pointed Morita criterion cited above.
   For $A_5$ there is no nontrivial abelian normal subgroup. For
   $S_4$ the only extra choice is the Klein four subgroup. Dualizing
   it yields an extension of $S_3$ by its character group $C_2^2$,
   with the natural faithful action. This extension is again $S_4$.
   Indeed an order-three subgroup acts without nonzero fixed vectors
   on $C_2^2$. Its normalizer meets $C_2^2$ trivially, as an element
   there normalizing the order-three subgroup must centralize it
   by projection to $S_3$. There are therefore at least four Sylow
   three-subgroups and at most four by Sylow's theorem. The
   normalizer has order six and gives a complement. The resulting
   affine action permutes the four points faithfully.

If $A_5$ is forbidden, both rotation groups are solvable. Their
central extension has no $A_5$ section.

If $S_4$ is forbidden, suppose some subgroup of $\widetilde{P,Q}$
surjects onto $S_4$. The central kernel is killed, so there is a
subgroup $U\le P\times Q$ surjecting onto $S_4$. Neither coordinate
projection of $U$ can itself surject onto $S_4$. Each is cyclic,
dihedral, tetrahedral or icosahedral. Thus the two projection
kernels have nontrivial normal images in $S_4$ that commute. Both
images must be the Klein four subgroup, by the normal subgroups
of $S_4$. In particular **both** projections must have an $S_3$
quotient. That forces two dihedral groups. But their product has
abelian commutator subgroup, and $S_4$ does not. This proves the
two obstructions including changes of boundary.

### Separating all four rows from the irrational cases

All the bulks here and below them have integral dimensions. Indeed
the dimensions after condensation are rational by the module
dimension formula, and algebraic integers. This separates the
nonsquare rational products.

The witness $D^\omega(H_\ell)$ above belongs to **all four** downward
closures. Its projections are dihedral and cyclic. Enlarge them
to include rotations of order $n$ and take the full inverse image.
This witness cannot lie below $\mathcal B_\infty$. To see why,
a condensation starting from a group of shifts and reflections
must give a twisted double on a section of order $2\ell^2$.
A nonabelian section is generated by an abelian shift image
and one involution inverting it. Indeed a subgroup either consists
of shifts or is generated by its shifts and one reflection.
Quotienting preserves this description. In the nonabelian case
the involution lies outside the shifts. The shift image then has
odd order $\ell^2$, so the group has trivial centre and just two
linear characters. This contradicts the $2\ell$ invertibles of the
witness. For the abelian case the twist could have changed under
condensation, but even arbitrary twists cannot give the witness.

Every twisted double on an abelian group of order $2\ell^2$ is
pointed. Such a group is generated by at most two elements. The
commutator of the factor set in flux $x$, evaluated on $y,z$, is
the alternating product of the six permutations of the associator
on $x,y,z$. It is alternating and multiplicative in the last two
entries by the two-cocycle identity, hence in all three by cyclic
symmetry. Thus it is one. Each twisted group algebra is commutative,
so all irreducible projective representations in that flux have
dimension one.

This proves the four rows and completes the classification.
