# Giving particles their allowed thresholds

Let $\mathcal T$ be any finite unitary fusion category. Use the
minus convention for the product on modules over a commutative
algebra as in [the diagonal construction](gluing.md). Give each
simple $a$ a finite cost $e_a\ge0$ with $e_{\mathbf1}=0$ and
$e_c\le e_a+e_b$ whenever $c\subset a b$. These numbers need not
be equal for dual labels. Here we realize exactly those thresholds
in the one-sided sectors of the canonical Lagrangian vacuum.

## A hard-core gas

The site is a blank $\mathbf1$ and one occupied summand $\bar a$
for each simple $a$, **including a second copy of the unit**.
Use the product state of blanks. For an occupied site charge $e_a$.
On each bond give one unit of diagonal cost per occupied endpoint.
For each species subtract the hop and its adjoint between
$\bar a,0$ and $0,\bar a$, using the identity of $\bar a$ with
a fixed phase $z$ of modulus one. Here $0$ denotes a blank.
The local matrix on these two copies is
$$
                         \begin{pmatrix}1&-z\\-\bar z&1\end{pmatrix}.
$$
Two occupied sites pay two and cannot hop across one another.
All terms are positive. No exchange of two objects and no
braiding of $\mathcal T$ is needed.

Write $P$ for the site. Let
$$
 H_b=\overline{\bigcup_I \operatorname{Hom}_{\mathcal T}(\bar b,P^I)}
$$
with blank padding on either side, and the usual action of
$\operatorname{End}(P^I)$ by composition. In particular the product
state has cyclic space $H_{\mathbf1}$. These spaces are irreducible
and pairwise disjoint. The projections testing the total simple
on growing intervals converge strongly on $H_b$ to its particular
label projection, by testing on padded vectors. The projection onto
blank sites throughout the exterior of $I$ is a strong limit of finite
products and leaves precisely the displayed finite space for $I$.
There the interval algebra acts as all matrices. These increasing
corners prove irreducibility.

## Which sector is which?

Let $F:Z(\mathcal T)\to\mathcal T$ be the forgetful functor. The
action of the localized correspondence of $v\in Z(\mathcal T)$
on $H_b$ has finite stages
$$
 \operatorname{Hom}(\bar b,P^I Fv)
   \simeq \bigoplus_c\operatorname{Hom}(\bar b,\bar c Fv)
                          \otimes\operatorname{Hom}(\bar c,P^I).
$$
Composition gives the first space from the field module acting on
the original stage. It is unitary on the balanced tensor product and
onto by the finite right frame, exactly as in [the charged swap](swap.md).
On enlargement the half-braiding with the blank is the unit map.
Thus the second factors complete to $H_c$.

Rotating the first multiplicity space gives
$\operatorname{Hom}(c,Fv\, b)$. For example bend $\bar c$ to the
left of the source and $\bar b$ to the right of the target.
The scalar multiplying this rotation for an isometry of the Hom
spaces is $\sqrt{d_c/d_b}$ by closing the simple legs. Rotations
respect composition of fields. The inserted cups and caps at an
intermediate simple cancel by the duality identity and the two
normalization factors telescope. Hence this is the module action on
$\mathcal T$ by left tensor product with $Fv$, with distinguished
object $\mathbf1$. The dual on $b$ in the definition of $H_b$ fixes
this convention.

The internal end is therefore the canonical Lagrangian
$L_{\mathcal T}=I_{\mathcal T}(\mathbf1)$, where $I_{\mathcal T}$
is right adjoint to $F$. This identifies its multiplication as well
as its object, since both represent the action and compose the same
evaluation maps. The equivalence
$Z(\mathcal T)_{L_{\mathcal T}}\simeq\mathcal T$ takes free modules
to $Fv$, by [Davydov–Müger–Nikshych–Ostrik, Lemma 3.5 and
Proposition 4.4](https://arxiv.org/abs/1009.2117). Thus $H_b$ is
the sector labelled by $b$. This argument uses the action on the
multiplicity spaces. Merely comparing how often labels occur in
free objects could fail to distinguish them.

## Exact spectra

Fix $n$ particles of ordered types $a_1,\ldots,a_n$ from left to
right. In $H_b$ their fixed fusion space is
$$
                 \operatorname{Hom}(\bar b,
                          \bar a_1\cdots\bar a_n).
$$
It is tensored with the square-summable functions of strictly
increasing $n$-tuples of integers. The kinetic term is the sum
of one-particle walks restricted to the exterior power. The ordered
position basis verifies this directly. Moves onto occupied sites
vanish, allowed hops preserve order and the diagonal is $2n$.
All species have the same hopping, and only the sum of their costs
is added. The exterior power is a basis device for positions, with
no Fermi statistics imposed on the categorical labels.

The one-particle dispersion is $2-2\cos(k+\arg z)$. Thus for each
nonempty fusion space and $n>0$ the spectrum is exactly
$$
     \left[\sum_i e_{a_i},\ \sum_i e_{a_i}+4n\right].
$$
Fourier packets in disjoint momentum intervals approximate every
sum, including limits of coincident momenta. No positive particle
number has a zero eigenvector since the zero set of the kinetic
symbol has measure zero. This direct sum agrees with the Hamiltonian
of [local commutators](charged.md). On every finite local preparation
it acts by the local sum, since the blank vector is annihilated term
by term. The bounded operator in each particle number has finite
configurations as a core, and the algebraic direct sum is a core.

By rigidity $b\subset a_n\cdots a_1$, so every displayed left
endpoint is at least $e_b$. One particle of type $b$ has precisely
this cost. Adding arbitrarily many occupied copies of the unit
retains the cost and gives intervals of unbounded length. Therefore
$$
                  \operatorname{Spec}K_b=[e_b,\infty).
$$
Only the all-blank vector is in a kernel. The extra occupied unit
serves to fill the neutral continuum. It can be omitted if only
thresholds are required. In particular zeros assigned to nontrivial
types need not cause extra exact vacua.

## From bare prices to physical thresholds

Here is a finite way to predict the experiment even if someone gives
the gas arbitrary nonnegative prices $p_a$ violating the inequalities.
Draw a directed edge $b\to c$ with cost $p_a$ whenever $c\subset a b$.
Keep all choices. Start at the unit. Reading the particle types from
left to right builds their label product in reverse order, exactly
as in the fusion space above. Thus the threshold at $c$ is the
shortest path cost $t_c$. The empty path is allowed.

A path that visits the same vertex twice can drop that loop without
a price increase. With $m$ labels, at most $m-1$ particles suffice to
reach each minimum. Associativity permits two minimizing words to
fuse to **any** allowed channel of their final labels. Thus
$t_c\le t_a+t_b$ whenever $c\subset ab$. Conversely any such table
with $t_{\mathbf1}=0$ lying below the prices is a lower bound on
each path, by induction. The computed table is therefore the greatest
one. For $p_{\mathbf1}=0$, appending occupied units preserves price
and label, so the full band above the computed minimum still occurs.

For example take the Fibonacci labels $\mathbf1,\tau$ with
$\tau^2=\mathbf1+\tau$. Price $\tau$ at $m_0>0$. The cheapest
nontrivial charge costs $m_0$, while the cheapest **nonempty**
neutral configuration using only $\tau$ costs $2m_0$. An occupied
unit of price zero leaves the charge thresholds unchanged and
eliminates the neutral excitation gap. This distinguishes the
threshold of the whole vacuum sector from the gap above its
vacuum vector.
