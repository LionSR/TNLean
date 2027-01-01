# Keeping the energy bound at the limit

We prove the operator part of [closedness at resolution $\delta$](resolution.md).
Use $N$ for the symmetric chain and $\mathcal U$ for its DHR
category. A letter $Y\in\mathcal U$ denotes both an object and its
localized correspondence over $N$. Write $H_j,H$ for the symmetric
GNS spaces, $A_j,A$ for the internal ends and $C\subset A$ for
the [zero-set algebra](soft.md) at the limit.

Fix embeddings of $B$ realizing (1) along the sequence. On the free
right module $YB$ let $p_Y$ be the orthogonal projection onto the sum
of all local $B$-module summands. The complementary projection sees
a uniform energy floor $\delta$ in each model of the sequence.
Here are the details needed to retain that floor.

## Test in one common extension

Use the local extension $P=|B|$ of $N$, with the conventions of
[the extension argument](infinite.md). The embeddings give
representations of $P$ on $H_j$ extending the original action of
$N$. This is evaluation of the corresponding charge endings.
Let $\eta_j$ be the vector states of the original ground vectors
in these representations. Take a weak star cluster point $\eta$
on $P$. Its restriction to $N$ is $\omega$. The state $\eta$ may be mixed.

On $YH_j$ the projection induced by $p_Y$ on
$(Y P)\otimes_P H_j$ acts on the module
$(Y B)\otimes_B A_j=Y A_j$ by induction. Its image consists
precisely of the summands local over $B$. To see this, restriction
to $B$ of a simple $A_j$-module is either all local or has no
local summand. The sum of its local summands is stable under $A_j$,
since $A_j$ over $B$ is local, and products and images of local
modules stay local. Apply induction-restriction adjunction to the
simple. The unitary summand decompositions are the ones of
[the charged spaces](infinite.md). Thus the local Hamiltonian in
$YH_j$ is at least $\delta$ on the complement and nonnegative
everywhere else.

In the GNS representation of $\eta$, denote the Hilbert space
restricted to $N$ by $H'$. The map
$$
     Q:P\otimes_N H\longrightarrow H',\qquad
             d\otimes\xi\longmapsto d\,i(\xi)
$$
uses the isometric inclusion $i:H\to H'$ from the identical
restriction of the states. The source uses the canonical expectation
inner product. The map is bounded by the expansion in a fixed
finite right frame and has dense range by cyclicity. It has closed
range as well, since the commutant of the restricted source is finite
dimensional and thus $Q^*Q$ has finite spectrum. The map intertwines
the full left $P$ action. In particular its adjoint does too.

By the fully faithful [module description](infinite.md), $H'$
corresponds to a right $A$-module $T$, a summand of $BA$. The
left $P$ action makes it a $B$-$A$ bimodule. Indeed multiplication
on $BA$ is the free left action, and the initial support of $Q$
commutes with it. Thus $Q$ corresponds to an epimorphism $BA\to T$
and $i$ to an embedding $A\to T$ of right modules. No assumption
of irreducibility of $H'$ has entered.

## Pass quadratic forms, including all multiplicities

Put $Q_Y=1_Y\otimes Q$. On $YT$ write
$\widehat p_Y=p_Y\otimes_B 1_T$ using $Y T=(Y B)\otimes_B T$.
For every localized vector $v$ of the correspondence $Y P$ let
$\partial_j,\partial$ be the commutator derivatives for the
interactions at $j$ and at the limit. In the $j$th representation
the vector prepared by $v$ has energy form
$\operatorname{Re}\eta_j(\langle v,\partial_j v\rangle_P)$.
Its complementary squared norm is
$\eta_j(\langle v,(1-p_Y)v\rangle_P)$.

For clarity, the right inner product here is the one on the free
right $P$-module $Y\otimes_N P$. The derivative differentiates
both factors. Evaluation into $YH_j$ commutes with that derivative,
because the Hamiltonian on $H_j$ implements the extended dynamics.
This follows by the [finite-extension argument](infinite.md), also
for a subalgebra of the full internal end. Equivalently the vector
$d\Omega_j$ differentiates to $[\mathcal H_j,d]\Omega_j$ on local
$d\in P$. Relative locality bounds the support of a fixed test
independently of $j$.

The floor inequality for these two numbers passes to the limit by
local convergence. On $Y P\otimes_N H$ write $K_{YB}$ for the
limiting charged Hamiltonian and $\xi=v\otimes\Omega$. We obtain
$$
 \operatorname{Re}\langle Q_Y\xi,Q_Y K_{YB}\xi\rangle
       \ \ge\ \delta\|(1-\widehat p_Y)Q_Y\xi\|^2 .              \tag{2}
$$
All indicated local vectors form an operator core by the
[finite-range argument](charged.md), so (2) holds on the full
operator domain by boundedness of the maps. It is important to
test **all** $v$ here. Testing only $x\otimes1_P$ could average
over different extensions.

Every simple $a$ of $\mathcal U_A$ appears with a finite
multiplicity space. On that part of $Y B A$ the generator is
$1\otimes K_a$ and $Q_Y$ is a surjective matrix between the
multiplicity spaces tensored with the identity. The projection
$\widehat p_Y$ also acts on multiplicities only. These assertions
use disjointness on $N$ and the common commutator normalization.
If a unit multiplicity vector in $YT$ lies in the complementary
range, lift it through the surjective matrix and tensor with any
unit energy-domain vector of $K_a$. Equation (2) bounds the energy
of every such vector below by $\delta$. We have proved
$$
 \boxed{\quad
 \widehat p_Y=1\text{ on every isotypic part of }YT
                              \text{ with }e_a<\delta .
 \quad}                                                        \tag{3}
$$

In particular this holds for every sector local over $C$. The
[categorical step](resolution_algebra.md) extracts an embedding
$\theta:B\hookrightarrow C$ and an isometry $j:A\to T$ of
$B$-$A$ bimodules, using the left $B$ action through $\theta$ on
the source. Now $1_Y\otimes j$ embeds $Y A$ in $YT$ and intertwines
the two projections induced by $p_Y$. Hence (3) holds also on
$Y A$ with this embedding of $B$. Every simple appears in some
$Y A$ by separability. The first induction argument shows that
each sector nonlocal over $\theta(B)$ has energy at least
$\delta$, as required.
