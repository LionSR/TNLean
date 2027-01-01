# Gap transfer between observables and physical paths

A closing gap on open samples could come entirely from their ends.
We therefore test the Hamiltonian on the infinite line separately.

## The result

Let $B$ be the fusion chain of a finite unitary fusion category
$\mathcal C$ with a strong tensor generator, blocked as in
[the interval calculation](intervals.md). Let $\omega$ be a pure
state invariant under a fixed power of translation. Suppose it is a
ground state for a bounded finite-range interaction in $B$ with some
fixed period. Use a common period. Write $H,\Omega,K$ for the
GNS Hilbert space, state vector and nonnegative Hamiltonian, with
$K\Omega=0$. Write $A=A_{\pi_\omega}$ for the full internal end in
$\mathcal U=Z(\mathcal C)$.

Choose **any** physical path extension $B\subset P$ from a finite
indecomposable unitary right $\mathcal C$-module. Let $E_B:P\to B$
be its canonical expectation and let $L$ be $P$ as a correspondence
over $B$ with inner product $E_B(a^*b)$. By
[Bunner–Jones, Theorems 2.14–2.15](https://arxiv.org/abs/2605.21327)
this is a physical boundary inclusion and $L$ a Lagrangian algebra
in $\mathcal U$. Use the same local terms on $P$.

* The state $\varphi=\omega\circ E_B$ is a ground state on $P$.
  Its GNS Hamiltonian $K_P$ has a finite-dimensional kernel and a
  gap above it **if and only if** $K$ does.
* In this gapped case $\ker K=\mathbb C\Omega$ and
  $$
        \dim\ker K_P=\dim\mathrm{Hom}_{\mathcal U}(L,A),
        \qquad g_P\ge g/n_* .                                  \tag{1}
  $$
  Here $g>0$ is any gap bound for $K$, and $n_*$ is the largest
  first return length of a simple summand of the free right module
  $LA$ in the fusion category $\mathcal U_A$. The unit has length
  one. This gap statement concerns the induced state. No claim is
  made for every ground state of the same interaction.
* In this case $A$ must be Lagrangian. More strongly, **if the
  residual order $\mathcal U_A^0$ is nontrivial** and
  $\dim\ker K<\infty$, then
  $$
                 \operatorname{Spec}(K)
         =\operatorname{Spec}(K_P)=[0,\infty) .
  $$
  In particular there are positive excitation energies arbitrarily
  close to zero in the original symmetric representation. We allow
  infinite exact vacuum multiplicity as an exception.

[Evans–Jones, Theorem 5.13](https://arxiv.org/abs/2507.05185)
already counts the inequivalent irreducible physical representations
by the integer in (1). The assertion here is about the energy, including
one zero vector up to scalars per physical representation in the gapped
case. A finite number of vacua produced by broken symmetry cannot
account for the last conclusion.

The proof has three parts. Organize the charges so different labels
give inequivalent representations of the symmetric observables.
Use the [energy of a distant insertion](charged.md) in these labels.
Finally pass a gap to spins and apply the [cut count](cut.md).

**Shortcut for $A=\mathbf1$.** Use $D=B$ and the original charges
$\mathcal U$ below. The irreducibility argument reduces to rigidity
and the definition of the internal end. This case suffices for the
[Temperley–Lieb–Jones application](tlj.md).

## Adjoining just the absorbed charges

By [separation of fields](locality.md), $A$ is a connected
commutative Q-system in $\mathcal U=Z(\mathcal C)$. Use
[Evans–Jones, Theorems 3.12 and 3.15](https://arxiv.org/abs/2507.05185)
for its finite local extension $D=|A|$ and the realization of
$\mathcal T=\mathcal U_A$ in the one-sided correspondences of $D$
relative to $B$ (use the positive convention in their Definition 3.14). Fusion chains have algebraic
Haag duality as recalled after
[Bunner–Jones, Definition 2.6](https://arxiv.org/abs/2605.21327).
We need **all** right modules here. Only the local ones, for which
double braiding leaves the action unchanged, describe the residual
bulk. The distinction lets us handle $P$ without assuming $D\subset P$.

Use the representation $\rho$ of $D$ on $H=H_\omega$ in the proof
of Evans–Jones, Theorem 5.6. Explicitly $f\otimes x$ in the
$Y$-summand acts by $\xi\mapsto f(x\otimes\xi)$, with
$f:Y H\to H$ an intertwiner. The construction of the representation
precedes the use of cone duality there. It is faithful by simplicity
and irreducible already on $B$. Write $\eta$ for its vector state. The shift on $H$ normalizes these
fields since it transports the correspondences and intertwiners,
and hence normalizes $D$. On the canonical relative local net it
translates intervals since it does so on $B$. One may equivalently
use an interval net differing by a uniform collar. Relative Haag
duality then bounds the enlargement uniformly even for all powers
of the shift. In the interval realization one can use the exact
relative net by [Jones–Schatz–Williamson, §4, Lemma 4.3 and proof
of Theorem 5.6](https://arxiv.org/abs/2410.08884). In particular
transport preserves the positive one-sided category.

**Distinct simple labels.** The action of a right module $Y$
on $H$ restricted to $B$ is $Y\otimes_A H$. Here the left
$A$ action on $H$ is the evaluation just described. The functor
from right $A$-modules to $B$ representations given by this balanced
product is fully faithful. On free modules the verification is

$$
 \mathrm{Hom}_A(VA,WA)
 \simeq\mathrm{Hom}_{\mathcal U}(\bar W V,A)
 \simeq\mathrm{Hom}_B(V H,W H).
$$

The first step is free-module adjunction and rigidity, the second is
the defining internal-end identification. These maps send a free
module morphism to its action after tensoring with $H$. This also
verifies the balanced-product description for summands, by splitting
the free idempotents using the finite-index correspondence inner
product. Every module is such a summand by separability. In particular
$H$ corresponds to the regular module $A$. Thus the simple labels in
$\mathcal T$ give inequivalent irreducible representations of $B$,
as required by the [channel calculation](charged.md).

**The same dynamics.** The enlarged algebra has the same local
interaction, now viewed in $D$. Its dynamics $\beta_t$ restricts to
the original one, by the local commutator expansion. It is important
that $K$ already implements it on $H$. To check this, consider

$$
                     d\mapsto e^{-itK}\rho(\beta_t(d))e^{itK}.
$$

For each $t$ this agrees on $B$ with $\pi$. There are only finitely
many such representations on $H$. In fact each is a subrepresentation
of $D\otimes_B H$ by the evaluation map $d\otimes\xi\mapsto\rho_t(d)\xi$.
This map is bounded by expanding in a fixed finite right frame,
and onto by the unit. The induced representation has finite-dimensional
commutant since an endomorphism is determined on $1\otimes H$ and
$\mathrm{Hom}_B(H,A H)$ is finite dimensional. Equivalent extensions
agree since the intertwining unitary is scalar on restriction to $B$.
Pointwise strong continuity makes the displayed family constant.
Thus $\eta$ is a ground state on $D$ with GNS Hamiltonian $K$.

## The physical Hamiltonian decomposes by these labels

For a simple $Y\in\mathcal T$, let $K_Y$ be the generator on
$H_Y=Y\otimes_D H$ constructed in [the energy calculation](charged.md).
Its unit sector is $K$. Decompose $LA$ into these simples, with
multiplicities $m_Y$. We have unitary identifications

$$
 \begin{aligned}
 H_\varphi &\simeq L\otimes_B H
     \simeq (L\otimes_B D)\otimes_D H
     \simeq\bigoplus_Y \mathbb C^{m_Y}\otimes H_Y,\\
 K_P &\simeq\bigoplus_Y 1_{m_Y}\otimes K_Y.                       \tag{2}
 \end{aligned}
$$

The first map sends $a\Omega_\varphi$ to $a\otimes\Omega$ and is
isometric by the expectation. It has dense range by cyclicity on $B$.
The next map inserts the unit of $D$. The right $D$-module
$L\otimes_B D$ is the free module $LA$, with the positive left
action as in the proof of Evans–Jones, Theorem 3.15. Its left action
of $B$ is the usual one on $L$.

For local $a\in P$ the vector $a\otimes1_D$ is localized relative
to $B$, and its projections to the summands remain localized.
The derivative is $[\mathcal H,a]\otimes1_D$ and the projections
are bimodular. This proves the generator identity on the local span.
The span is invariant and analytic by the finite-range bound, so
the direct sum is the unique self-adjoint closure there. It fixes
the vacuum under time evolution and implements the dynamics of $P$
by the local commutator series. All $K_Y$ are nonnegative by (4)
of [the charged proof](charged.md) with $g=0$. Thus $\varphi$ is a
ground state. This argument does not assume its stationarity in
advance.

### The simple vacuum

Let $S$ implement the period shift fixing $\Omega$. For a local
observable $b$, $S^j\pi(b)S^{-j}$ converges weakly to $\omega(b)1$.
It eventually commutes with each fixed local observable, and all
cluster points are scalar by purity. Hence $S^j$ converges weakly to
$|\Omega\rangle\langle\Omega|$ by cyclicity. In particular no
nonzero vector orthogonal to $\Omega$ is an eigenvector of $S$.
Suppose $K$ has a finite kernel and a gap above it. Since it commutes
with $S$,
$\ker K=\mathbb C\Omega$. This proves the hypothesis on the neutral
sector in [the return bound](charged.md) with the given $g$.

Apply the return bound to every nonunit summand in (2).
The unit occurs
$m_{\mathbf1}=\dim\mathrm{Hom}_A(LA,A)
=\dim\mathrm{Hom}_{\mathcal U}(L,A)$ times. This is positive since
both algebras contain the unit. This proves (1), including the
reverse gap implication by restriction to a unit copy. To compare
with Evans–Jones, the physical representation splits into precisely
$m_{\mathbf1}$ inequivalent irreducibles with multiplicity one.
Each contains a vacuum since the commutant preserves the vacuum
space and acts faithfully there by the
[analytic sector count](spectrum.md). Hence each has just one.

## Matching paths without losing the gap

Assume now the gapped case and put $g'=g/n_*$. Take an ordinary spin at each site with a basis consisting of all
one-step paths, including both endpoint labels. Let $Q_i$ detect a
mismatch between $i$ and $i+1$. A path operator on an interval lifts
by zero on internal mismatches. Write $\Gamma$ for this operation.
It preserves the two outer labels, commutes with all $Q_i$, and
preserves the norm. In the other direction, compress any spin operator
$O$ to the matched paths and keep just its blocks with equal initial
and equal final labels on bra and ket. This unital completely positive
map $F_I$ is consistent under enlarging the interval since the extra
matched edges enforce the old outer labels.

Define the spin state $\chi(O)=\varphi(F_I O)$. All mismatches have
zero probability. Lift the interaction terms by $\Gamma$ and add
$\Delta\sum_i Q_i$. Assume $J$ bounds the total term norm per site.
The state $\chi$ is stationary. On a common interval compression of
a product with a lifted term on either side gives multiplication by
the original term on that side. The same holds with value zero for
mismatch penalties. In particular the local energy form
$\chi(O^*[\widetilde{\mathcal H},O])$ depends only on $O\Omega_\chi$,
by stationarity and Cauchy–Schwarz.

Resolve $O\Omega_\chi$ into the finitely many possible mismatch
patterns by including the two bonds just outside the support.
Write $O_S$ for the operator after projecting onto the pattern
$S$. The energy form is diagonal between different patterns since
every term commutes with the projections. The component with no
violations equals $\Gamma(F_I O)\Omega_\chi$. This follows by applying
the local projections to matched input paths, with one extra site
at each end. These legal vectors complete to $H_\varphi$ since
$a\Omega_\varphi\mapsto\Gamma(a)\Omega_\chi$ is an isometry onto
their closed span. Their energy form is the one for $K_P$ by the
same compression identity. It is bounded below by $g'$ times the
squared norm orthogonal to the **whole** vacuum space in (1).

For $i\in S$ replace the step at $i$ by a fixed step from its original
initial label to the initial label at $i+1$. Such a step always exists.
To define linear repair operators $R_\lambda$, condition on the old
basis labels of all sites in $S\cup(S+1)$ and send that basis vector
to the corrected one, one operator per old configuration. On all
other sites act as identity. Leave each initial label unchanged.
Therefore even adjacent mismatches are repaired simultaneously and
no new ones are created. The operators satisfy
$\sum_\lambda R_\lambda^*R_\lambda=1$ and every
$R_\lambda O_S\Omega_\chi$ is legal.

The legal energy form is nonnegative. Sum it for these corrected
vectors, using the interaction without penalties. For each term $h$
the change is the expectation in $O_S\Omega_\chi$ of

$$
       \sum_\lambda R_\lambda^*\Gamma(h)R_\lambda-\Gamma(h).
$$

It vanishes away from the repair sites and has norm at most
$2\|h\|$ by unital complete positivity. At most $2|S|$ sites were
used. Before repair the energy with penalties is thus at least
$(\Delta-4J)|S|\,\|O_S\Omega_\chi\|^2$. For $\Delta>4J$ this gives
the spin gap inequality above precisely the same finite vacuum
space with constant $\min(g',\Delta-4J)>0$. As before the local
span is a core, and the legal subspace reduces the dynamics since
it is the intersection of kernels of conserved projections.

Use the [finite-vacuum argument](spectrum.md) to decompose into
finitely many irreducibles, isolate one vacuum in each and apply
[Matsui, Corollary 1.6](https://arxiv.org/abs/1109.5778).
The spin representation therefore splits into a finite sum of split
representations. On each half restrict to its matched subspace,
then impose the last match across the cut. The half actions of
$B$ preserve this match. The cyclic representation of $\omega$ thus
embeds into a spatial product of half-chain representations, as in
[the folded proof](spectrum.md). The [cut calculation](cut.md) gives
$d(A)\ge\dim\mathcal C$. Commutativity gives the reverse inequality,
with equality exactly in the Lagrangian case.

It follows that for nontrivial residual order and finite vacuum
multiplicity, $K$ has positive spectrum arbitrarily near zero.
The addition law (5) in [the channel calculation](charged.md)
fills the entire positive half-line. Equation (2) then gives the
same spectral set for $K_P$.
