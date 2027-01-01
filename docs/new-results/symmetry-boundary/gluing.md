# Joining the two models without changing any threshold

This proves sufficiency in [the classification](classification.md)
on a chain with the desired marked center. The [site change](sites.md)
then gives the chain with the prescribed microscopic sites.

The point of the construction is that the gas supplies the chosen
energy table and the nested pairs remove exactly the spurious part
of its absorption algebra. Joining them sums only over residual
labels. Fusion with any such label leaves the entries of the
table unchanged.

## The categories and the diagonal

Let $\mathcal U=Z(\mathcal C)$, let $A$ be the prescribed connected
commutative Q-system and put $\mathcal R=\mathcal U_A^0$.
For this construction use $\mathcal T=\mathcal U_A$ with the
**minus** tensor product in §3.3 of
[Davydov–Müger–Nikshych–Ostrik](https://arxiv.org/abs/1009.2117)
(DMNO). Its fusion rule is the opposite of the positive convention
in [the energy argument](infinite.md), on the same right modules.
Condition (1) is unchanged. Both module categories over
$\mathcal U$ use $x,Y\mapsto x Y$ on right modules, since
$(x A)\otimes_A Y\simeq x Y$ in the corresponding convention.

We use two standard facts with their functors.

* By DMNO, Corollary 3.30 and its construction,
  $Z(\mathcal T)\simeq\mathcal U\boxtimes\mathcal R^{\rm rev}$.
  Forgetting to $\mathcal T$ gives $F_A:x\mapsto x A$ on the first
  factor and the inclusion $\iota$ on the second. Here $\rm rev$
  reverses the braiding.
* Choose a unitary fusion category $\mathcal E$ with
  $Z(\mathcal E)\simeq\mathcal R$. Indeed by DMNO, Theorem 3.20,
  the category $\operatorname{Rep}_{\mathcal C}(A)$ of modules
  over the underlying algebra has this center. If its unit is
  reducible, take a simple unit corner. The multifusion category is
  indecomposable since its center has simple unit, and the corner
  is Morita equivalent. Use the unitary Q-system model throughout.

Let $\mathcal G=\mathcal T\boxtimes\mathcal E$. Its center has the
three factors $\mathcal U,\mathcal R^{\rm rev},\mathcal R$. In the
last two factors take the diagonal Lagrangian algebra
$$
                 \Lambda=\bigoplus_{r\in\operatorname{Irr}\mathcal R}
                          \mathbf1\boxtimes\bar r\boxtimes r .
$$
This means the canonical algebra for the fusion category underlying
$\mathcal R$ under its center decomposition, with the two factors
ordered as displayed. The adjunction against the unit gives exactly
these summands. In particular the local module category for this
algebra in the last two factors is trivial. Set
$\mathcal C'=\operatorname{Rep}_{\mathcal G}(\Lambda)$.
It is fusion. The endomorphisms of the free tensor unit are the maps
from $\mathbf1_\mathcal G$ to the underlying $\Lambda$. The first
underlying factor $\iota(\bar r)$ is simple and is the unit only
for $r=\mathbf1$. Thus these maps are one dimensional. Again by
Theorem 3.20 we have a marked equivalence
$$
           Z(\mathcal C')\simeq Z(\mathcal G)^0_\Lambda
                                  \simeq\mathcal U .             \tag{1}
$$
In (1) the charge $x$ is represented by the free local module on
$x\boxtimes\mathbf1\boxtimes\mathbf1$.

## The state

Take the product chain $B_0$ of [the gas](particles.md) for
$\mathcal T$ with costs $e$, and [the nested pairs](arches.md)
for $\mathcal E$, with the sum interaction. Let $P$ be its site
object in $\mathcal G$. All simples occur. Use the local extension
$B_0\subset B'$ of $\Lambda$ with its canonical expectation $E$.
This is the chain for $\mathcal C'$ with site the free object on
$P$, by [Jones–Schatz–Williamson, §4](https://arxiv.org/abs/2410.08884)
and [Evans–Jones, Theorems 3.12 and 3.15](https://arxiv.org/abs/2507.05185).
Equivalently local extension fields are the sums of
$\operatorname{Hom}(P^I,P^I F\Lambda)$ with multiplication by
composition and the algebra map of $\Lambda$. Free-forgetful
adjunction identifies these with endomorphisms of the free site
powers, and the half-braiding gives the right enlargement. This
also identifies the charge functor in (1). Every simple occurs
in the free site by adjunction. Keep the same positive local terms.

Write $H_Y$ for the gas sector of a simple $Y\in\mathcal T$ and
$K_r$ here for the **Hilbert space** of an inserted simple
$r$ of the nested-pair chain. Write $\mathcal H$ for energy
operators in this section. Let $\Omega_0$ be the product vacuum,
$\omega_0$ its state and $\omega'=\omega_0 E$. For each $Y$ set
$$
       J_Y=B'\otimes_{B_0}(H_Y\otimes K_{\mathbf1}),
$$
using the expectation inner product. The GNS representation of
$\omega'$ is $J_{\mathbf1}$ with reference vector
$1\otimes\Omega_0$. This is a pure periodic state as proved below.

## No unidentified summands

The restriction to $B_0$ is
$$
                 J_Y|_{B_0}\simeq
       \bigoplus_r H_{\iota(\bar r)Y}\otimes K_r.                \tag{2}
$$
On a nonsimple label take the direct sum with the prescribed fusion
multiplicities. Indeed the underlying correspondence of $B'$ is
$\Lambda$. The gas computation identifies its first action and the
second inserts $r$. The $K_r$ are irreducible and pairwise
inequivalent by rigidity and absence of absorption in the nested-pair
state. The $H_Y$ have the same disjointness property.

A bounded $B'$-intertwiner $J_Y\to J_V$ is determined by restriction
to $1\otimes H_Y\otimes K_{\mathbf1}$, since this space generates
$J_Y$. Its image map intertwines $B_0$. Only $r=\mathbf1$ can
contribute on the right of (2). This proves
$\operatorname{Hom}_{B'}(J_Y,J_V)=\delta_{YV}\mathbb C$ on
simples, including purity for the vacuum. The identity map attains
the bound when the labels agree. The same proof on direct sums
makes induction on this family fully faithful.

Under (1) a central charge $x$ acts by
$$
                         x J_Y\simeq J_{F_A(x)Y}.                \tag{3}
$$
To see the compatibility, denote $x\boxtimes\mathbf1\boxtimes\mathbf1$
also by $x$. The underlying $\Lambda$-bimodule of its free local
module can be written $\Lambda x$ with ordinary left multiplication.
The two crossings with $\Lambda$ are inverses since the factors
centralize one another. Tensoring over $\Lambda$ with the induced
object cancels the middle free module. This gives induction of
$x(H_Y\otimes K_{\mathbf1})$, with the usual product identification.
These identifications commute with multiplication of two charges
by the half-braiding law and associativity of balancing.

Consequently on the generated representations we have the pointed
module category $(\mathcal U_A,A)$ itself. Indeed $F_A$ is dominant
and the distinguished gas label is its tensor unit $A$. In
particular the internal end is **the algebra $A$**, since
$\operatorname{Hom}_{\mathcal T}(F_A(x),A)=
\operatorname{Hom}_{\mathcal U}(x,A)$ compatibly with multiplication.
The marked simple sectors are precisely the $J_Y$. This reasoning
retains multiplicity maps, not just dimensions.

## The Hamiltonian

Every positive local term kills the product vacuum and hence its
induced vector. The generators on (2) are exactly
$$
   \bigoplus_r\left(
      \mathcal H^{\rm gas}_{\iota(\bar r)Y}\otimes1+
                            1\otimes\mathcal H^{\rm pairs}_{r}
               \right).                                       \tag{4}
$$
For example, use first a free charge $x$. On its localized
preparations the commutator action is just the sum of the local
terms acting on the prepared vector. Each term kills the vacuum.
In (2) each finite partial sum acts as the corresponding partial
sums of the two models since all terms lie in $B_0$. Their positive
form sums give the tensor sums (4), by monotone convergence of
positive forms or the joint spectral theorem. They agree with the
commutator on the local core, where distant terms vanish. The
same [core argument](charged.md) gives equality of the self-adjoint
operators. Pass to a summand using (3). This fixes the relative
energy constants and avoids assuming that an arbitrary intertwiner
preserves a choice of charged energies.

All summands $V\subset\iota(\bar r)Y$ obey $e_V=e_Y$. One
inequality follows by $e_{\bar r}=0$ and the other by
$Y\subset\iota(r)V$. Therefore (4) has no energy below $e_Y$.
Its $r=\mathbf1$ term already contains $[e_Y,\infty)$ by the gas
spectrum and the second vacuum. For $r\ne\mathbf1$ the second
generator has no kernel. For $r=\mathbf1$ only the vacuum gas
sector has one, of dimension one. This proves all threshold,
spectrum and kernel assertions before the [change of sites](sites.md).
