# Why a limiting channel gives an algebra embedding

This is a finite categorical lemma used in
[the operator argument](resolution_limit.md). Think of a possible
mixed extension as a space carrying commuting left and right actions.
The charge test will force that space to contain a single copy of
the desired boundary with its actions intact.

Let $\mathcal U$ be nondegenerate braided unitary fusion, let
$B$ and $C\subseteq A$ be connected commutative Q-systems, and let $T$ be a unitary $B$-$A$
bimodule containing $A$ as a right module. Write $p_Y$ for the
projection of $YB$ onto its local part. Suppose that for every
$Y\in\mathcal U$
$$
 p_Y\otimes_B1_T\text{ fixes all summands of }YT
                 \text{ that are local over } C .              \tag{1}
$$
Here localization is checked after restricting the right action
from $A$ to $C$. We prove there is an embedding $B\hookrightarrow C$
and a $B$-$A$ isometry $A\to T$ using that embedding.

## A charge can pass the action in two ways

Take a right $A$ embedding $i:A\to T$, write $i_0$ for its
restriction to $C$ along the inclusion, and let
$$
       J:B C\longrightarrow T,\qquad J=\nu(1_B\otimes i_0)
$$
use the left action $\nu$ of $B$ on $T$. This is a $B$-$C$
bimodule map. Its nonzero image $W$ contains the range of $i_0$.

Take a local $C$-module $M$ and any right module map
$u:M\to YC$. Induction $M\otimes_C A$ is local over $C$, since
$A$ is local over $C$. Thus the image of $(1_Y\otimes i_0)u$
lies in the part fixed by (1). On that part the two induced
left actions of $B$ coincide. Indeed on a local summand of $YB$
the actions obtained by either crossing agree by definition.
On the free module they are crossing past $Y$ followed by
multiplication, since $B$ is braided commutative. Tensor over
$B$ with $T$. Written out, this says
$$
   (1_Y\otimes J)(c_{B,Y}\otimes1_C)(1_B\otimes u)
  =(1_Y\otimes J)(c^{-1}_{Y,B}\otimes1_C)(1_B\otimes u).         \tag{2}
$$

## What is the image of this map?

Work in $\mathcal D=\mathcal U_C$ with the
[minus convention](soft.md). By
[Davydov et al., Corollary 3.30](https://arxiv.org/abs/1009.2117)
the two central lifts to $Z(\mathcal D)$ are the free modules
$F(Y)=YC$ and the local modules $M$ with reversed braiding.
They centralize one another and give the two factors of the center.
Write $c_{Z,V}$ also for the half-braiding of a lifted object $Z$
through an arbitrary $V\in\mathcal D$.

Under the free tensor identifications, (2) compares
$c_{F(B),F(Y)}$ with $c^{-1}_{F(Y),F(B)}$, precomposed by
$1_{F(B)}\otimes_C u$ and postcomposed by $1_{F(Y)}\otimes_C J$.
Here $J$ is a morphism in $\mathcal D$. On the first side slide
$u$ through the half-braiding of $F(B)$. The resulting crossing
with $M$ equals $c^{-1}_{M,F(B)}$, so we can slide $J$ by
naturality for $M$. On the other side slide $J$ by naturality
for $F(Y)$. Cancel the epimorphism onto $W$ and restrict the
crossings to $W$. This gives
$$
        c_{F(Y),W}(u\otimes1_W)
                   =(1_W\otimes u)c_{M,W},                     \tag{3}
$$
where all products in this display are in $\mathcal D$.

Bending $M$ in (3) says that every map $v:\mathbf1\to Z$ to the
underlying object of any central simple $Z=F(Y)\otimes\bar M$
can be slid past $W$ unchanged. These are all central simples by
the center decomposition. Only copies of the tensor unit can
pass this test. Indeed for any simple summand $a$ of $W$, all
operators
$$
          (1_a\otimes w)c_{Z,a}(v\otimes1_a),\qquad
                                     w:Z\to\mathbf1,
$$
then equal $(wv)1_a$, their value on the unit times $1_a$.
But these families span arbitrary choices of a scalar for each
simple $a$ by [central induction](collars.md) with both outer
objects equal to the unit. A nonunit label could be assigned a
different scalar. Consequently $W$ is a sum of copies of $C$ as
a right $C$-module.

## Selecting a single copy

Choose a simple $B$-$C$ bimodule quotient $P$ of $W$, giving an
epimorphism $q:BC\to P$. This quotient is semisimple as a right
$C$-module, still a sum of copies of $C$. We show there is only
one copy. This step is needed because a matrix-valued action alone
would not yet give a map of algebras.

Each $s:\mathbf1\to B C$ acts on $P$ by applying the left action
of $B$ and the right action of $C$, moving the $C$ leg through
$P$ by $c_{C,P}$. This operator is a bimodule endomorphism.
For the left action, slide the incoming $B$ past $s$ by naturality
and remove the $B,B$ crossing by braided commutativity.
For the right action, the two left and right $C$ actions commute
by the half-braiding law and braided commutativity of $C$.
More explicitly, writing the right action as $\rho$, the induced
left action $\lambda=\rho c_{C,P}$ commutes with $\rho$ by the
module law and $m_C c_{C,C}=m_C$, and satisfies
$$
 \lambda(1_C\otimes\nu)=
          \nu(1_B\otimes\lambda)(c_{C,B}\otimes1_P).
$$
Thus $\nu(1_B\otimes\lambda)(s\otimes1_P)$ commutes with both
actions. Simplicity makes it scalar.

Put $v=q(\eta_B\otimes\eta_C)$ using the two units. Naturality
at $v$ shows $q s$ is this same scalar times $v$. Every map
$\mathbf1\to P$ lifts through $q$ by semisimplicity, so these
maps span at most one dimension. They span exactly one since
$P$ is a nonzero sum of copies of the connected $C$.
Therefore $P\simeq C$ as a right module.

Transfer the left action of $B$ to $C$ by a unitary right-module
identification. A right-linear left action is multiplication by
$\theta:B\to C$, its value at the unit on the right. The action
identities give a unital algebra homomorphism. It is an isometry
since $\theta^*\theta$ is an endomorphism of the simple regular
left $B$-module and both units have norm one. Use here the unitary
module structures, so adjoints of intertwiners are intertwiners.
Finally split the quotient in the unitary bimodule category to
obtain $C\to T$, and extend by the right $A$ action to
$C\otimes_C A=A\to T$. The result is nonzero already on the
unit and is $B$-$A$ linear. Normalize to an isometry using
simplicity of the regular right $A$-module. This proves the lemma.
