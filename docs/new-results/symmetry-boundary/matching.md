# One broken match gives the required energy floor

This is the local construction in the [path theorem](paths.md).
It also gives a way to enforce positive costs for nonlocal lines
without prescribing their individual prices.

Use a connected commutative Q-system $B$ in $\mathcal U=Z(\mathcal C)$,
where $\mathcal C$ is unitary fusion. The construction also works
for a finite indecomposable unitary multifusion category. Put
$\mathcal D=\operatorname{Rep}_{\mathcal C}(B)$, the category of
right modules over the underlying algebra, with left action obtained
by passing $B$ through the object and then acting on the right.
Write $F$ for forgetting to $\mathcal C$. Use the half-braiding and
relative tensor product convention of the local extension. The
free functor $X\mapsto X B$ is monoidal and the center of
$\mathcal D$ identifies with $\mathcal U_B^0$.

Take a site $Y$ containing all simples of $\mathcal D$. Take a
pure periodic state $\eta$ on that chain, annihilated by positive
finite-range terms $h$. Let $X=F Y$, with unused summands added if
necessary. The free site $X B$ contains $Y$. The net $N$ of
$\mathcal C$ on $X$ has its extension $P=|B|$ with site $XB$ by
[the local extension theorem](infinite.md). In the formulas we first
use $X=FY$. In fact it contains all simples of $\mathcal C$, since
each simple occurs in the underlying object of its free module.

## Two versions of the same projection

Use the normalization $m m^*=\nu 1_B$ for multiplication, with
unit of norm one. Write $\rho:Y B\to Y$ for the right action,
$\lambda=\rho c_{B,Y}$ for the left action. Standard unitary
modules have $\rho\rho^*=\nu1_Y$. The isometry
$v=\rho^*/\sqrt\nu:Y\to X B$ defines a projection $p=vv^*$ in
the extended site algebra. Lift $\eta$ by this isometry as in
[the site enlargement](sites.md), giving $\widetilde\eta$ on $P$.
We use its restriction $\omega$ to $N$.

In $N$ the two-site matching projection $q$ is the projection onto
$F(Y\otimes_B Y)\subset X X$. Explicitly
$$
          q=\nu^{-1}(1_Y\otimes\lambda)(\rho^*\otimes1_Y).
$$
This is the separability idempotent. Neighboring copies commute
since the left and right actions commute on the middle object.
In $P$ the key identities are
$$
       q_{i,i+1}p_i=q_{i,i+1}p_{i+1}=p_i p_{i+1}.              \tag{1}
$$
Here is a direct check, including the crossing on the first site.
Identify the free two-site object with $X X B$.
There are two right module actions on $X X$,
$$
       r_1=(\rho\otimes1)(1\otimes c_{B,X}^{-1}),
       \qquad r_2=1\otimes\rho .
$$
They act on the first and second site respectively. Put
$v_j=r_j^*/\sqrt\nu$. The two site projections are $v_jv_j^*$.
Indeed moving the trailing algebra factor left through $X$ gives
the first free identification, and the second needs no crossing.
The overlap is $v_2^* v_1=q=v_1^* v_2$ by the displayed formula
for $q$. Balancing gives
$$
         q r_1=q r_2=r_2(q\otimes1_B).
$$
For the first equality use $q(\rho\otimes1)=q(1\otimes\lambda)$
and undo the crossing. The second is right linearity of the matched
subspace. In particular $q$ intertwines the first right action
with the second. Its adjoint, again $q$, intertwines in reverse
since these are unitary modules. Thus for $j\ne k$,
$$
      v_j v_j^*(q\otimes1_B)=v_j q v_k^*
                                    =v_j v_j^*v_k v_k^* .
$$
The site projections commute by locality. Taking adjoints
gives (1). This computation retains the full matching equation, including
the case of a nontrivial half-braiding.

## An end far away reads the full extension

In the GNS representation of $\widetilde\eta$, $p_j\to1$ strongly
at either end by testing vectors made with local operators. For
$d\in P(I)$ and $j$ to its right there is a symmetric observable
$d_j\in N([\min I,j])$ of norm at most $\|d\|$ with
$$
                             d_j p_j=d p_j .                   \tag{2}
$$
Indeed on the free powers to the left tensored over $B$ with the
last allowed site $Y$, the underlying object is exactly the
ordinary tensor power of $X$ including that last site. Use the
underlying morphism of $d$ tensored over $B$ with the identities.
This underlying map preserves the right $B$ action on the final
factor. Inserting the adjoint of that action, divided by
$\sqrt\nu$, therefore intertwines it with the action of $d$.
This verifies (2).
Thus the symmetric observables are weakly dense in the action of
$P$, and $\omega$ is pure and cyclic on the very same Hilbert space.
This also holds simultaneously in any finite family of DHR sectors
of $P$, where $p_j\to1$ on local preparations. Taking the strong
limit in (2) identifies the intertwiners before and after restriction.

The absorption algebra $A$ of $\omega$ contains $B$ through the
action of $P$ on this space. It is commutative by [locality](locality.md).
The internal end in $Z(\mathcal D)=\mathcal U_B^0$ is $A$ viewed
as a local $B$-module with its induced product. Indeed for each
local $B$-module $M$ the representation of $P$ with $M$ added
restricts to the right $A$-module $M\otimes_B A$ by evaluation.
By (2) its maps back to the vacuum are
$$
 \operatorname{Hom}_{A}(M\otimes_B A,A)
                   =\operatorname{Hom}_{B}(M,A).
$$
Composition is multiplication of the evaluations.
Site enlargement does not change that internal end.
In particular trivial absorption on the inner chain means exactly
$A=B$ on the symmetric chain.

## The two-sided test for an intact match

For a simple right $A$-module $a$, use the two lifts of its
representation on $N$ to $P$. They use the left $B$ actions
obtained by either crossing on the right module restricted to $B$.
Concretely these are the two one-sided constructions of
[Evans–Jones, Definition 3.14 and Theorem 3.15](https://arxiv.org/abs/2507.05185)
at the full extension by $A$, restricted to the intermediate
extension by $B$. Their space is the same $H_a=a\otimes_A H$
and they agree on $N$. Denote them by $\pi_+,\pi_-$. In one
lift $p_j\to1$ strongly to the left, and in the other to the right.
For instance on a dense vector $x\otimes\Omega$ made with a
one-sided localizing frame this follows from commutation with
$p_j$ on that side and $p_j\Omega=\Omega$.

Suppose a vector $\xi\ne0$ satisfies every match $q_i\xi=\xi$.
In **each** lift the adjoint of (1) gives
$p_i\xi=p_{i+1}\xi$. Hence these vectors are constant along the
chain. Their strong limit at the good end is $\xi$, so both
lifts have $p_i\xi=\xi$ for every $i$.
By (2), $\pi_+(d)\xi=\pi_-(d)\xi$ for every local $d\in P$.
Apply this also to $d b$ for local $b\in N$. Irreducibility on
$N$ makes the two representations equal. Equality means equality
of the two left $B$ actions by the fully faithful correspondence
of [the extension argument](infinite.md), applied to maps
$B a\to a$ of right $A$-modules. Thus $a$ must be local over
$B$. This is the step that detects a line even when the state on
the inner chain has no spectral gap.

## The Hamiltonian

Use $J(1-q_i)$ at every bond, $J>0$. For each term $h$ on an
interval $I$ take its underlying map on $F(Y^{\otimes_B |I|})$
extended by zero on the complement in $X^{\otimes |I|}$.
It is positive, local, and kills the lifted state. On the range of
the extended projections throughout $I$ it acts by the original
term. This follows by iteration of the free identification in (2).
It commutes with the matches inside $I$ by support and at the two
ends by left and right $B$-linearity. Take the positive form sum,
which agrees with the charged Hamiltonian by the [local core
argument](arches.md).

On the complement of the joint matched subspace the energy is at
least $J$, since the commuting deficits sum to at least one there.
In a nonlocal sector this has a direct finite proof. On a local
preparation $\xi$, all but finitely many bonds already match.
Applying $q_i$ removes its own deficit and cannot increase any
other, by commutation and contractivity. The loss of squared norm
is $\|\xi-q_i\xi\|^2$. The final vector matches everywhere and
therefore vanishes. Thus the initial sum of deficits is at least
$\|\xi\|^2$, giving threshold at least $J$ by the core argument. For the local ones use the DHR representations $M$ of $P$
above. Their restrictions exhaust the $B$-local $A$-modules by the
same adjunction. In these spaces the joint matched subspace is
precisely $p_i=1$ at every site by (1) and propagation from infinity.
It is the old Hilbert space on $Y$ by [site compression](sites.md).
The positive Hamiltonian acts there by the old generator. This
proves the assertion for all spectra and kernels **below $J$**,
including multiplicities of vacuum copies. No claim on the
high-energy spectrum is required.
