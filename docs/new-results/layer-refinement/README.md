# When does a single quantum channel step admit a finer lattice?

Let $B=(B_i)_{i=1}^d$ be a tensor on a bond of dimension $D$. Its transfer
map is $E_B(Z)=\sum_i B_i Z B_i^\dagger$. Write $\chi(E)$ for Choi rank,
the minimum number of Kraus operators. Products of maps denote composition.
All vector equalities below refer to **every positive ring length**. The fine
bond can be arbitrary.

The first test needs only the one-site vector. If $B$ is irreducible and
left canonical, $\chi(E_B)=2$ and $p>1$, then

$$
 B\text{ is }p\text{-refinable}
 \quad\Longleftrightarrow\quad
 E_B=F^p\text{ for a channel }F
 \quad\Longleftrightarrow\quad
 D=2,\quad p\text{ odd},\quad \operatorname{tr} B_i=0\ \text{for every }i .
$$

In particular, a primitive irreducible tensor of Choi rank two admits **no**
such refinement. Yet $p$ independent copies of any tensor can always be
$p$-refined. A fine site can advance one copy while its virtual wires carry the
other copies forward. This raises two questions. Which copies must move
together? Can a completely different factorization use fewer physical letters?

## What changes from the existing result

[De las Cuevas et al., Theorem 4.1](https://arxiv.org/pdf/1708.00029#page=8)
relates refinement to a channel root. In the repository,
[the forward implication](../../../TNLean/MPS/FundamentalTheorem/Refinement/DivisibleOfRefinable.lean)
applies to a single left-canonical periodic tensor. The
[general conditional converse](../../../TNLean/MPS/FundamentalTheorem/Refinement/RefinableOfDivisible.lean)
needs a root fitting the alphabet. A channel root need not be presented with
few enough Kraus operators. The
[peripheral-space construction](../peripheral-refinement.md) treats roots
when the target range lies in its peripheral space.

Here the two new tests decide **existence** in their respective classes.
The rank-two test above allows every bond dimension. The layer test below
also determines the full set of completely positive roots and physical
encodings. Neither assumes that the transfer map is invertible. The
[general selection question](../../paper-gaps/dccsp17_root_kraus_rank_thm41.tex)
remains open.

## A cut versus a repeated step

Let $S=\operatorname{span}\{K_i\}$ for any Kraus representation of a channel
$E$. This space depends only on $E$. For $\chi(E)=2$ in any dimension,

$$
 E=FG,\quad F,G\text{ channels},\quad\chi(F),\chi(G)>1
 \quad\Longleftrightarrow\quad
 \exists A\notin\mathbb C I,\quad AS\subseteq S .
$$

The right side is a linear test. Solve $A K_i=\sum_j B_{ij}K_j$ and check
whether the possible $A$ extend beyond the scalars. If the test succeeds,
every positive length occurs with every factor of rank two. The factors
need not agree. This distinction matters for lattice refinement. See
[Wolf and Cirac, Sections IV and V](https://arxiv.org/pdf/math-ph/0611057)
for channel divisibility and [vom Ende, Section III](https://arxiv.org/pdf/2407.17103)
for criteria involving specified right factors.

**Why the test is sufficient.** Even at higher rank a multiplier lets us
extract a rank-two factor while preserving the remaining rank. For small
$s>0$ the linear equation
$W+s^2 B^\dagger W B=I$ has a positive definite solution by continuity
at zero. Write $W=R^\dagger R$. The stacked matrix with rows $R,sRB$ is
an isometry. The Kraus products of $(I,sA)$ and $RK$ are precisely this
isometric mixing of $K$. Normalize the intermediate bond by the square
root of the first Gram sum. The remaining space is an invertible left
translate of $S$, so the conjugated multiplier permits another step.

**Why it is necessary at rank two.** Write $T,V$ for the Kraus spaces of
$F,G$. Their products span the plane $S$. Some $P\in T$ satisfies $PV=S$.
Otherwise every nonzero image $PV$ is a line. Choose such a $P$ and a
nonzero $x\in V$ killed by $P$. For $Qx\ne0$, the images of $Q$ and $Q+P$
are both the line through $Qx$, so this line contains $PV$. Some such
$Q$ exists by trace preservation. Adding it to matrices killing $x$ shows
that every image lies in the same line, a contradiction. Now every $A$
with $AP\in T$ preserves $S$. If these were all scalar, right multiplication
by $P$ would be injective, hence surjective, forcing $\dim T=1$.

**Why a repeated step is exceptional.** If $E(I)$ is singular, there is a
nonzero left annihilator. Otherwise the multiplier test is equivalent to
the existence of Kraus letters $X,JX$ with $X$ invertible, $J$ nonscalar,
$J^2=\mu I$ and $|\mu|\le1$. Unitarily mix a minimal pair to give its
multiplier matrix equal diagonal entries. Subtract the common diagonal,
then scale and order the two letters. The multiplier exchanges their
lines, and trace preservation forces $X$ to be invertible. Equivalently,
in a regular basis $X,Y$ the ratio $Y X^{-1}$ satisfies a quadratic
equation.

For $E=F^p$ irreducible of rank two, $E(I)$ is invertible. The plane
argument transports rank two and a multiplier to every earlier positive
power. In particular $F$ has the pair above and $\chi(F^2)=2$.
The products $X^2,JX^2,XJX$ imply $XJX^{-1}=aI+bJ$. Squaring gives
$a=0$. Irreducibility excludes a kernel of $J$ and the commuting case,
leaving $XJ=-JX$. For an eigenvector $v$ of $X$, the span of $v,Jv$ is
invariant, so $D=2$. Even words commute with $J$, hence $p$ must be odd.
Odd words anticommute with $J$ and have zero trace. The adjoint channel
has eigenvalue $-1$, excluding primitivity.

Conversely, in dimension two an irreducible pencil contains a unit and
Cayley–Hamilton gives the quadratic test. Tracelessness gives two
anticommuting letters. Their Gram matrices are fixed by the irreducible
unital adjoint and so are scalar. After normalization their conjugations
$A,B$ commute and square to the identity. For odd $p$,

$$
 M_t=\tfrac{1+t}{2}A+\tfrac{1-t}{2}B,\qquad M_t^p=M_{t^p}.
$$

Take the real odd root of $t\in[-1,1]$. This works also at $t=0$.

Formal entry points in
[Refinement](../../../TNLean/MPS/FundamentalTheorem/Refinement) include
`LayerCut.rank_two_divisible_iff`, `LayerCut.rank_two_normal_form`,
`LayerCut.rank_two_chain_of_cut`, `isPDivisibleChannel_rank_two_iff`,
`isPRefinable_rank_two_iff` and `not_isPRefinable_rank_two_primitive`,
all under `MPSTensor`.

## Independent layers and a finite probe test

Group equal layers in rows of length $p$. Advance slot zero of each row
and rotate the row. Blocking $p$ fine sites recovers the full tensor up to
the indicated physical reordering. On a ring of length $N$ the outgoing
bond at $n$ joins the incoming bond at $n+p\bmod N$. Thus the construction
also fixes fine vectors away from multiples of $p$. This construction
needs no irreducibility assumption.

To constrain arbitrary cuts, set
$v(z)=\bigotimes_{i=1}^k(1-z_i,z_i)$. Let the Kraus matrices be

$$
 K_c=P\operatorname{diag}_x(v(z_x)_c)Q,\qquad c\in\{0,1\}^k ,
$$

where $P,Q$ are invertible and the list $(z_x)$ contains a Cartesian
grid of at least three complex values per coordinate. Extra points and
repetitions are allowed. For **any** square completely positive maps
$F,G$ on the same bond with $FG=E_K$, there are a subset $A$ and an
invertible $U$ giving Kraus lists

$$
 P\operatorname{diag}_x(v(z_x|_A)_a)U,\qquad
 U^{-1}\operatorname{diag}_x(v(z_x|_{A^c})_b)Q .
$$

Both cancellation laws hold at this target, even for singular transfer
maps. For an ordered CP factorization, the Choi ranks multiply to $2^k$.
If the target is a channel, **every** nonempty ordered list of positive
integers with that product is attained by channels. Thus there are at
most $k$ nonunitary steps, and for $k>0$ the bound is attained.

The intermediate bond cost of encoding the letters by an isometry $W$
into two registers is the sum over $x$ of the matrix ranks of $Wv(z_x)$.
At the original bond size every output has rank one. Each two-by-two
minor has separate degree at most two, so three settings in each
coordinate determine it identically. A common-divisor argument factors
the rank-one polynomial matrix. Since its entries are multiaffine, each
variable belongs to only one factor. Boolean inputs now show that $W$
splits whole qubits. This finite test permits zero outputs for a general
linear $W$. Compare [Westwick, Theorem 3.4](https://msp.org/pjm/1967/23-3/pjm-v23-n3-p21-p.pdf#page=5).
With four settings, a nonzero minor times any multiaffine polynomial
has separate degree at most three. Evaluation is injective on this
$2^k$-dimensional product space, so at least $2^k$ outputs have rank
above one. On the four-state stack this excludes all nonsplitting
encodings at bonds below $4^k+2^k$.

See `LayerCut.gridTensor_factors_iff`, `LayerCut.HasProductGrid.cancel_left`,
`LayerCut.HasProductGrid.cancel_right`, `LayerCut.HasProductGrid.rank_profile_iff`
and `ReflectionShift.fitsBond_encoded_iff`.

## All roots of a primitive stack

Consider the two letters
$\sqrt{1-t}\operatorname{diag}(-1,1,1,1)$ and $\sqrt t\,S$, where
$(Sv)_x=v_{x+1\bmod 4}$ and $0<t<1$. Stack $k$ such layers and write
$n_u=|\{i:t_i=u\}|$. The stack is primitive, including at $t_i=1/2$,
where the alternating diagonal mode is killed. For $p>0$ the following
are equivalent.

* Every $n_u$ is a multiple of $p$.
* The stack is $p$-refinable.
* Its transfer map has a channel root of order $p$.
* It even suffices to have a positive linear root of order $p$.

For necessity, the diagonal clocks $Z_i(x)=\mathrm i^{x_i}$ are eigenmodes
of rate $1-t_i+\mathrm i t_i$. The squared local spectrum obeys
$H(z)=|z|+|\operatorname{Im}z|\le1$. The inequality
$H(zw)+|\operatorname{Im}z||\operatorname{Im}w|\le H(z)H(w)$
isolates the single-clock spaces in the product. Positivity bounds each
row of the clock action by the sum of the absolute real and imaginary
parts of its entries. The complementary factor saturates this bound.
A root therefore permutes equal-rate clocks with weights. In every
$p$ consecutive steps exactly one weight has modulus below one. The
cycles have length $p$.

For complete positivity the grid factorization also fixes the coherences.
The local grid comes from the four fourth roots of $-1$ by diagonalizing
the reflection–shift pencil. A commuting cut leaves a unitary symmetry
of the transfer map. Its action on clocks is a permutation up to phases.
The isolated reflection removes translations, and simultaneous shifts
make the residual phase a character. In full, choose

1. a permutation $\sigma$ of equal parameters in $p$-cycles,
2. a set $A$ containing exactly one site of each cycle,
3. a character $\eta$ of $(\mathbb Z/4)^k$ satisfying
   $\prod_{r=0}^{p-1}\eta(T^r x)=1$ for all $x$, with $Tx=x\circ\sigma$.

Apply the active local letters on $A$, identities elsewhere, permute
columns from $y$ to $Ty$, and multiply row $x$ by $\eta(x)$.
These data give all CP roots, uniquely as maps. When the divisibility
test passes, their count and Choi ranks are

$$
 C_p=4^{k-k/p}\prod_{u:n_u>0}\frac{n_u!}{(n_u/p)!},
 \qquad \chi(F^j)=2^{jk/p}\quad(0\le j\le p).
$$

Each character factors uniquely through the differences
$(x_i-x_{\sigma i})_{i\notin A}$. A diagonal gauge removes it, and all
roots of the same order are conjugate. Every prescribed $p$-root has
$C_{pq}/C_p$ extensions of order $q>0$, taking $C_{pq}=0$ if divisibility
fails. On a nonempty stack all these roots of order greater than one
are proper in the sense of [Bhat et al., Definition 3.1](https://arxiv.org/pdf/1812.08123#page=4).
This is a family-specific answer to their Problem 3.11.

## What the physical site remembers

For any left-canonical periodic tensor, an isometric embedding of a
$d$-letter site into $p$ sites with $f$ letters each exists exactly if
$d\le f^p$ and some CP root has Choi rank at most $f$. More strongly,
a prescribed isometry working on all positive rings lifts to exact letter
equality on the original bond. First discard components invisible to
positive-length traces. Blocking preserves complete reducibility in the
absence of a common kernel. Matching the remaining blocks by one gauge
then preserves the fine vectors even away from multiples of $p$.
For grid targets the rank bound follows automatically from the product law.

For the reflection–shift stack the minimum is $f=2^{k/p}$ when divisibility
holds. Every isometry has the form

$$
 W_{w,c}=\psi(-c|_{A^c})\prod_{r=0}^{p-1}
 V_{w_r,(c_{\sigma^r(a)})_{a\in A}},
 \qquad V^\dagger V=I ,
$$

with $\psi$ a character on the unmarked coordinates. The fine tensor must
give precisely the vector family of the corresponding cyclic tensor
encoded by $V$. Given any such first refinement, a further step of order
$q$ with $g$ letters exists exactly if $f\le g^q$ and $pq$ divides every
$n_u$. This concerns exact finite steps. It imposes no convergence condition
of the kind studied in [Continuum limits of MPS](https://arxiv.org/abs/1708.00880).

See [the layer modules](../../../TNLean/MPS/Examples/LayerRefinement),
especially `Criterion`, `Classification`, `Counting`, `Continuation`,
`Isometry` and `Repeated`, and
[the general isometry criterion](../../../TNLean/MPS/FundamentalTheorem/Refinement/Prescribed.lean).

## Reproduction and limits

From the repository root with the pinned Lean toolchain and Python 3.10 or later,

```sh
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
python3 docs/new-results/layer-refinement/check_roots.py
scripts/lake_build_locked.sh TNLean
```

The [independent checker](check_roots.py) uses dense integer matrices for
the cyclic blocking identity and fine rings up to length five. For the
root counts it enumerates permutations, all subsets and phase exponents,
then compares Choi matrices by an exact Gaussian-integer inner product.
It finds eight square roots for two equal layers at $t=1/3$ and $t=1/2$,
none for the tested unequal pair, and 96 cube roots for three equal
layers at $t=1/3$. Exhaustiveness over arbitrary CP maps comes from the
proof. The rank-two test concerns channels. No uniqueness of arbitrary
rank-two roots, general bounded-alphabet selection theorem, or continuum
limit is asserted.
