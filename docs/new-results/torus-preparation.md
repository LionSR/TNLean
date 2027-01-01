# How a product input gives a partial cycle

A vertical strip can miss both ends of a horizontal test. The
[contact argument](torus-horizontal.md) controls the cost of
filling holes along those ends. Here we turn that information
bound into a circuit on two disjoint seams.

## What is proved

Let $u$ be the pure state on the $m\times n$ torus obtained from
a translation-invariant density of a unique gapped ground state on
the $n\times n$ square. The [rectangle theorem](torus-horizontal.md)
allows shortening and enlargement. It needs the gap on the square
alone.

Choose $b\le h$ with $16h+8b\le\min(m,n)$. Divide the columns
into $p=\lfloor m/(8h)\rfloor$ cells. Take a horizontal band $Y$
with at least $4h$ rows on either side of the cut, meaning that
both $Y$ and its complement have at least $4h$ rows. Center one
collar of height $4h$ on each boundary line.

There is a pure extension $z$ of $u$ to auxiliary registers and
one layer $U$ of disjoint unitary gates, one per cell in each
collar. For **every** $k\ge1$ put $\Psi=z^{\otimes k}$ and
$V=U^{\otimes k}$. There are unitaries $P,Q$ on disjoint sets
of sites such that

$$
  VR_LV^\dagger=R_Y P Q,\qquad
  \operatorname{Re}\langle R_Y P Q\Psi,\Psi\rangle
       \ge \exp(-4kpC).
$$

Here $R_Y$ cycles the replicas of the physical spins in $Y$.
$L$ is one entire input register. $P$ and $Q$ may also act on
auxiliary sites. Their physical supports are contained in the
first and second collar respectively. $C$ is the uniform contact
bound. In particular, when $k=2$ this gives a positive overlap
independent of size at fixed aspect and collar ratios.

The state on the physical spins is **exactly** $u$. The auxiliaries
are part of the overlap witness. No tensor representation of a
ground-state family follows from this step alone. The estimate
allows the swap error to stay of order one.

## 1. Fill a gap with an actual unitary

Write $A,C'$ for the retained parts on opposite sides of the
band. A gap $B_i$ has an adjoining set $S_i$, called its shoulder.
The slabs $S_i\cup B_i$ are disjoint. The relevant cost is

$$
 D=I(A:C')+\sum_i I(B_i:(S_i\cup B_i)^c).
$$

For the tapered gaps the first term is at most $2pC$ and there are
$2p$ further terms, each at most $C$.

The [independent insertion theorem](torus-square-comparison.md)
provides matrices $K_i$ on the slabs. Each satisfies
$\operatorname{tr}_{B_i}K_i^\dagger K_i=I_{S_i}$. Acting on the two
independent retained marginals by the maps
$X\mapsto K_i(X\otimes I)K_i^\dagger$ gives target test probability
at least $e^{-D}$.

To realize one such map, take a normalized Bell pair on $B$ and
a partner of the same size. Write $d=q^{|B|}$. Let $x$ be the input
including all other systems. For every test $O$ outside the slab
and its partner,

$$
 d\langle x,K^\dagger K O x\rangle
  =\langle x,(\operatorname{tr}_B K^\dagger K)O x\rangle
  =\langle x,O x\rangle .
$$

The first equality follows by transferring a matrix on a Bell half
to its partner by transpose. Thus $\sqrt d\,Kx$ and $x$ purify
the same exterior. A unitary on the slab and partner takes one
to the other. Do this independently at each slab. Disjointness
allows the individual vector identities to be multiplied.

## 2. Keep the output of the target test

Use four registers per site. The first two start in independent
copies of $u$. The third and fourth start in Bell pairs. Read each
physical site from the first register on $A$, the second on $C'$,
and the third on a gap. Call the resulting embedding $f$. Let $g$
be the fourth register. The seed $\phi$ is a product across the
entire first register $L$ and its complement.

Test $U\phi$ against $u$ on the physical sites only. With $T$ the
projector for this test, take

$$
 \alpha=\|TU\phi\|,\qquad z=TU\phi/\alpha .
$$

Then $\alpha^2\ge e^{-D}$. The physical marginal of $z$ is exactly
$|u\rangle\langle u|$, so $z$ has the form $u\otimes e$ in the
physical and remaining coordinates. This step also fixes the
spectator state $e$ for all replica counts.

## 3. Cycle, then separate the seams

The largest squared Schmidt coefficient of $U^\dagger z$ across
$L$ is at least $\alpha^2$ by comparison with $\phi$. Cycling $L$
on $k$ copies gives the sum of the $k$th powers of these squared
coefficients. Keeping just the largest gives the claimed score.

It remains to identify the operator. Suppose cuts $E,E'$ agree off
a zone $Z$, and $W$ acts inside that zone. The common exterior
cycle commutes through $W$, leaving

$$
 W R_E W^\dagger =
 R_{E'}\big(R_{E'\cap Z}^{\dagger} W R_{E\cap Z} W^\dagger\big).
$$

The parenthesis acts only in $Z$. For the two collars $S,T'$, take
zones $(f(S^c)\cup g(T'))^c$ and $f(T')\cup g(T')$. They are
disjoint. Outside their union all sites are physical, and $L$
agrees with $f(Y)$ there. Change the cut once per zone. The two
corrections commute. This proves an identity of operators and
retains the original cell decomposition of $U$.

## A check with three spins

Use the target $(|000\rangle+|111\rangle)/\sqrt2$ in order $A,B,C'$.
Retain $A,C'$ and fill $B$ with shoulder $A$. Both information
terms are $\log 2$, so $e^{-D}=1/4$.

Take $K=\sum_{a=0,1}|a,a\rangle\langle a,0|$. The input has two
independent fair bits $a,c$. On the Bell pair $B,g(B)$ apply
controlled-X from $B$ to its partner, then Hadamard on $B$.
This leaves $|00\rangle$. Copy $a$ into $B$ by controlled-X.
The physical result is the uniform mixture of $|a,a,c\rangle$.
Two of the four strings pass the target test with probability
$1/2$ each, giving $1/4$ overall.

The projected vector is the target times a Bell state between
the two unused pairs of spins, with logical basis $|00\rangle$,
$|11\rangle$. Undo the gates. One ordinary Bell pair across
$A,C'$ and one logical Bell pair cross $L$. The restored pair
on $B,g(B)$ lies entirely outside $L$. Thus the four nonzero
squared Schmidt coefficients are all $1/4$. The cycle expectation
is $4^{1-k}$, above the guaranteed $4^{-k}$. This example checks
the finite insertion and cycle argument independently of any
Hamiltonian assumptions.

## Proof map

In `TNLean.PEPS.TorusPreparation` the argument reads as follows.

| Step | Lean declarations |
| --- | --- |
| Bell transfer and one gate | `BellOn.trace`, `BellOn.restrict`, `BellOn.unitary` |
| Multiply the disjoint gates | `Gates.simultaneous`, `dilate`, `recovered_overlap` |
| Construct and test the seed | `seed_independent`, `seed_rank`, `prepare`, `select_target`, `exists_prepared` |
| Cycle the input | `rotation_overlap`, `layer_adjoint`, `Prepared.cycle` |
| Change the two regions | `one_seam`, `two_seams`, `Prepared.factor`, `Prepared.join` |
| Apply the contact estimates | `horizontal_split`, `horizontal_cost`, `horizontal_join`, `square_joins` |

The entry point is
`lake build TNLean.PEPS.Approximation.TorusPreparation.Square`.
