# Which solvable tensors come from bialgebras?

[Wang, §II, Theorem 1 and note 84](https://arxiv.org/abs/2409.17215)
asks whether every solution of the local exchange equations (1) is
obtainable from a finite-dimensional bialgebra by (2). There are two
distinct questions because (1) contains an auxiliary wire as well
as the physical crossing.

| What is kept fixed? | Answer |
| --- | --- |
| The physical crossing | Yes. A smallest bialgebra is obtained by opening every rectangle, including its empty sides. |
| All tensors and endpoint vectors up to a change of auxiliary basis | No in general. Yes for a minimal solution. When the input is cyclic there are two exact linear tests. |

For gates unitary on the whole space there is a stronger conclusion.
Finite solutions exist precisely for crossings from finite-dimensional
$C^*$-Hopf algebras. Thus the gate, with the final swap restored,
is necessarily dual unitary. The last section proves this on paper.
The general converse below does not require unitarity.

## Reading the equations

Write $T_{ij}[a,b]$ for the gate with fixed line order, removing the
final exchange of the two output spaces. On the finite-dimensional auxiliary space
$E$ the data consist of matrices $V_{ij},R_{ab}$, a vector $r$ and
a linear functional $\ell$. In the convention of Wang (A17)–(A19),
the equations are

$$
 \begin{aligned}
 R_{ab}V_{ij} &=\sum_{k,c}T_{kj}[c,b]\,V_{ik}R_{ac},\\
 \ell V_{ij}&=\delta_{ij}\ell,\qquad
 R_{ab}r=\delta_{ab}r,\qquad \ell r=1.
 \end{aligned} \tag{1}
$$

In the bialgebra construction $E=A$ with unit $r=1$, counit
$\ell=\epsilon$, representation $\rho$ and corepresentation $v$.
The three tensors have entries

$$
 T_{ij}=\rho(v_{ij}),\qquad
 V_{ij}x=xv_{ij},\qquad
 R_{ab}x=(1\otimes\rho_{ab})\Delta x. \tag{2}
$$

**The smallest counterexample.** Take one value for each line index,
$T=1$, $R=I$ and

$$
 V=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
 r=\binom{1}{0},\qquad \ell=(1,0).
$$

These solve (1). The two vectors $r,Vr$ span, so no smaller invariant
subspace contains the input. Yet (2) would make $r,Vr,V^2r$ group-like,
meaning $\Delta x=x\otimes x$. The relation $V^2r=2Vr-r$ would have
to survive the split. Reading the second coordinate on each copy gives
$4=2$. A basis change cannot fix this. In dimension one (1) forces
$V_{ij}=\delta_{ij}$, $R_{ab}=\delta_{ab}$ and the identity gate,
which do arise from $\mathbb C$.

The same obstruction works over an entangling gate. For bits use
$T_{ij}[a,b]=\delta_{ij}\delta_{ab}(-1)^{ia}$, Pauli matrices $X,Z$
and the preceding Jordan matrix $J=V$. Set

$$
 V_{ij}=\delta_{ij}X^i\otimes J,\quad
 R_{ab}=\delta_{ab}Z^a\otimes I,\quad
 r=|0\rangle\otimes e_1,\quad
 \ell=(\langle0|+\langle1|)\otimes e_1^* .
$$

Equation (1) follows from $ZX=-XZ$. The same contradiction applies
to $V_{00}$ since the off-diagonal $v_{ij}=V_{ij}r$ vanish. The
two-dimensional Pauli part alone realizes the gate.

## Why the same physical gate always has a bialgebra model

There is a simple way to recognize the correct space. Feed a word of
$V$'s from the right and measure a word of $R$'s from the left.
A row of the measurement table is everything that can be learned
about a prepared vector.

More explicitly, for $p=((i_1,j_1),\ldots,(i_n,j_n))$ and
$q=((a_1,b_1),\ldots,(a_m,b_m))$ set

$$
 x_p=V_{i_nj_n}\cdots V_{i_1j_1}r,\qquad
 f_q=\ell R_{a_1b_1}\cdots R_{a_mb_m}.
$$

Commuting the $R$'s past the $V$'s with (1) gives exactly the open
rectangle of $T$ with the indicated labels. Each exchange supplies
one tile. The last three identities close the unused lines. Thus

$$
 Z(p,q)=f_q x_p.
$$

This equality is also valid with either word empty. The table depends
only on $T$, with rank at most $\dim E$. Put $b_p=Z(p,-)$ and let $A$
be their span. Here $A$ denotes Wang's algebra of corepresentation
coefficients, denoted $B$ in the open-boundary note. The [open rectangle proof](open-rectangle-reconstruction.md)
applies unchanged with the empty sides included. Joining words and
splitting layers give

$$
 b_p b_{p'}=b_{pp'},\qquad
 \Delta b_{IJ}=\sum_K b_{IK}\otimes b_{KJ}.
$$

The empty **word** gives the unit. Reading the empty **stack** gives
the counit $\epsilon(b_{IJ})=\delta_{IJ}$. Hence $A$ is a bialgebra.
Take $\rho$ to read a single layer and $v_{ij}=b_{(i,j)}$. These give
(2) for precisely the original gate.

This construction also explains the minimum. On the span of the
$x_p$ the map $x\mapsto(f_q x)_q$ has image $A$ and kernel exactly
the vectors missed by every reading. It intertwines $V_{ij}$ because
appending a letter multiplies by $v_{ij}$ on the right. It intertwines
$R_{ab}$ because appending a layer to $q$ reads
$(1\otimes\rho_{ab})\Delta$. The span is invariant under both families
by (1). The image has the same endpoints and attains the rank bound.
Consequently every smallest solution is isomorphic to (2) on $A$.
Any other minimum bialgebra realization has matching products and
coproducts on the spanning words. Thus its bialgebra isomorphism
respecting both markings is unique.

The table gives a gate-only classification even if a solution to (1)
has yet to be found. Include sizes zero through $k$ on each axis.
The gate has a solution of dimension **at most** $k$ exactly when the
joint rank is at most $k$. Indeed the rank starts at one at $(0,0)$,
and the neighboring-rectangle proof shows that each step increases
it strictly until saturation. This tests existence in any finite bound.

## Can we keep the auxiliary wire itself?

Suppose the $x_p$ span $E$. This is cyclicity of the input, decidable
by taking successive spans. Keeping (1) exactly is possible in (2)
if and only if the following two linear systems are soluble on $E$.

$$
 \begin{array}{ll}
 L_{ij}r=V_{ij}r,& L_{ij}V_{kl}=V_{kl}L_{ij},\\
 \Delta r=r\otimes r,&
 \Delta V_{ij}=\displaystyle\sum_k(V_{ik}\otimes V_{kj})\Delta .
 \end{array}
$$

Necessity uses left multiplication for $L_{ij}$. For sufficiency,
any product of the $L$'s acts by prefixing its word to $x_p$, since
the $L$'s commute with every $V$. An operator commuting with every
$V$ is determined by its value on $r$. Thus prefixing is linear in
the prefix vector. This gives a well-defined product $x_p x_q=x_{pq}$.
Associativity and the unit follow on words. The second system forces
the matrix-coefficient coproduct on every word, so it is multiplicative
and coassociative. The equations for $\ell$ give its counit and make
it a character.

Finally put $\rho(x)_{ab}=\ell R_{ab}x$. Applying $\ell$ to the exchange
gives $\rho(V_{ij}x)=\rho(x)T_{ij}$ and $\rho(r)=I$, so $\rho$ is a
representation. Starting at $r$ and appending a letter, both $R_{ab}$
and $(1\otimes\rho_{ab})\Delta$ satisfy exactly the same exchange
equation. They therefore agree. This proves (2) with all the supplied
data and also proves uniqueness. By transposing (1) and exchanging
the axes the same test works when only the readings span the dual.

This converse concerns the equations in Wang's note [84]. It uses
ordinary bialgebras throughout. It imposes no antipode, adjoint,
unitarity or irreducibility condition. The argument does not claim
that a particular nonminimal auxiliary enlargement invisible at both
ends can always be retained.

## What if the physical gate is unitary?

Assume both line dimensions are positive. For a unitary $T$ on the
**whole** tensor product the following are equivalent for every $k$.

1. Equation (1) has a solution of auxiliary dimension at most $k$.
2. The positive rectangle table has total rank at most $k$.
3. $T$ has a model (2) on a finite-dimensional $C^*$-Hopf algebra of
   dimension at most $k$, with a star representation and a unitary
   corepresentation.

The equivalence says that allowing arbitrary auxiliary matrices in
(1) does not enlarge the class of physical unitary gates. The little
Jordan solution above explains why one may have to change those matrices.

**Proof.** First assume only that $T$ is invertible. If the positive
table has finite rank then so does the table with empty sides, since
only one row and one column are added. Let $A$ be its finite row
bialgebra as above and $B=A^*$ the column bialgebra. Their canonical
element $c$ is represented on each pair of tensor powers by the
rectangle of crossings, up to the fixed exchange of the two axes.
Each rectangle is invertible since it is a product of invertible local
matrices.

Choose finitely many sizes on each axis whose direct sums give faithful
representations of $A,B$. Such sizes exist by finite dimension since
all entries together separate. On those sums $c$ is invertible, so
its inverse is a polynomial in it by Cayley–Hamilton. In particular
$c^{-1}$ belongs to $A\otimes B$. Define $S$ uniquely by
$(S\otimes1)c=c^{-1}$. Pairing $cc^{-1}=c^{-1}c=1$ against $x\in A$
on the second leg gives the two antipode identities

$$
 x_{(1)}S(x_{(2)})=S(x_{(1)})x_{(2)}=\epsilon(x)1 .
$$

This proves that **invertibility alone** already upgrades the finite
bialgebra to a Hopf algebra. The matrix $v=(v_{ij})$ over $A$ is
invertible with inverse $(S(v_{ij}))$. Its entries lie in the ideal
spanned by positive words. Thus that ideal contains $1$. The same
argument on $B$ shows that positive columns also span. The positive
and full ranks therefore agree.

Now use unitarity. The represented $c^{-1}$ is precisely $c^\dagger$.
The left leg span of $c$ is the entire represented $A$. Hence the
left leg span of $c^\dagger$ is its adjoint space, which lies in $A$
because $c^{-1}\in A\otimes B$. The same holds on $B$. Both algebras
are therefore finite-dimensional $C^*$-algebras. Enlarging either
faithful direct sum gives the same adjoint on restriction, so the
representations at **every** size preserve it. The coproducts preserve
it by the cut identities tested in all pairs of sizes. The counits
are the zero-length evaluations. The identity $(S\otimes1)c=c^\dagger$
gives the dual star formula. Finally the one-layer representation is a
star representation and $v$ is unitary by evaluating it on the same
separating family. This proves the upgrade. The converse follows from
(2) and Wang's Theorem 1. ∎

By involutivity of the antipode of a finite $C^*$-Hopf algebra the
partial transpose of $T$ is unitary too. Indeed $S(v_{ij})=v_{ji}^*$,
and applying the antipode to the two unitarity identities gives
unitarity of the transposed matrix. With the final swap restored this
is dual unitarity, as in Wang, Theorem 2 and Appendix B. No such
deduction applies to the constrained spaces of his §V.

A useful test is $T=\mathrm{SWAP}$ in fixed line order with equal
dimension $d>1$. It squares to one. Nevertheless an $n$ by $n$ square
of exchanges routes each input to the opposite axis without copying
or discarding any index. Its table at that size is a permutation matrix
of rank $d^{2n}$. Thus a finite period on the tile cannot replace
the open rectangle condition.

The closest comparison is [Banica, Theorems 1.1 and 5.1](https://arxiv.org/abs/math/9804016),
which constructs minimal Hopf models and treats twisted biunitaries.
Here finite rank comes directly from the exchange relations and
arbitrary endpoints. Neither a Hopf model nor partial-transpose
unitarity is given in advance. This application uses the ordinary
unital equations (1). For noninvertible tensors with proper supports
see the separate [weak Hopf argument](open-rectangle-reconstruction.md#weak-hopf-recognition).


## Proof status

The proposed resolution of note 84 distinguishes a solution of the
equations from its physical gate. It makes no priority claim. The
[verification commands](open-rectangle-reconstruction.md#verification)
include the following results.

* In `MPOTensor.Rectangle.Unital`, `modelBialgebra` gives the
  bialgebra with `comul_word`, `counit_word` and `readout_letter`.
* In `MPOTensor.Rectangle.Exchange`, `regular` constructs (1) from
  that bialgebra. `exists_exchange_iff` proves exact bounded existence
  in terms of its dimension. `regular_of_minimal` gives the simultaneous
  basis change and `jordan_not_regular` proves the obstruction on the
  original two-dimensional wire.

The bounded square with the two empty sides, the direct description
of the nonminimal quotient, the two linear tests, the entangling
version of the counterexample and the unitary upgrade are paper
arguments. The corresponding square test for positive lengths is
checked in Lean. The two versions have different initial ranks.
