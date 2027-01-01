# Entropy per site and what can be hidden at infinity

For an ordinary spin chain in a translation-invariant pure state,
[Liu–van Luijk, Theorem 2.2](https://arxiv.org/abs/2609.13550)
identify zero entropy density with half-chain Haag duality.
Here is a version for **fusion chains**. An interval algebra can
have many blocks. It is important to discard a site by the correct
weighted partial trace, since the adjacent intervals do not in
general give tensor factors.

Use the chain $B$ with site $X$ in the unitary fusion category
$\mathcal C$. Block so that $X$ contains every simple, and so that
the state $\omega$ is translation invariant. Work in its cyclic GNS
representation. Set

$$
     N_b=\pi(B_{\le b})'',\quad R_b=\pi(B_{>b})'',\quad
          \widehat N_b=R_b'.
$$

Always $N_b\subseteq\widehat N_b$. Half-chain Haag duality means
equality. In words, everything commuting with the right half can be
approximated weakly by bounded observables on the left half.
No gap or Hamiltonian is assumed.

## Result

Let $S_n$ be the von Neumann entropy of the state on
$\operatorname{End}(X^n)$, represented once on each simple block,
including the classical entropy of the block probabilities.
Then $s=\lim S_n/n$ exists. The following conditions are equivalent.

1. $s=0$.
2. Half-chain Haag duality holds.
3. $\widehat N_b\subset N_{b+k}$ for some finite $k$.
4. There exists a **faithful normal conditional expectation** from
   $\widehat N_b$ onto $N_b$.

One blocked cut suffices. In (3) even a single inclusion implies
equality at that cut without periodicity. In (4) no bound on index is
required. Thus in particular there can be no proper finite-index
defect. The argument only needs cyclicity in the global representation,
so it also applies to a mixed periodic state. This does not assert
zero entropy density for every pure periodic state. That would
include the [open spin-chain question](https://arxiv.org/abs/2609.13550).

In the [finite-window test](purity.md), subexponential growth of
levels in the indicated fixed energy window is sufficient for (1)
when imposed at **every fixed width**, by the following argument.
If the interval mean exceeds its minimum by at most $C$, at most
$C/W$ of the state lies above the window of width $W$.
Dephasing at that threshold gives
$S_n\le\log 2+\log M_n(W)+(C/W)n\log d_X$, since the sum of the
block sizes is at most $d_X^n$. Take a lower limit in $n$, then let
$W$ increase. A single fixed width suffices for the order-two
purity test there, which is weaker than this entropy test.

For a pure state this gives the exact assumption of
[Evans–Jones, Definition 5.5 and Theorem 5.6](https://arxiv.org/abs/2507.05185)
with zero enlargement. The [exterior field formula](exterior.md)
then identifies the interval extension algebra with
$N_a'\cap N_b$ for $(a,b]$. After adjoining the absorbed fields
the two half-chain von Neumann algebras are unchanged. Indeed every
adjoined operator localized in the left half commutes with the right
observables and hence already belongs to $N_b$, and conversely on
the right. The result does not assume a split representation.

## Information lost at a cut

For $a<b$ write $m=b-a$, $Y=X^m$. Use the weighted traces and
their commutant versions in [the finite frame proof](expectations.md).
In particular the expectations

$$
   E_{ab}:N_b\to N_a,\qquad
   \widehat E_{ab}:\widehat N_b\to\widehat N_a
$$

agree on $N_b$. This immediately proves (3) implies (2), with indices
$b,b+k$. For a normal state $\xi$ denote relative entropy on $M$
by $D_M(\xi\Vert\psi)$, suppressing restrictions to $M$.
The main identity is

$$
 \boxed{\quad D_{\widehat N_b}(\omega\Vert\omega\widehat E_{ab})
          -D_{N_b}(\omega\Vert\omega E_{ab})=2m s.\quad}          \tag{1}
$$

Thus (2) implies (1) of the list.

To compute the second term, put
$S_n^*=S_n+\sum_c p_{n,c}\log d_c$ with $p_{n,c}$ the block
probabilities. This is entropy for categorical trace, and the
correction is bounded independently of length. On a finite left
interval of length $n+m$ ending at $b$, the reference state has
categorical density $(\rho_n\otimes1_Y)/d_Y$ where $\rho_n$ is
the upstream categorical density. Taking the logarithm on its
support gives relative entropy

$$
             m\log d_X-(S_{n+m}^*-S_n^*).
$$

Increasing $n$ increases this quantity by data processing, and
the limit is the relative entropy on $N_b$ by exhaustion.
See [Longo–Xu, Theorem 2.2](https://arxiv.org/abs/1712.07283).
For $m=1$ the increments therefore decrease and have a limit, since
the relative entropy is bounded by $2\log d_X$ by the frame bound.
Averaging gives that limit as $s$, and summing gives limit $m s$
for the increment of length $m$. Hence the second term in (1)
is $m(\log d_X-s)$. The same computation on $R_a$ gives exactly
this value for erasing its first $m$ sites. The commutant identity
in [the finite frame proof](expectations.md) subtracts this last
answer from $2m\log d_X$, giving (1).

## Recovering an operator

Assume $s=0$ and take $a=-m,b=m$ with $m$ increasing. Put
$\psi=\omega\widehat E_{ab}$. Equation (1) is equality in data
processing for restriction from $\widehat N_b$ to $N_b$.
The Petz recovery construction gives a normal contractive completely
positive map $P_m:\widehat N_b\to N_b$ such that

$$
          \omega(P_m x)=\omega(x),\qquad
          P_m(\widehat N_0)\subseteq N_0,\qquad
          P_m(c x d)=c(P_m x)d\quad(c,d\in B((a,b])) .           \tag{2}
$$

Here and below local operators in formulas with von Neumann algebras
are represented. Two compatibilities in (2) matter.

* The reference states on the large and small algebra are both
  invariant under the respective expectations onto cut zero.
  Restriction intertwines these expectations in the Heisenberg
  picture, by the frame identities. Taking the adjoint for the
  symmetric modular inner products preserves this relation because
  state-preserving expectations are orthogonal projections and
  commute with modular evolution. Thus every rotated Petz map
  intertwines the expectations in reverse.
* The block algebra on $(a,b]$ belongs to the centralizers of both
  reference states, by the partial trace and commutant formulas.
  Left and right multiplication by its elements therefore have
  adjoints given by multiplication by the adjoint elements in the
  symmetric modular inner products. The inclusion and hence its
  rotated adjoints are bimodular over this block algebra.

For clarity when densities have kernels, put
$p=\operatorname{supp}\psi$ and
$q=\operatorname{supp}(\psi|_{N_b})$. Then $p\in\widehat N_a$,
$q\in N_a$, $p\le q$, by faithfulness of the expectations and the
definition of support. Both commute with the block algebra.
Use the unital channel $q N_b q\to p\widehat N_b p$, $x\mapsto p x p$.
It still intertwines the compressed expectations and block actions.
The two original states are supported in the corresponding corners
by the finite frame bound. Apply
[Faulkner–Hollands, §2.3 and Theorem 2](https://arxiv.org/abs/2010.05513)
on these corners. Equality gives exact recovery by the averaged
rotated map. Precompose with compression by $p$ and include the
resulting $q$ corner in $N_b$. This proves all of (2).

For $x\in\widehat N_0$ the bounded sequence $P_m x\in N_0$ now
agrees with $x$ in each matrix element between local vectors once
the two local supports fit inside $(a,b]$. These vectors are dense.
This proves (2) of the list. This last weak convergence argument
follows Liu–van Luijk, proof of Theorem 4.1. The needed change here
is compatibility with the intermediate cut, because commuting with
a finite interval alone need not put an operator in the preceding
half-chain algebra.

The identity map gives (4) from (2). The [normal expectation test](normal.md)
proves the converse.
