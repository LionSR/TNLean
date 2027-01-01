# Forgetting sites in a fusion chain

This supplies the finite calculation for [half-chain duality](duality.md).
At a cut a left interval has object $U$, the $m$ sites to be
discarded have object $Y=X^m$, and a right interval has object $W$.
Take $U,W$ containing every simple. Write $d=d_Y$. Use categorical
trace, which is ordinary trace times $d_j$ on the block labelled
by $j$.

On the left, $E$ is right partial trace over $Y$ divided by $d$
from $\operatorname{End}(U Y)$ to $\operatorname{End}(U)$.
On the right, $G$ is left partial trace divided by $d$ from
$\operatorname{End}(Y W)$ to $\operatorname{End}(W)$.
Enlarging the exterior intervals preserves both formulas. We need
normal extensions to the half-chain von Neumann algebras and the
commutant versions of the same maps.

## A basis that still works when the sample grows

For each simple $i$ choose one isometry $w_i:i\to W$. Use isometry
bases $t:j\to Y i$ and $v:j\to Y W$. For each such choice set

$$
             u=\sqrt{\frac{d\,d_i}{d_j}}\,
                          v t^*(1_Y\otimes w_i^*) .
$$

Then
$$
             \sum_u u G(u^*x)=x,\qquad
             \sum_u u u^*=d^2\,1.                              \tag{1}
$$

In the $j$ block $u$ is the matrix unit from the $t,w_i$ column
to $v$ times the displayed scalar. Partial trace of the matrix
unit joining two columns with the same $i,t$ contributes
$d_j/(d\,d_i)$ times the corresponding matrix unit on $W$.
Other column pairs vanish, by tracing $t'^*t$. This proves the
first identity. The second uses
$\sum_i d_i\dim\operatorname{Hom}(j,Y i)=d\,d_j$.

The frame works for every further enlargement of $W$. Indeed
$\operatorname{End}(Y W V)$ is spanned by products of
$\operatorname{End}(Y W)$ with $1_Y\otimes\operatorname{End}(W V)$.
Bend the first $Y$ to reduce this to factoring maps into
$\bar Y Y W V$ through maps $W\to\bar Y Y W$ tensored with $1_V$.
Choose a resolution of the identity of $\bar Y Y W$ by such maps,
possible because $W$ contains all simples. Now use right linearity.
All these statements have left versions.

## An expectation computed from the other side

Write $R_b\subset R_a$ for the right halves before and after adding
$Y$ on the left. For $x\in R_b'=\widehat N_b$ put

$$
               \widehat E(x)=d^{-2}\sum_u u x u^*.              \tag{2}
$$

This normal unital map lands in $R_a'$. For local $y\in R_a$
expand $y u$ by (1), commute the coefficients in $R_b$ through
$x$, and use the adjoint frame expansion. This gives
$y\widehat E(x)=\widehat E(x)y$. It fixes $R_a'$, so it is a
conditional expectation. Its value is independent of the right frame
by the same expansion. In particular it is invariant under conjugating
$x$ by a unitary $h\in\operatorname{End}(Y)$, since the $u h$ form
another frame by $G(h^*y h)=G(y)$.

**On the left algebra (2) is exactly $E$.** For
$x\in\operatorname{End}(U Y)$ the coefficient on the right
summand $v:j\to Y W$ of (2) is

$$
 \sum_{i,t}\frac{d_i}{d\,d_j}
       (1_U\otimes t^*)(x\otimes1_i)(1_U\otimes t)
       =E(x)\otimes1_j .                                      \tag{3}
$$

Indeed bend $t^*$ to a map $i\to\bar Y j$ by attaching the
$\bar Y Y$ cup, and scale it by $\sqrt{d_i/d_j}$. These are
isometry bases as $i,t$ vary, by closing the diagram or taking
the categorical trace of $t'^*t$. Inserting their resolution of
identity on $\bar Y j$ in the right partial trace gives the sum
on the left. Summing over $v$ proves the claim.

Restriction therefore gives the required normal $E:N_b\to N_a$.
The reflected argument gives normal $G:R_a\to R_b$. The frame
identities extend by normality. For $x\ge0$ each of $E,G,\widehat E$
dominates $x/d^2$ on its domain. For $G$ use the row of $u$'s
in (1) on $\sqrt x$, then sum the squared frame coefficients.
For (2) write $1=\sum u G(u^*)$. The column of $G(u^*)$ has
squared norm one by the frame identity. Its entries commute with
$\sqrt x$. Apply the row estimate to the row of $u\sqrt x$.
This also proves faithfulness. For consecutive intervals the
expectations compose, including the commutant expectations, since
products of right frames in the same order give a right frame for
a composite.

## Entropy of the complementary erasure

For any vector state $\omega$,

$$
 D_{R_a}(\omega\Vert\omega G)+
 D_{R_b'}(\omega\Vert\omega\widehat E)=2\log d .                \tag{4}
$$

We use [Hollands, §2.2, equations (13)–(14)](https://arxiv.org/abs/2009.05024)
for the entropy identity with the **unnormalized inverse**.
No minimal-index or factor hypothesis is needed for that identity.
The normalization here is $G^{-1}=d^2\widehat E$ in the sense
of dual operator-valued weights. Here is the frame verification.

Let $\psi$ be a faithful normal state of $R_b$. The map on GNS
vectors $y\mapsto (G(u^*y))_u$ is an isometry from
$L^2(R_a,\psi G)$ into copies of $L^2(R_b,\psi)$ by (1), with
adjoint $(y_u)\mapsto\sum u y_u$. A vector $\xi$ is bounded for
$\psi G$ exactly when it is bounded for $\psi$. One direction
uses restriction and the other the finite row just described.
If $L_\psi(\xi)$ sends $y$ to $y\xi$, composing $L_{\psi G}(\xi)$
with the adjoint is the row of $u L_\psi(\xi)$. Therefore

$$
 L_{\psi G}(\xi)L_{\psi G}(\xi)^*
        =\sum_u u L_\psi(\xi)L_\psi(\xi)^* u^* .
$$

Pair with any normal positive functional on $R_a'$.
These are precisely the quadratic forms defining the spatial
derivatives on the common bounded-vector core. This verifies the
inverse formula by the defining spatial derivative identity.
Normalizing the inverse subtracts the logarithm of the scale from
the reference log density, giving (4). This also explains why
the scalar is the square of a categorical dimension even when
the local algebra is far from a single matrix factor.
