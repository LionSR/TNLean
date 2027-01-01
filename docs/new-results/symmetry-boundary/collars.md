# What survives between two distant buffers?

Use [the chain after adjoining the absorbed fields](residual.md),
with site object in an indecomposable unitary multifusion category
$\mathcal E$. Write $L,I,R$ for three adjacent intervals and also
for their objects. The two buffers $L,R$ are fixed. The length of
$I$ will go to infinity through periods.

We describe the limiting density matrix on the part of
$\operatorname{End}(L I R)$ that commutes with $\operatorname{End}(I)$.
It records the total simple label of $I$ and keeps every operation on
the buffers allowed by that label.

## The answer

Use balanced unitary duals as in
[Penneys, Corollary 3.26 and Corollary 3.29](https://arxiv.org/abs/1808.00323).
Write $\mathbf1_i$ for a simple unit component, and $a:i\to j$
if $\mathbf1_i a\mathbf1_j=a$. A simple has positive dimension
$d_a$, products of composable homogeneous objects have multiplicative
dimensions, and closing a simple loop gives this number on its
unit component. The scalar trace uses value one on each unit component.

Put $V_a=\operatorname{Hom}(a,I)$ and
$W_{ad}=\operatorname{Hom}(d,L a R)$ for simple $a,d$. Thus

$$
 \operatorname{Hom}(d,L I R)=\bigoplus_a V_a\otimes W_{ad}.
$$

As $I$ contains all simples, the indicated commutant is
$\bigoplus_{a,d}\operatorname{End}(W_{ad})$. Write $\rho_{ad}$
for its state densities, using ordinary matrix traces, with total
trace one. Write $\rho_{L,p}$ and $\rho_{R,q}$ for the same convention
on the individual buffers in their simple blocks. Resolve

$$
 W_{ad}=\bigoplus_{p,q}
    \operatorname{Hom}(p,L)\otimes\operatorname{Hom}(q,R)
                \otimes\operatorname{Hom}(d,p a q).
$$

In this decomposition the limit is block diagonal, with blocks

$$
 \boxed{\qquad
 \rho_{ad}^{\infty}\big|_{p,q}=
   \frac{d_a d_d}{D_0\,d_p d_q}
         \rho_{L,p}\otimes\rho_{R,q}\otimes1,\qquad
       D_0=\sum_{a:i\to j}d_a^2 .
 \qquad}                                                       \tag{1}
$$

Only composable triples occur. The number $D_0$ is independent of
$i,j$. Indeed $\mathsf r_{ij}=\sum_{a:i\to j}d_a a$ satisfies
$\mathsf r_{ij} b=d_b\mathsf r_{ik}$ for $b:j\to k$ by rigidity,
and similarly on the left. Take dimensions and use indecomposability.
To check the normalization of (1) use
$\sum_d d_d\dim\operatorname{Hom}(d,p a q)=d_p d_a d_q$.

## A spanning set of measurements

An element of this commutant is a family
$h_a\in\operatorname{End}(L a R)$. It is spanned by the following
experiments. Create a central charge $z$ at $L$ with
$f:L\to L Fz$, pass it through $a$ using the half-braiding, and
remove it at $R$ with $g:Fz\,R\to R$. Here $F$ forgets the central
structure. Explicitly

$$
       h_a=(1_{L a}\otimes g)(1_L\otimes c^z_a\otimes1_R)
                         (f\otimes1_{a R}).                    \tag{2}
$$

For a verification bend the outer legs to get maps
$P a\to a Q$ for $P=\bar L L$ and $Q=R\bar R$. By rigidity these
families identify with
$\operatorname{Hom}_{\mathcal E}(\bigoplus_a\bar a P a,Q)$.
Central induction $\mathsf I$ has underlying object
$\bigoplus_a\bar a P a$ and is left adjoint to $F$. Hence this
space is

$$
 \bigoplus_{z\ \mathrm{simple\ central}}
   \operatorname{Hom}_{\mathcal E}(P,Fz)
        \otimes\operatorname{Hom}_{\mathcal E}(Fz,Q).
$$

Under these identifications the maps from $P$ go first, followed
by the half-braiding and then the maps to $Q$, as in (2).
More precisely precompose with the inclusion of each summand
scaled by $d_a^{-1/2}$ in the [induction formula](exterior.md).
For $u:P\to Fz$ the resulting map on $\bar a P a$ is
$(\operatorname{ev}_a\otimes1)(1_{\bar a}\otimes c^z_a)
(1_{\bar a}\otimes u\otimes1_a)$. These nonzero coordinate
rescalings do not affect spanning. The same induction formula
works with a decomposed tensor unit. Use the sum of the unit
inclusions as the adjunction unit, keeping only composable terms
in the cup identities. Every dimension identity in that calculation
is on one composable block.

For $z=\mathbf1$, the expectation of (2) tends to the product of the
two buffer expectations by purity and periodicity. For $z\ne\mathbf1$
it tends to zero. Indeed it is the expectation of the inner product of
the right field $c^z_R g^*$ with the left field $f$, extended across
the interval by the half-braiding. Keep the left field fixed. The
operator inserting the right field is bounded and eventually
intertwines every fixed local observable. Its weak cluster points
intertwine the whole chain. By [absence of absorption](residual.md)
these vanish.

## Why (1) gives exactly these answers

For the unit experiment this follows from normalization on each
$p,q$ block. For another simple $z$, take diagonal matrix units on
the buffers in bases diagonalizing their state densities. Closing
the $p,q$ legs in the categorical trace leaves a vector
$v:\mathbf1_i\to Fz$ and a covector on the $j$ component, with
$a:i\to j$. After this partial trace the sum over $d$ in (1)
uses precisely the categorical trace on $p a q$, by the weights
$d_d$. It remains to show that the average of the line through $a$
between these two ends vanishes.

Define $\Phi_a(v):\mathbf1_j\to Fz$ by taking the left partial trace
of $c^z_a(v\otimes1_a)$ over $a$ and dividing by $d_a$. This is a
contraction. In the Hilbert space of maps $a\to a Fz$ with normalized
categorical trace, $1_a\otimes\Phi_a(v)$ is the orthogonal projection
of $c^z_a(v\otimes1_a)$ onto maps $1_a\otimes w$. Thus equality of
norms forces equality of those maps. The half-braiding rule and
successive partial traces give $\Phi_{ab}=\Phi_b\Phi_a$, with a
direct sum averaged by dimension.

Set $w_j=D_0^{-1}\sum_{a:i\to j}d_a^2\Phi_a(v)$ for every $j$.
The relation for $\mathsf r_{ij} b$ gives $\Phi_b(w_j)=w_k$
for $b:j\to k$. Applying it also to $\bar b$ forces norm equality.
Consequently
$c^z_b(w_j\otimes1_b)=1_b\otimes w_k$ for every $b$. This makes
$\sum_j w_j$ a central morphism from the tensor unit to $z$,
hence zero. The extra factor of $d_a$ in (1), together with the
unnormalized loop trace, is just the weight $d_a^2$ in this
average. This proves (1) by the spanning test, in a fixed finite
matrix space for each pair of buffers.
