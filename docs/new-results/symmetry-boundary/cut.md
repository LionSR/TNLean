# Counting what can end at a cut

The key identity compares two experiments. Bring a mobile charge to the
state and ask how many ways it can disappear. Or open the chain, bring an
ordinary charge to the new end of just the left half, and count the ways
back. The second count is the first one weighted by the different ways
the mobile charge can look at the end.

## Result

Fix a finite unitary fusion category $\mathcal C$ and a site object $X$
containing every simple after [blocking](intervals.md). Denote its
fusion spin chain by $B$, the two half algebras cut between $0$ and $1$
by $B_L,B_R$, and put $D_0=B_L\otimes B_R\subset B$. Use the spatial
tensor product. The net has local algebras $\mathrm{End}(X^{\otimes n})$
and inclusions by tensoring identities. Write

$$
 D=\sum_{a\in\mathrm{Irr}(\mathcal C)}d_a^2,\qquad
 F:Z(\mathcal C)\longrightarrow\mathcal C,\qquad
 [a:Y]=\dim\mathrm{Hom}_{\mathcal C}(a,Y).
$$

Let $\pi$ be an irreducible representation of $B$ on a separable Hilbert
space and $V$ its restriction to $D_0$. Use the localized correspondence
$\mathsf Z_z$ of a center object $z$ from
[Jones, §4](https://arxiv.org/abs/2304.00068) and
[Bunner–Jones, Theorem 2.14 and the following construction](https://arxiv.org/abs/2605.21327).
A correspondence acts on a representation by the Hilbert module tensor
product. Define

$$
 h_z=\dim\mathrm{Hom}_{B}(\mathsf Z_z\otimes_B\pi,\pi),
 \qquad A_\pi=\bigoplus_{z\ \mathrm{simple}} h_z\,z .
$$

This is the underlying object of the internal end of $\pi$.
It is a connected Q-system by the finite-category construction in
[Evans–Jones, §5](https://arxiv.org/abs/2507.05185).
In particular the $h_z$ are finite. One can see finiteness directly.
A dualizable object $z$ gives evaluation and coevaluation operators on
representations with product of norms $d_z$. For any projection $p$ in
the endomorphisms of $z\pi$, closing the $z$ leg of $p$ gives a scalar
on $\pi$. A nonzero projection has closure at least $1/d_z$ by the
conjugate equations and Cauchy–Schwarz, whereas the identity has closure
$d_z$. This bounds the number of orthogonal copies.

Say that $V$ **splits at the cut** if it embeds in a finite sum of
spatial products of representations of the two halves. Amplifications
can be absorbed on either side. Then

$$
                      d(A_\pi)\ \ge\ D.                       \tag{1}
$$

Equality forces exact half-line duality at that cut,
$\pi(B_L)''=\pi(B_R)'$. If $A_\pi$ is commutative, splitting forces
equality. If instead $\pi$ comes from a pure symmetric state of the
[physical extension](intervals.md), splitting forces equality **and**
a unitary fiber functor on the symmetry category. This last assertion
needs no commutativity assumption.

We prove the finite-interval identity first. The dimension argument
afterwards is short and can be read separately.

## Reciprocity by inserting a line

Use adjacent intervals with objects $U=X^{\otimes k}$ on the left and
$W=X^{\otimes k}$ on the right, $k\ge1$. Write
$B_k=\mathrm{End}(U W)$ and $D_k=\mathrm{End}(U)\otimes\mathrm{End}(W)$.
Juxtaposition denotes tensor product in $\mathcal C$.
The three correspondences used below are the completions of

$$
\begin{aligned}
 L_a(k)&=\mathrm{Hom}(U,U a)\otimes\mathrm{End}(W),\\
 R_a(k)&=\mathrm{End}(U)\otimes\mathrm{Hom}(W,a W),\\
 \mathsf Z_z(k)&=\mathrm{Hom}(U W,U W Fz).
\end{aligned}
$$

The first two have both actions of $D_k$, the third both actions of
$B_k$, by composition on the indicated physical legs. The right inner
product is $v^*w$. Extend the first two by identities on the two outer
sites. In the third also braid $Fz$ past the new right site, using
$c^z_X:Fz\,X\to X\,Fz$. Every target here is a summand of a finite
number of copies of its source object. Thus there are finite frames
$\sum_i v_i v_i^*=1$ at any stage, still frames at all later stages.
This proves that the balanced composition maps used to fuse the
half-line correspondences are unitary. In particular
$L_a L_b\simeq L_{a b}$, with the reverse order on the right.

Both $L_a(k)\otimes_{D_k}B_k$ and $R_a(k)\otimes_{D_k}B_k$ are
$\mathrm{Hom}(U W,U a W)$ as $D_k$-$B_k$ correspondences.
For the left one, compose $(g\otimes 1_W)h$ with
$g:U\to U a$ and $h\in B_k$. This preserves inner products and is
onto by a frame for $g$. The right one uses $1_U\otimes g'$ instead.
These identifications are compatible with the inclusions. Tensoring
with $\pi$ gives

$$
              L_a\otimes_{D_0} V\simeq R_a\otimes_{D_0}V.     \tag{2}
$$

For the count we claim

$$
 \boxed{\quad\sum_{z\ \mathrm{simple}}[a:Fz]\,h_z
      =\dim\mathrm{Hom}_{D_0}(L_a\otimes_{D_0}V,V).\quad}       \tag{3}
$$

This is the case $Y=\mathbf1$ and $\sigma=\pi$ of the
[exterior intertwiner formula](exterior.md). Indeed its local
entries with input $a$ form $\mathrm{Hom}(a,Fz)$. Each is paired
with an independent intertwiner counted by $h_z$. The proof uses
algebraic balanced products at every finite stage, then one fixed
frame bound to pass to the Hilbert spaces.

## The dimension count

At $a=\mathbf1$, (3) shows $\mathrm{End}_{D_0}(V)$ is finite
dimensional. A split $V$ therefore has a finite decomposition

$$
            V\simeq\bigoplus_{i,j} P_{ij}\,(u_i\otimes v_j)
$$

with inequivalent irreducible representations on each side, nonnegative
integer multiplicities and no empty row or column. Here is the small
operator-algebra point in this step. Each irreducible summand embeds in
one product, by projecting to a nonzero component and taking the polar
part. In the spatial product of the two commutants this gives a minimal
projection. Its central support is an atom, hence a product of atoms of
the centers, since the center of a spatial product is the product of
centers. On this summand the factor product is type I, so both factors
are type I by the type classification of spatial products of factors.
All minimal projections there are equivalent to a product of minimal
projections. Thus each irreducible summand is a product. Repetitions
give the integers $P_{ij}$.

The left list is closed under $L_a$. Indeed (2) expresses the result
of acting on the left as action on the right, where the left
representations still belong to the original list. Restrict to the
left alone. Every $L_a u_i$ therefore decomposes into the $u_{i'}$,
with finite multiplicities by the conjugate equations as above.
Likewise on the right. Put
$M_a(i',i)=\dim\mathrm{Hom}(u_{i'},L_a u_i)$. These matrices multiply
by the fusion rules, $M_{\mathbf1}=1$ and $M_{\bar a}=M_a^{\mathsf T}$.

For $R=\sum_a d_a M_a$, multiply (3) by $d_a$ and sum. The forgetful
functor preserves dimension. Counting intertwiners between the products
of the two half representations gives

$$
 d(A_\pi)=\mathrm{tr}(P^{\mathsf T} R P)\ \ge\
 \mathrm{tr}(R)\ \ge\ D .                                     \tag{4}
$$

The first inequality retains the diagonal terms, each counted at least
once. For the second, $R$ is symmetric, entrywise nonnegative and
$R_{ii}\ge1$. Rigidity gives $\sum_b d_b[c:a b]=d_a d_c$, so
$R^2=D R$. Hence $R/D$ is a nonzero orthogonal projection.

Equality in the second inequality makes that projection rank one.
All entries of $R$ are then positive. Equality in the first now gives
one entry $1$ in each row of $P$, and forbids two rows using the same
column. Every column occurs, so $P$ is a permutation. In the resulting
direct sum of inequivalent pairs the two half von Neumann algebras
are mutual commutants. The argument applies at each cut separately.

## From the count to a symmetry obstruction

If $A_\pi$ is commutative, the braided category of its local modules has

$$
 \dim\big(Z(\mathcal C)_{A_\pi}^{0}\big)=D^2/d(A_\pi)^2
$$

by [Davydov–Müger–Nikshych–Ostrik, Corollary 3.32](https://arxiv.org/abs/1009.2117).
Its dimension is at least one and equals one only for the trivial
category. Thus in the split case (4) forces a Lagrangian algebra.
For this conclusion the residual order is defined by this **full**
connected commutative algebra.

There is another useful upper bound. Suppose the physical extension
$B\subset A$ has symmetry category $\mathcal E$ and inclusion algebra
$L$ corresponding to induction of the unit in $Z(\mathcal E)$
under the specified center equivalence. The [path extension](intervals.md)
has this property. Use its canonical expectation $E_B$. Suppose a
pure state of $A$ equals $\omega\circ E_B$. Then $\omega$ is pure,
since any convex decomposition extends. Its induced representation
$A\otimes_B \pi_\omega$ is the GNS representation of the pure physical
state, by the expectation inner product. Thus

$$
 1=\dim\mathrm{End}_A(A\otimes_B\pi_\omega)
  =\dim\mathrm{Hom}_{Z(\mathcal C)}(L,A_{\pi_\omega})
  =\dim\mathrm{Hom}_{\mathcal E}(\mathbf1,K),\qquad
     K=F_{\mathcal E} A_{\pi_\omega}.
$$

Here the last expression includes transport through the center
equivalence. The middle equality is induction reciprocity, as in
[Evans–Jones, Proposition 5.2 and Theorem 5.12](https://arxiv.org/abs/2507.05185).
It only counts vector-space dimensions. In particular $K$ is a connected
Q-system and the free right $K$-module $K$ is simple.

In the semisimple category of right $K$-modules let $N_b$ be the action
matrices of the simples of $\mathcal E$ and $o$ the free module.
Free-module adjunction gives

$$
 d(A_{\pi_\omega})=d(K)=\sum_b d_b N_b(o,o)\le D .
$$

Indeed $\dim\mathcal E=D$ by Morita equivalence, so the inequality is
the diagonal bound for the same kind of projection as in (4).
Equality isolates $o$ under every $N_b$, since a projection with
diagonal one has zero off-diagonal entries on that row and column.
Every simple module occurs in some $b\otimes K$. Thus the module
category has a single simple. Acting on it gives a unitary tensor
functor $\mathcal E\to\mathrm{Hilb}_{\mathrm{fd}}$, faithful by
simplicity of the tensor unit and rigidity. This is a fiber functor.

Consequently a pure invariant physical state for a category with no
fiber functor cannot have split restriction. If splitting holds at
every cut and such a pure extension exists, the equality case also
gives cone duality and hence commutativity by Evans–Jones, Theorem 5.6.
Their Corollary 5.15 already rules out a pure topological symmetric
state without a fiber functor. The calculation here starts with splitting
and the physical purity condition. [Jones, Theorem 4.2](https://arxiv.org/abs/2612.31353)
gives a different criterion for condensation using complete rationality
and exact half-line Haag duality. We do not assume that duality or a
completeness condition on absorbed fields in (4).
