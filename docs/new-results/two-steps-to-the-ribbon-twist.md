# Two steps to the ribbon twist

This is a paper proof addressing Zhiyuan Wang's conjecture
[(E21), Appendix E.3](https://arxiv.org/abs/2409.17215) for the canonical
element of any finite-dimensional $C^*$-weak Hopf algebra. It is
independent of the open-boundary classification. Formal verification
status and prior results are recorded below.

## Result

Let $H$ be a finite-dimensional complex $C^*$-weak Hopf algebra and
$B=H^*$ its weak Hopf dual. For dual bases put $c=\sum_i a_i\otimes b_i$
in the ordinary tensor product algebra $H\otimes B$. Let $N$ be the order
of the canonical ribbon element of the Drinfeld double $D(H)$. Then

$$
                   c^{N+2}=c^2 .
$$

In fact $N$ is the **least eventual period**, the smallest positive
integer for which the powers of $c$ eventually repeat with that period. The transient is at most
two and this is sharp. No connectedness assumption is needed.

### The physical picture

A crossing accepts a subspace of incoming states and delivers a subspace
of outgoing states. A second crossing can use only their intersection.
Here the accepted and delivered projections commute, and the crossing
sends that intersection onto itself. A direction outside it either dies
immediately or goes once from an input-only to an output-only direction
and then dies. Thus the problem is to find the phases on the intersection.

On the left regular representation there is an exact change of coordinates

$
\begin{array}{ccc}
 \text{surviving states}&\xrightarrow{\ \ c\ \ }&\text{surviving states}\\
 {\scriptstyle F}\downarrow && \downarrow{\scriptstyle F}\\
 D(H)&\xrightarrow{\ \ \nu\ \ }&D(H).
\end{array}
$

Here $\nu$ is one full turn of a ribbon. Its phase on each simple charge
is a root of unity by the Vafa argument. The subtle step is the downward
map. Moving a boundary index between the two sides of a cut changes its
weight. Correcting this weight is what turns the crossing into a twist.

In particular the nonzero spectrum is exactly the set of twist phases.
A simple $D(H)$-module of ordinary vector-space dimension $d$ contributes
$d^2$ copies of its phase in the regular representation by the matrix
block decomposition. Equal phases contribute additively.

Two qualifications matter physically. Applying any pair of representations
can reduce the period. An upper bound obtained by inserting this identity
in a circuit formula need not be the first revival of that circuit.
The statement concerns Wang's canonical $c$, with every virtual endpoint
retained. An arbitrary unitary completion away from its allowed support
can add unrestricted phases.

## Removing the transient

Write $\Pi_t,\Pi_s$ for the target and source maps of $H$,

$$
 \Pi_t(x)=\epsilon(1_{(1)}x)1_{(2)},\qquad
 \Pi_s(x)=1_{(1)}\epsilon(x1_{(2)}).
$$

We use Sweedler notation with sums suppressed. Denote their image
algebras by $H_t,H_s$. They are $H^L,H^R$ in Böhm, Nill and Szlachányi
[BNS](https://arxiv.org/abs/math/9805116).
By the dual star formula $c^*=(S\otimes 1)c$. The antipode axioms give
$cc^*c=c$ and

$$
 p=cc^*=(\Pi_t\otimes1)c\in H_t\otimes B_t,\qquad
 q=c^*c=(\Pi_s\otimes1)c\in H_s\otimes B_s .
$$

They commute since the bases commute on each axis. Also $cp=qc$.
Pair their second legs with $x\in H$. By BNS (2.8a,b) both sides give

$$
 x_{(1)}\Pi_t(x_{(2)})=1_{(1)}x1_{(2)}
                       =\Pi_s(x_{(1)})x_{(2)} .
$$

For $e=pq$ we have $ec=ce=cp=qc$. Also
$c^2(c^*)^2=(c^*)^2c^2=e$. Thus $c^n=e c^n$ for $n\ge2$ and $ec$
is unitary in the corner with identity $e$. Commuting projections by
themselves would not imply a finite period. The following identification
is the extra step.


## The weighted quotient

Use the conventions of Nikshych, Turaev and Vainerman
[NTV](https://arxiv.org/abs/math/0006078), Definition and Theorem 6.1
and Proposition 6.2. Set

$$
 j(z)(x)=\epsilon(zx),\quad z\in H_t,\qquad
 k(y)(x)=\epsilon(xy),\quad y\in H_s .
$$

The double has the vector space presentation
$D=(B^{\rm op}\otimes H)/J$, with $J$ spanned by the two balancing
relations

$$
 [b\otimes za]=[j(z)b\otimes a],\qquad
 [b\otimes ya]=[k(y)b\otimes a].
$$

The products inside the first slots on the right are ordinary products
in $B$. Write $I(a)=[\epsilon\otimes a]$ and $K(b)=[b\otimes1]$.
Then $[b\otimes a]=K(b)I(a)$, with $K$ reversing multiplication.
In particular $K(j(z))=I(z)$ and $K(k(y))=I(y)$.

Let $g=g_L g_R^{-1}$ be the positive canonical implementer of $S^2$,
with commuting factors $g_L\in H_t,g_R\in H_s$, as in BNS, Proposition
4.4 and Lemmas 4.12–4.13. Put $s=g_L^{-1}$. Consider the surjective
linear map
$$
    F:H\otimes B\longrightarrow D,\qquad
    F(a\otimes b)=K(b) I(s) I(a).
$$

**Claim.** The map $F$ loses no information about the surviving states.
Precisely, it is injective on the right ideal $e(H\otimes B)$.

Indeed the kernel is spanned by right multiples of

$$
 z\otimes1-1\otimes j(S^{-2}z),\qquad
 y\otimes1-1\otimes k(y).
$$

This follows by transporting the two defining relations through
$a\otimes b\mapsto b\otimes sa$, since $szs^{-1}=S^{-2}z$ and
$sys^{-1}=y$. The projection $q$ annihilates the second difference on
the left. Pair with $x$ and use
$\Pi_s(x)y=\Pi_s(xy)$ and $(b\,k(y))(x)=b(xy)$.

For the first difference, left $H_t$-linearity of $\Pi_t$ gives
$(z\otimes1)p=(1\otimes j(z))p$ by $(j(z)b)(x)=b(zx)$. Taking adjoints
with $z^*$ in place of $z$ gives the required annihilation by $p$
because
$$
                         j(z^*)^*=j(S^{-2}z).
$$

Here are details of this modular factor. Write $b_0=\Pi_t(x)$. From
the dual star, $\epsilon S=\epsilon$, BNS (2.2a), commutation of the
bases and $\Pi_t(S^{-1}b_0)=b_0$, respectively, one obtains

$$
\begin{aligned}
 j(z^*)^*(x)
 &=\epsilon(S(x)z)=\epsilon(S^{-1}(z)x)
   =\epsilon(S^{-1}(z)b_0)\\
 &=\epsilon(S^{-1}(b_0)S^{-2}(z))
   =\epsilon(S^{-2}(z)S^{-1}(b_0))\\
 &=\epsilon(S^{-2}(z)b_0)=\epsilon(S^{-2}(z)x).
\end{aligned}
$$

The arrow formulas used here are BNS, Scholium 2.7. As $p,q$ commute,
$e$ annihilates both types of kernel generators. Hence $e\ker F=0$,
proving the claim.


## The crossing is a twist

We need just two identities. The first identifies the weight inside
the double. The second evaluates a single crossing.

$
                 I(g)=g_D,\qquad F(c)=I(s)\nu .
$

The two maps $I:H\to D$ and $K:B^{\rm op}\to D$ preserve the weak
Hopf structure. To check the conventions, NTV (31) and the unit
$[\epsilon\otimes1]$ give left multiplication by $K(b)$ as right
multiplication by $b$ in the first slot, and right multiplication by
$I(a)$ as right multiplication by $a$ in the second slot. Both slotwise
operations preserve the defining relations. Also

$$
 \Delta_B\epsilon=\sum k(1_{(1)})\otimes j(1_{(2)})
$$

by the weak counit identity evaluated at $x,y$. Thus
$(K\otimes K)\Delta_B\epsilon=(I\otimes I)\Delta_H1$.
This common idempotent is $\Delta_D1$ by NTV (34), which then
gives preservation of coproducts. Counits follow from (35) and the
antipode follows by uniqueness. In particular
$S_D\circ K=K\circ S_B^{-1}$.

The canonical positive pivot $g_D$ of the double equals $I(g)$.
Indeed BNS (4.36)–(4.38) give $j(g_L)=\hat g_L$ and
$k(g_R)=\hat g_R$ for the factors of the dual pivot.
So $I(g)=K(\hat g)$ implements $S_D^2$ on both generating algebras,
using the opposite multiplication on $B$. On any simple $D$-module
$I(g)$ and $g_D$ differ by a scalar. It is positive since both have
positive spectrum, also when restricting the module to $H$. The trace
of each implementer equals that of its inverse by BNS, Proposition 4.4,
applied also on restriction to $H$. The scalar is therefore one.

Write $\mathcal R=\sum K(b_i)\otimes I(a_i)$ as in NTV (37).
Let $u$ be the Drinfeld element and $v=S_D(u)$. NTV, Propositions 5.7
and 9.3–9.4, give the central ribbon element $\nu=u^{-1}g_D$ with
$S_D(\nu)=\nu$. Consequently
$$
 \nu=v^{-1} I(g^{-1}),\qquad
 v^{-1}=\sum S_D^2(K(b_i))I(a_i)
        =\sum K(b_i)I(S^{-2}a_i).
$$

For $d\in H$ abbreviate $F_d(a\otimes b)=K(b)I(d)I(a)$, so $F=F_s$.
Moving $I(g^{-1})$ through $I(a_i)$ in the last display gives
$F_{g^{-1}}(c)=\nu$. Now the distinction between $g^{-1}$ and $s$
is essential. We have $s=g^{-1}g_R^{-1}$ and

$$
 (g_R^{-1}\otimes1)c=c(1\otimes j(g_L^{-1})).
$$

For the latter identity apply BNS (2.20b) with $g_R^{-1}\in H_s$
and use $\epsilon(g_R^{-1} x)=\epsilon(g_L^{-1} x)$ by BNS (4.36)
and the two base anti-isomorphisms. Since $K$ reverses products,
$$
 F(c)=K(j(s)) F_{g^{-1}}(c)=I(s)\nu .
$$

This gives the desired intertwiner, since for a pure tensor $r=a\otimes b$,

$$
 F(cr)=K(b)F(c)I(a)=\nu F(r).
$$

In particular $F$ maps $e(H\otimes B)$ onto $D$, since $c^2$ has
image in that ideal under left multiplication, $\nu$ is invertible
and $F$ is onto. By the previous claim this restriction is a linear
isomorphism. No algebra homomorphism property of $F$ is used.

For $n\ge2$, both $c^{n+m}$ and $c^n$ belong to the ideal. They are
equal if and only if $\nu^{n+m} I(s)=\nu^n I(s)$, or equivalently
$\nu^m=1$. This proves the equality of least periods.


## Why the twist has finite order

For completeness here is the short determinant argument of Vafa type,
without any simple-unit requirement. The category of representations
of $D$ is finite semisimple ribbon by NTV, §9. Write $\theta_X$ for
the scalar twist on a simple object $X$. Use
$\theta_{X^\vee}=\theta_X$.

On $\operatorname{Hom}(X,X\otimes X^\vee\otimes X)$ let the dimension
be $n_X>0$. Rigidity supplies a nonzero vector by inserting a coevaluation.
The triangle identity provides a left inverse. The full braid twist of three strands is a product of
the three pair monodromies, with the nonadjacent pair conjugated into
position. Its scalar is $\theta_X/(\theta_X)^3$. A monodromy in a
simple intermediate channel $Y$ has scalar $\theta_Y/\theta_X^2$
by balancing. Taking determinants gives

$$
 \theta_X^{4n_X}=\prod_Y\theta_Y^{m_{XY}},\qquad
 \sum_Y m_{XY}=3 n_X .
$$

Here $m_{XY}$ counts intermediate multiplicities in the three
factorizations, including the multiplicity of the final copy of $X$.
The integer matrix with entries $4 n_X\delta_{XY}-m_{XY}$ is strictly
diagonally dominant. Its adjugate makes every twist scalar a root of
unity. The simple representations separate $D$, proving that $\nu$
has finite order. This argument only requires semisimplicity, rigidity
and the ribbon identities.

## Checks and previous results

For the algebra of the pair groupoid on two vertices,
$c=\sum E_{ij}\otimes\delta_{ij}$ with pointwise multiplication on the
dual. Then $c^2=\sum_i E_{ii}\otimes\delta_{ii}=c^3$ but $c$ differs
from every higher power. Thus the uniform transient two cannot be
lowered. More generally $c^2$ is the first guaranteed time. The
transient is zero if $p=q=1$, one if $p=q\ne1$, and two if $p\ne q$.
Indeed equality of $c$ with a higher power forces both supports of $c$
to lie under $e$, hence $p=q$.

* [Wang](https://arxiv.org/abs/2409.17215), (A32), Appendix C.2 and
  (E21), asks for eventual periodicity and checks one weak Hopf example.
* [Etingof and Gelaki](https://arxiv.org/abs/math/9812151), Definition
  2.1 and Theorem 2.5, relate the ordinary Hopf exponent to the
  Drinfeld element of the double. The positive base correction and
  passage from a noninvertible crossing to its stable corner are the
  extra issues here.
* The double, the canonical pivot and the ribbon theorem are due to
  the cited authors. The last determinant argument uses the established
  Vafa method. Compare [Etingof](https://arxiv.org/abs/math/0207007), §5,
  for a stronger bound under modular hypotheses. No modularity assumption
  was used above.

## Recovering the period from boundary data

Every pair of representations takes the identity to the corresponding
crossing. In the [open rectangle reconstruction](open-rectangle-reconstruction.md)
the representations up to the rank plateau jointly separate each
factor of the minimal doubled model. Thus the least common eventual
period on that finite list of open crossings is exactly $N$. These are
ordinary powers on the same registers. Adding another layer to an MPO
uses a new bond register and is a different operation.


### A small diagnostic for the weight

Choose $\lambda=(3/5,4/5)$ and write $i,j,k,l\in\{0,1\}$.
One can check the weight directly in a single crossing on
$\mathbb C^4\otimes\mathbb C^4$,

$$
 T|kl,jm\rangle=\delta_{lm}\lambda_l\sum_i\lambda_i|ij,ik\rangle .
$$

A second crossing sets $j=k$. In fact $T^2=|w\rangle\langle w|$,
where $w=\sum_{ij}\lambda_i\lambda_j|ij,ij\rangle$. Also $Tw=w$.
This is the matrix-unit model $H=M_4$ with
$\Delta E_{ij,kl}=\sum_{ab}\lambda_a\lambda_b
 E_{ia,kb}\otimes E_{aj,bl}$,
$\epsilon E_{ij,kl}=\delta_{ij}\delta_{kl}/(\lambda_i\lambda_k)$,
and $S E_{ij,kl}=\lambda_j\lambda_k E_{lk,ji}/(\lambda_i\lambda_l)$.
The dual basis element labelled by $ij,kl$ acts as
$\lambda_i\lambda_l E_{ik,jl}$. These formulas also give the local
slide diagnostic in the open-boundary note.

In these coordinates write $L_{ij}=\lambda_i/\lambda_j$ and
$s_{ij}=\lambda_i^2$ for diagonal matrices, ignoring an overall
normalization of $s$. The opposite matrix action is $b\mapsto L b^t L^{-1}$,
as follows by moving each of the two base matrix units across the cut.
On matrix units indexed by double labels $a,b,k,l$ the weighted map
therefore has the form

$$
  E_{ak}\otimes E_{bl}\longmapsto
  \delta_{ab}\frac{L_l}{L_a}s_a E_{lk}.
$$

The factor $s_{ij}/L_{ij}=\lambda_i\lambda_j$ is precisely the surviving
row $w^\dagger$. Omitting $s$ replaces it by $\lambda_j/\lambda_i$.
The latter is not fixed by $T^2$. This is an exact failure of the
unweighted map, even with rational coefficients.

Run `python3 docs/new-results/check-open-rectangles.py` with SymPy.
The test checks the weighted and unweighted maps, all line orientations
and a tensor product with the order-two character table. In the latter
case the transient and the period are both two.


## Exact verification boundary

The [verification commands](open-rectangle-reconstruction.md#verification)
include two Lean modules for this argument. The declarations below are
in `MPOTensor.Double`.

* `pow_add_eq_iff_ribbon_pow_eq_one` in `DoublePeriod` proves period transfer in **both**
  directions given a presentation by the indicated balancing relations,
  base identities, the pivot and the ribbon formula. The conclusion does
  not assume a period. The proof derives separation on the surviving
  subspace and the crossing identity for the weighted linear map.
* `TwistOrder` proves `exists_twist_exponent` from the scalar determinant
  equations. `exists_period_after_two` in `DoublePeriod` combines the
  results for a separating family of representations satisfying those
  equations.

In the notation of that theorem, $\ell=g_L$, $r=g_R$, $L=H_t$, $R=H_s$.
The hypothesis on $j$ is the modular identity above applied to
$\ell z\ell^{-1}=S^2(z)$. The ribbon formula is
$\nu I(g)=\sum K(b_i)I(g^{-1}a_i g)$.
The argument from the abstract weak Hopf axioms to this presentation,
the use of the cited results about $D(H)$ and its pivot, and the passage
from the braid relation to the scalar determinant equations remain on
paper. In particular this is **not** a Lean verification of (E21)
starting solely from weak Hopf axioms. The paper proof and comparison
with the literature need independent review.
