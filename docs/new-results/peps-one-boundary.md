# A gap from the boundary of the overlap alone

Take a PEPS on any finite simple graph. When two patches overlap, do
their open tensors give nearly commuting physical ground projections?
It suffices to examine **one Gram operator**, that of the common patch.
Everything attached on either side can be arbitrary. This has two
consequences. The local estimate has sharp constant one, and one can
reuse exactly the same test to glue strips of all lengths.

Write $P_D$ for the orthogonal projector onto the image of the open
tensor of $D$, tensored with identity on the other physical sites.
The canonical penalty is $Q_D=I-P_D$. None of the claims below assert
that every PEPS has a gapped parent.

| Question | Previous input or estimate | Result here |
| --- | --- | --- |
| How many boundaries have to agree? | Four compatible products on $XY,Y,YZ,XYZ$ in [Kastoryano, Lucia and Pérez-García, Definition 9](https://arxiv.org/abs/1709.07691) | One product on $Y$ suffices in the injective case. Outer tensors can have kernels. |
| From relative error to physical angle | $8\varepsilon$ in [their Theorem 10](https://arxiv.org/abs/1709.07691) | $\varepsilon$ for $0\le\varepsilon<1$, attained already on three sites |
| Which boundary Hamiltonians need comparison? | Locality and a summable homogeneity condition across rectangles in [Pérez-García and Pérez-Hernández, Theorem 5.7](https://pmc.ncbi.nlm.nih.gov/articles/PMC10113381/) | For finite-range interactions satisfying the level bounds below, locality on each middle boundary separately suffices. Their theorem also treats exponential tails. |
| How does a local test yield a bulk estimate? | A decaying martingale defect on a multiscale family in [Kastoryano et al., Theorem 8](https://arxiv.org/abs/1709.07691) | A fixed width with **uniform** error below $1/2$ on the chosen overlaps gives a canonical patch gap $(1-2\varepsilon)^2$. The first strips can be arbitrarily tall. A [finite test](peps-open-patches.md) now gives a gap above the kernel from rectangles of bounded height at a cost in the bound. |

These comparisons concern sufficient conditions and explicit estimates.
The last two rows involve different hypotheses. In particular a bound
with an arbitrary prefactor growing with height need not pass the
fixed-width test. The [divide-and-conquer criterion](https://arxiv.org/abs/1705.09491)
remains useful in this case. This note makes no priority claim.

## 1. A single relative product

Partition a region into disjoint vertex sets $X,Y,Z$. The left and right
attachments of the open map $M$ of $Y$ are its bonds $L$ to $X$ and
$R$ to $Z$. Its remaining exposed bonds form $E$. Write $G=M^\dagger M$
on $L\otimes E\otimes R$, identifying a collection of bonds with its
tensor product space. An empty collection gives a one-dimensional space.

For $G>0$, assume there are arbitrary operators $A$ on $LE$ and $B$ on
$ER$ with

$$
 \big\|G^{-1/2}(G-AB)G^{-1/2}\big\|\le\varepsilon<1 . \tag{1}
$$

Identity extensions are implicit. Neither factor has to be Hermitian.
If there is no direct $X$ to $Z$ edge, then

$$
 \operatorname{ran}P_{XY}\cap\operatorname{ran}P_{YZ}=
 \operatorname{ran}P_{XYZ},
 \qquad \|P_{XY}P_{YZ}-P_{XYZ}\|\le\varepsilon . \tag{2}
$$

This uses the middle product in (15) of Kastoryano et al. alone.
Their $\Omega_{zc}\Omega_{dz}$ can be put in the order in (1) by
taking the adjoint. The shared exposed sites are allowed to occur
in either or both factors. Equations (14) for the other three
regions and the choice of compatible factors there are unnecessary
for (2). For a direct bypass edge the analogous estimate holds with
$P_{XYZ}$ replaced by the intersection projector. Contraction of that
edge can strictly reduce the image.

**Singular version.** In place of (1), assume

$$
 |\langle Mx,My\rangle-\langle x, A T^\dagger B y\rangle|
       \le \varepsilon \|Mx\|\,\|My\|, \tag{3}
$$

where $A$ acts on $LE$ and $T,B$ map $ER$ into a common space.
Require either $B=T$ or
$\ker(\operatorname{Tr}_L G)\subseteq\ker T$.
For (1), use $T=I$ and the positive definiteness of the right marginal.
The inequality in (3) includes vectors in the kernel. Simply inverting
$G$ on its support and ignoring the rest does not impose this condition.

**Proof.** Before applying $M$, impose the left tensor only, the right
tensor only, or both. Call the three images after applying $M$ respectively
$U,V,W$. Thus $W\subseteq U\cap V$. The subspace $F$ imposed by the right
tensor lives on $ER$ and the physical right spectator. It is free on $E$.
Extend $T,B$ by identity on that spectator.

First $P_{TF}B|_F$ is onto $TF$. Suppose $y\in F$ and $By\perp TF$.
If $B=T$ this gives $Ty=0$. Otherwise, for every left vector $f$ the
factorized quadratic form on $f\otimes y$ vanishes, since $A^\dagger$
preserves the right constraint. Apply (3) and $\varepsilon<1$ to get
$M(f\otimes y)=0$. The support condition gives $Ty=0$. The kernel
inclusion implies surjectivity by rank-nullity.

For any $x\in U$, expand its lift over the left tensor's columns.
For each free right coefficient $v$ choose $w\in F$ such that
$B(v-w)\perp TF$. Substituting $w$ for $v$ gives an element $z\in W$.
The factorized form between every right-constrained lift and this
residual vanishes. Summing (3) over the physical spectators and using
Cauchy–Schwarz gives

$$
 \|P_V(x-z)\|\le\varepsilon\|x-z\| .
$$

When $x\in U\cap V$ this forces $x=z$. When $x\perp W$ it gives
$\|P_Vx\|^2+\|z\|^2\le\varepsilon^2(\|x\|^2+\|z\|^2)$.
Dropping $(1-\varepsilon^2)\|z\|^2$ proves (2). The correction need
not have minimum norm. This removes any loss from separately estimating
inverse Gram operators. Grouping the virtual indices of the PEPS gives
the stated physical images, with $W=\operatorname{ran}P_{XYZ}$ in the
absence of a bypass.

### At zero error the test is necessary for universal gluing

Attach the identity on each of $L$ and $R$, with no other virtual legs
on those attachments. Equivalently, put one unnormalized maximally
entangled pair across each of the two cuts. Use $U,V,W$ for the
resulting physical images. The following are equivalent.

1. $P_U P_V=P_W$ for **these two identity attachments**.
2. The relative factorization (3), including its support condition,
   holds with $\varepsilon=0$.
3. For **every pair** of outer tensors, the joint image is the
   intersection and the two projections multiply to its projector.

There is no injectivity requirement. Commutation alone could leave
the joint image strictly smaller than the intersection. Likewise an
identity for a *particular* nonidentity pair need not be universal.

For the nontrivial implication, index the two physical spectator spaces
by $i\in L,j\in R$ and put
$$
 (R_p x)_{ij}=\delta_{ip} M(x\otimes j),\quad
 (C_q y)_{ij}=\delta_{jq} M(i\otimes y),\quad
 (Jz)_{ij}=M(i\otimes z\otimes j)
$$
with $x,y,z$ on $LE,ER,E$ respectively. Thus $R_p x\in V$,
$C_q y\in U$, and $\operatorname{ran}J=W$. Choose a linear lifting
$J(Sx)_p=P_W R_p x$ by splitting the surjection onto $W$. Then
$$
 \langle R_p x,C_q y\rangle=\langle J(Sx)_p,C_q y\rangle.
$$
For full inputs $u,v$ set $x=u_{\cdot\cdot q}$, $y=v_{p\cdot\cdot}$.
Sum over $p,q$ to get
$G=S^\dagger G_{ER}$, with $G_{ER}=\operatorname{Tr}_L G$.
This is (3) with the *actual* right marginal and $T=B$.
The forward estimate gives the other nontrivial implication.

**Relation to Markov states.** Taking the partial trace over $R$ gives
$G_{LE}=S^\dagger G_E$, hence
$$
 G=G_{LE}G_E^+G_{ER}.
$$
Here $+$ denotes the inverse on the support. Indeed $G_{ER}$ is supported
on $\operatorname{supp}G_E\otimes R$ by positivity. Conversely this product
is already of the required form. For nonzero $G$ normalize and compress
$E$ to its support. This is the known Belavkin–Staszewski Markov condition
in [Bluhm, Capel, Costa Rico and Jenčová, Theorem 3.3](https://arxiv.org/abs/2501.09708).
The two *unwhitened* marginals need not commute. The Lean proof covers
the projection equivalence and the recovered marginal factor. The
pseudoinverse reformulation and comparison with quantum information
terminology are mathematical interpretations.

### How stable is the converse?

Let $\delta=\|P_UP_V-P_W\|$ for the identities. Put
$d_L=\dim L\ge 1$, $d_R=\dim R\ge 1$. If the two normalized
marginals satisfy $G_{LE}/d_R\le aI$ and $G_{ER}/d_L\le bI$, then

$$
 \boxed{\quad
 \|G-G_{LE}G_E^+G_{ER}\|
 \le \delta \sqrt{(d_L^2-1)(d_R^2-1)ab} . \quad} \tag{4}
$$

No lower bound is needed for (4). If $G\ge sI>0$, divide the
right side by $s$ for a relative product error in (1). Whenever
this is below one, it controls the defect for **every** attachment.
One may take $a=b=\|G\|$. The smaller marginal bounds can help.

The Lean statement uses a linear solution $S$ of $G_E S=G_{LE}$
and the product $S^\dagger G_{ER}$. The equation has a solution
by the orthogonal lift above. Any two solutions give the same
product because their difference is invisible after contraction
with $J$. In matrix notation one can use $S=G_E^+G_{LE}$.

**Proof of (4).** Put $D=P_U P_V-P_W$. For inputs $u,v$, the difference
of their Gram forms equals
$$
 \sum_{p,q}\langle D R_p u_q,C_q v_p\rangle,
$$
where $u_q$ and $v_p$ are slices as above. Since $D$ and $D^\dagger$
annihilate $W$, one may replace $R_p x$ by $R_p x-Jx_p/d_L$ and
$C_q y$ by $C_q y-Jy_q/d_R$. Summing the squared norms of the first
replacement gives at most
$$
 d_R a\sum_{p,i}\|\delta_{ip}x-i\otimes x_p/d_L\|^2
 = d_R a(d_L-1/d_L)\|x\|^2.
$$
The other side gives $d_L b(d_R-1/d_R)\|y\|^2$. Sum over the remaining
slices and use Cauchy–Schwarz. Keeping the joint component would cost
$d_L d_R$ in place of $\sqrt{(d_L^2-1)(d_R^2-1)}$.

**Sharpness and relation to maximal correlation.** When $\dim E=1$
and $G\ne 0$, $\delta$ equals the quantum maximal correlation of
$G/\operatorname{tr}G$. To see it, write the row and column vectors as
$M(X\otimes I)$ and $M(I\otimes Y)$, with the spectator coordinates
as column indices. Their inner product is
$\operatorname{tr}G(X^\dagger\otimes Y)$ and their squared norms are
$\operatorname{tr}G_L XX^\dagger$ and $\operatorname{tr}G_R YY^\dagger$.
The joint line is spanned by $M$. Orthogonality to it gives the two
centering conditions of [Beigi, equations (2)–(3) and Theorem 1](https://arxiv.org/abs/1210.1689).
Thus $\delta$ removes precisely the top, constant component. The
identification with maximal correlation is used here only to interpret
the formulas.

Take $L=R=\mathbb C^d$, $\dim E=1$, and
$G=I+t|\Phi\rangle\langle\Phi|$, where
$\Phi=\sum_i |ii\rangle/\sqrt d$ and $t>0$. Here
$a=b=1+t/d^2$ and the recovered product is $aI$.
On centered matrices the $I$ part contributes zero and the rank-one
part gives $(t/d)\operatorname{tr}(X^\dagger Y^{\mathsf T})$.
Hence $\delta=t/(d^2+t)$ by Hilbert–Schmidt duality.
Both sides of (4) equal $t(1-1/d^2)$ for $d\ge 2$.

For even $d$, choose the left tensor to span the first $d/2$ basis
vectors and the right tensor to span the other half, each with a
one-dimensional physical index. The two normalized half-diagonals
of $\Phi$ belong to the respective one-sided input spaces and their
images are orthogonal to the joint image. Their squared norms after
$M$ are $1+t/2$, with inner product $t/2$. The defect is therefore at
least $t/(2+t)$. The scalar product $\frac{2(1+t)}{2+t}I$ in (1)
gives the matching upper bound. Thus a quadratic dimension loss from
the identity test to arbitrary attachments is unavoidable even with
fixed conditioning. This example establishes the order of growth for
the relative estimate, without claiming the best relative constant.

**Conditioning cannot simply be dropped.** In fixed dimensions
$d_L=d_R=2$, $\dim E=1$, let $G$ be diagonal with weights
$(1,u,u,c u^2)$, $0<u<1$ and $c>1$. The normalized two-by-two
weight matrix gives
$\delta=(c-1)u/((1+u)(1+cu))\to 0$. Taking both attachments equal
to $\operatorname{diag}(c^{1/4}\sqrt u,1)$ changes the effective
weights to a multiple of $(1,1/\sqrt c,1/\sqrt c,1)$, hence the
defect to $(\sqrt c-1)/(\sqrt c+1)$. These tensors are all injective.
A small identity-probe error alone gives no uniform modulus for arbitrary
attachments.

## 2. Sharpness and the danger of hidden legs

These two examples are analytic checks. Take a path of three sites with
two-dimensional bonds. The end maps embed the virtual bases isometrically.
The middle tensor is diagonal in the two-bit basis, with
$M|lr\rangle=\sqrt{1+t(-1)^{l+r}}|lr\rangle$, $0<t<1$.
Then $G=I+tZ\otimes Z$, $Z=\operatorname{diag}(1,-1)$.
The product $(1-t^2)I$ in (1) has relative error exactly $t$.

Indeed normalized bases for $U$ and $V$, restricted to the only columns
with nonzero mutual overlaps, are

$$
 u_r=\sum_l\sqrt{G_{lr,lr}/2}\,|l,lr,r\rangle,\qquad
 v_l=\sum_r\sqrt{G_{lr,lr}/2}\,|l,lr,r\rangle .
$$

Their cross matrix has entries $(1+t(-1)^{l+r})/2$, with singular values
$1,t$. The common line $W$ accounts for $1$, leaving defect exactly $t$.
Padding the end spins to physical dimension four changes none of these
values. The bound in (2) therefore cannot be reduced for arbitrary tensors.

Now insert a free two-level $E$ and set $M$ to zero on $E=1$, unchanged
on $E=0$. With $p=|0\rangle\langle0|$ and $x=|0\rangle\langle1|$,
the new Gram operator factors **exactly** as

$$
 (I\otimes p+Z\otimes x)_{LE}
 (p\otimes I+t x^\dagger\otimes Z)_{ER}.
$$

The three physical images are unchanged and their defect is still $t$.
An extra dangling bond realizes this example on a graph. Thus the support
qualification for singular tensors cannot simply be deleted. This leaves
a genuine issue for general MPO-injective PEPS.

## 3. One boundary Hamiltonian

Suppose $G=e^{2H}$ for a Hermitian interaction on the individual boundary
bonds. Write $H_D$ for its terms supported inside $D$. Set
$A=H_{LE}, B=H_{ER}, C=H_E$ and let $P,Q$ sum the nonempty terms inside
$L,R$ respectively. A candidate for (1) is $G'=e^{2A}e^{-2C}e^{2B}$.
Define four relative exponentials on this **same** boundary,

$$
 \begin{aligned}
 U&=e^{B+P}e^{-H},&\quad U'&=e^{C+P}e^{-A},\\
 V&=e^{-(A+Q)}e^H,& V'&=e^{-(C+Q)}e^B.
 \end{aligned}
$$

Cancellation of disjoint terms gives the exact identity

$$
 e^{-H}G'e^{-H}-I=V^{-1}(U')^{-1}(V'U-U'V).
$$

If $U,U'$ are within $\eta$ of $U_0$ and $V,V'$ within $\eta$ of $V_0$,
with $[U_0,V_0]=0$, expand the last difference around those products.
With all relevant norms and inverse norms bounded by $K$ this costs at
most $4K^3\eta$.

Here is one sufficient geometric condition. For each of the cuts separating
$L$ or $R$ from the other sites, assign nonnegative integer levels. Terms
that cross the cut live at level zero. Each interaction term spans at most
$r\ge1$ levels in the sense that its maximal minus minimal level is at most
$r$. The total norm of all terms incident on any one level is at most $J$.
For an integer $N\ge1$, the two neighborhoods through level $Nr$ must
be disjoint and each must avoid the opposite attachment.

Restrict to these neighborhoods to get commuting approximants. The
imaginary-time locality estimate used in Lean gives, for $0<\theta\le1$,

$$
 F(t)=\exp(e^{2(r+1)J/t}-1),\qquad K=\exp(JF(1)),\qquad
 \eta=2JF(\theta)K^2\theta^N .
$$

Thus (1) holds with $\varepsilon=8JK^5F(\theta)\theta^N$ if the latter is
below one. At fixed $r,J$ one gets decay faster than any fixed exponential
in $N$ by choosing $\theta$. The prefactor can be very large. This result
requires the indicated locality of the logarithm of a Gram matrix.
A short physical correlation length alone does not establish that input.
For interactions with tails, [How fast must the boundary interaction
decay?](peps-boundary-decay.md) gives a weighted support estimate and
a family with exponentially small long interactions but defect tending
to one.

**Ordinary per-site version.** Place the boundary bonds in distinct slots
on a circle. The attachments are intervals separated on both sides by
at least $w$ slots. Empty slots allow for missing exterior bonds.
For a rectangular overlap the two long sides are the attachments, and
the other two sides supply the buffers. Assume cyclic diameter at most
$r$ for every term, with $r\ge1$, and incident norm sum at most $j$ per
bond. Distance from a seam starts at zero on both adjacent slots. Take
the distance from the nearer seam of an attachment, divide by $r$ and
round down. A level contains at most $4r$ slots. Crossing terms lie at
level zero. Each term spans at most one step. Thus use **range one and
$J=4rj$** in the displayed estimate above, provided $w\ge 2(N+1)r$.
The exponent $2(1+1)J$ in $F(1)$ then scales linearly with the range.

## 4. Fixed-width strips

Layer the vertices so that no internal edge skips a layer. Take a strip
$S_i$ for each consecutive pair of layers $i,i+1$. Suppose each common
layer of $S_i,S_{i+1}$ passes (3) with $\varepsilon<1/2$. One can replace
layer $i$ by the entire preceding prefix without changing the splitting
$L,E,R$ of the common layer. By (2), adding the next strip therefore gives
exactly the open space of the enlarged region. By induction the intersection
of all strip spaces is the open space of the region $D$.

The two-projection bound on the orthogonal complements gives
$\{Q_{S_i},Q_{S_j}\}\ge-\varepsilon(Q_{S_i}+Q_{S_j})$ for neighbors.
Non-neighbors are disjoint. Squaring the sum and using its kernel yields

$$
 \sum_i Q_{S_i}\ge(1-2\varepsilon)Q_D .
$$

Apply this twice, with a second cover of every strip in another direction
at error $\eta<1/2$. For the canonical patch parent,

$$
 \sum_{\text{patches }T} Q_T \ge (1-2\varepsilon)(1-2\eta) Q_D .
$$

For a positive interaction with nonempty supports, suppose the sum $H_T$
of the terms supported inside each patch obeys $H_T\ge\gamma Q_T$.
Each term can occur at most twice per direction, since any one of its
vertices can. Thus

$$
 H_D\ \ge\ \tfrac{\gamma}{4}(1-2\varepsilon)(1-2\eta) Q_D .
$$

On the full graph, if the PEPS is nonzero and the interaction annihilates
it, these are genuine spectral gaps with a unique ground state.
For a proper region $D$ with nonzero open space, the same estimates
apply with its full, possibly degenerate, open space as the ground
space. For the second estimate each term must annihilate the open
space of its own support. This follows for regional parents by nesting.
Physical spins outside $D$ are spectators. In particular one can embed
an open box in a larger graph to keep its dangling bonds free.

On an open square lattice, take layers of width $w$, folding a remainder
into the last layer. A short side gives one strip. Tested overlaps have
width exactly $w$ and every patch fits inside a $3w$ by $3w$ box.
The tests still include long thin overlaps. Passing just the bounded-size
ones would leave a gap in the argument. The first and second sets of tests
can use different constants. With the per-site condition, given any
$0<\varepsilon<1/2$ take $\theta=1/2$ and $N\ge1$ with
$8JK^5 F(1/2)2^{-N}\le\varepsilon$. Then $w=2(N+1)r$ suffices for
every box satisfying that condition on the tested boundaries. The
canonical patch gap is at least $(1-2\varepsilon)^2$. Increasing the
patch size here changes the Hamiltonian.

## Lean and finite checks

All links below are relative to this repository. The Lean names in the
last column are under `TNLean.PEPS.Overlap`.

| Argument | Module | Entry points |
| --- | --- | --- |
| Correction and relative form | [BoundaryFactorization](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryFactorization.lean) | `IsFactorization.of_injective`, `IsFactorization.overlap` |
| Identity test and converse | [BoundaryProbe](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryProbe.lean) | `Probe.Exact.recovery`, `Probe.exact_iff_factorization`, `Probe.Exact.all_attachments` |
| Quantitative converse | [BoundaryProbe](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryProbe.lean) | `Probe.exists_recovery`, `Probe.IsRecovery.product_eq`, `Probe.MarginalsLE.recovery`, `Probe.MarginalsLE.of_upper`, `Probe.MarginalsLE.factorization` |
| Exact tensor contraction | [OpenRegionUnion](../../TNLean/PEPS/Tensor/Region/OpenRegionUnion.lean), [BoundaryContraction](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryContraction.lean) | `Triplet.fullBoundary_weight` |
| Physical projectors | [RegionOverlap](../../TNLean/PEPS/ParentHamiltonian/Gap/RegionOverlap.lean) | `Triplet.defect`, `Triplet.martingale`, `regional_gap` |
| Relative products | [BoundaryGram](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryGram.lean) | `Boundary.relative_product_of_cuts`, `Boundary.factorization` |
| Finite-range estimates | [BoundaryLocality](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryLocality.lean) | `Boundary.factorization_of_levels`, `Triplet.factorization_of_local_boundary` |
| Perimeter and uniform width | [BoundaryPerimeter](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryPerimeter.lean) | `Boundary.Perimeter.Local.levels`, `Triplet.factorization_of_perimeter`, `Square.exists_width` |
| Gap and geometry | [StripGap](../../TNLean/PEPS/ParentHamiltonian/Gap/StripGap.lean) | `StripCover.comparison`, `StripCover.open_patch_gap`, `StripCover.open_bulk_gap`, `StripCover.patch_gap`, `StripCover.bulk_gap`, `Square.gap` |

Run [the NumPy checks](check-peps-one-boundary.py) with

```bash
OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-one-boundary.py
```

They contract the physical images directly, test the identity probe with
rank-deficient noncommuting marginals, check the sharp bound (4),
the amplification examples and both examples in section
2, test the relative exponential identity for noncommuting four- and
six-qubit cycles and diagonalize a path parent. The path calculation omits
unused end-spin dimensions. The example calculations and numerical
experiments are separate from the formal proof.
