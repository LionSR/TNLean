# Which length-dependent fixed points can be PEPS boundaries?

Research note for review. The results concern the **one-row Gram boundary** of a homogeneous square-lattice tensor and **two-site** blocking. With both local equations and a nonzero $2\times2$ torus, all periodic physical states are weighted GHZ states up to on-site phases. The projective constructions realize genuine length dependence on virtual levels of a gapped product PEPS. Sections 1–5 give the algebraic argument, Section 6 gives a separating example, Section 7 treats the vacuum and ordered-group examples, and Section 8 treats physical states. Section 9 specifies the extent of the Lean proofs.

## 1. Answer and conventions

For the horizontal equation below, **exact radial invariance at widths one and two forces copy fusion**. This holds even if the vertical and horizontal bond dimensions differ, the native doubled tensor is noncanonical, and the comparison tensor agrees with it on only two consecutive normalized rings of widths at least two.

| Additional condition on the horizontal equation | Consequence |
| --- | --- |
| Exact radial invariance at widths 1 and 2 | Copy table after weighting the representatives by their sector traces |
| Unit maximum horizontal canonical weight of the MPDO | Same result without radial blocking |
| Projective radial invariance, simple eigenspace at width 2 | Same result |
| Projective radial invariance with normal or invertible horizontal insert | Integer table after a fixed rescaling |
| Two local blocking equations, projective radial invariance, no regularity of the insert or eigenspace | A product PEPS realizes $1+(7/25)^L$ with an oblique insert |

In the first three rows, if each active vertical canonical weight is at most one, even the **original** table is the copy table. The last example has canonical blocks normalized to transfer radius one, but the maxima of the multiplicity weights are strictly below one on **both** axes. It therefore does not meet the additional maximum-weight convention of [CPSV, §2.3, source line 246](../../Papers/1606.00608/MPDO-22-12-17-2.tex#L246). Under that convention the second row already excludes the example. A global change of tensor scale would generally break trace preservation.

Write $A^s_{lr}$ for the vertical matrix of a PEPS, with row index up and column index down. Write $K_{\mathbf s}$ for the periodic contraction along $N$ sites with physical string $\mathbf s$, leaving the vertical matrix indices open. Use ordinary trace. Define

$$
 T_N(X)=\sum_{\mathbf s}K_{\mathbf s}XK_{\mathbf s}^\dagger,\qquad
 S_N=T_N(I),\qquad
 M^{uv}_{(l,l'),(r,r')}=\sum_{s,b}A^s_{lr}(u,b)\overline{A^s_{l'r'}(v,b)} .
$$

Thus $S_N=O_N(M)$, where $O_N$ denotes periodic matrix product contraction. The projective condition is $T_N(S_N)=\lambda_N S_N$ with $\lambda_N>0$. For $S_N\ne0$ this is the spectral radius, since positivity gives $\|T_N^k\|=\|T_N^k(I)\|=\lambda_N^{k-1}\|S_N\|$ in the operator norm for $k\ge1$. Exact means $\lambda_N=1$ **in this very normalization**. Conjugating the local tensor by a nonunitary virtual gauge need not preserve this convention. The spectrum of $S_N$ need not be a physical Schmidt spectrum. For instance, the opposite half of a cylinder supplies a second environment, and a degenerate transfer may require a choice of boundary conditions.

We use exactly the horizontal equation of [the existing PEPS specification](../paper-gaps/cpsv16_peps_boundary_rfp_specification.tex) for [CPSV, arXiv:1606.00608v4, §4.2](https://arxiv.org/pdf/1606.00608v4), source lines 716–729. With a two-leg unitary $U$, a physical isometry $V$ from one spin to two, and a fixed matrix $B$, it is

$$
 U\left(\sum_m A^s_{lm}\otimes A^t_{mr}\right)U^\dagger
 = \left(\sum_x V_{st,x} A^x_{lr}\right)\otimes B,\qquad
 D=BB^\dagger,\quad \operatorname{Tr}D=1.                         \tag{1}
$$

Radial blocking is the transposed-axis equation, with its own $W,V',C$. The horizontal indices on the two sites become one retained horizontal index and one detached index. We will also consider the consequences of the transfer equations alone without assuming this second local equation. In particular, requiring both inserts to have unit Frobenius norm is different from requiring both transfer rates to be one.

Let $\mathcal M_j(X)$ have matrix entries $\operatorname{Tr}(M^{u_1v_1}\cdots M^{u_jv_j}X)$ for **every** virtual matrix $X$. Closing the physical isometry in (1) gives

$$
 U\mathcal M_2(X)U^\dagger=\mathcal M_1(X)\otimes D.              \tag{2}
$$

The inverse channels on these images trace out $D$ after conjugation and insert it before reverse conjugation. This is the strong unitary insertion considered in [CPSV, Appendix D, source lines 2110–2116](../../Papers/1606.00608/MPDO-22-12-17-2.tex#L2110). They already noted the necessary rank law $\operatorname{rank}S_N=\operatorname{rank}S_1(\operatorname{rank}D)^{N-1}$ and its failure for a Fibonacci example. The fusion restrictions below go beyond this test. The general channel definition (Definition 4.1) alone admits [length dependence](length-dependent-fusion.tex).

## 2. Three reasons for a pure insert

Conjugate the full two-column transfer by $U$ on input and output. On a simple tensor $Y\otimes Z$ it becomes

$$
 T_1(Y)\otimes B Z B^\dagger .                                   \tag{3}
$$

Indeed, close $l=r$ in (1), sum the two physical indices against their conjugates, and use $V^\dagger V=I$. The row at width one is nonzero for a nonzero solution of (1). One proof uses $E=\sum_u M^{uu}$, for which (2) gives $E^2=E$. An entry of $E$ on doubled diagonal indices is a sum of squared moduli of site entries. Hence $\operatorname{Tr}E>0$. Evaluating (3) first on the identity and then on the resulting $S_2$ gives

$$
 US_2U^\dagger=S_1\otimes D,\qquad BDB^\dagger=tD,\quad
 t=\lambda_2/\lambda_1.                                          \tag{4}
$$

**Exact transfer.** For $t=1$, put $F=B^\dagger B$. Then $\operatorname{Tr}(DF)=1$ and both factors are positive with trace one. Equality in Hilbert–Schmidt Cauchy–Schwarz and $\operatorname{Tr}D^2\le1$ gives $D=F$ of rank one. In particular the conclusion also holds for equal positive rates.

**Simple projective eigenvalue.** Suppose the complex eigenspace at $\lambda_2$ is spanned by $S_2$. By (3), every solution of $BZB^\dagger=tZ$ is proportional to $D$. Use $Z=BD$ to get $BD=zD$, hence $DB^\dagger=\bar zD$ and $|z|^2=t$. Now every $DXD$ solves the same equation, and this space has dimension $(\operatorname{rank}D)^2$. This forces purity.

There is a useful quantitative version. Repeatedly apply (1) around a row and close the remaining horizontal indices. The resulting row channel is unitarily conjugate to $T_1\otimes(\operatorname{Ad}_B)^{\otimes(N-1)}$ with $\operatorname{Ad}_B(Z)=BZB^\dagger$. The physical mixing is an isometry, so it cancels in the channel. On the support of $D$, of dimension $k$, the map $D^{-1/2}BD^{1/2}/\sqrt t$ is unitary by (4). Conjugating each of its $k$ orthogonal eigenprojections by $D^{1/2}$ gives $k$ independent eigenmatrices of $\operatorname{Ad}_B$ at $t$. Thus the row eigenspace at $\lambda_1t^{N-1}$ has dimension at least $k^{N-1}$. Subexponential degeneracy along an unbounded sequence of widths suffices for purity. This is virtual degeneracy, without an inference about the physical ground-space dimension.

**Horizontal canonical weights.** Put $\mathcal E(X)=\sum_{u,v}M^{uv}X(M^{uv})^\dagger$. Equation (2) gives

$$
 \mathcal E^2=(\operatorname{Tr}D^2)\mathcal E.                    \tag{5}
$$

To see this entry by entry, take Hilbert–Schmidt pairings of (2) for two matrix-unit insertions. The resulting Gram entries are exactly the matrix-unit coefficients of the two transfer maps. A retained horizontal block with nonzero weight $w$ has an eigenmatrix at $|w|^2$, by embedding a fixed vector of its normal block. Thus **every** retained horizontal weight satisfies $|w|^2=\operatorname{Tr}D^2$. A single unit weight suffices.

## 3. What a canonical boundary presentation sees

If a different canonical horizontal RFP tensor $M'$ realizes the normalized states at widths $n,n+1$ for some $n\ge2$, then (2) holds for it with the **same** $U,D$. Here and below canonical means a weighted sum of normal blocks up to the retained-coordinate convention, with the unit-maximum requirement stated separately. For clarity, the transport argument works as follows.

* The traces are constant and nonzero at all positive widths because $E^2=E$. Thus equality of the normalized states gives proportional unnormalized rings at both widths with the same constant.
* Apply the two-to-one and one-to-two maps of the native tensor at the two widths. On the comparison tensor their differences from the desired identities vanish against every exterior word of length $n-1$. Their matrix coefficients belong to the linear span of the letters and of length-two words of $M'$.
* In a canonical all-insertion RFP the span of words of every positive length equals the one-letter span, by the two local channel equations. The trace pairing is nondegenerate on this span. The common span is an algebra under multiplication and is a subdirect product of simple matrix algebras by block injectivity at large length. Its radical projects to zero in each block, hence is zero. Its faithful finite-dimensional representation is a direct sum of simple representations with positive multiplicities, giving nondegeneracy. Therefore the tested identities hold on all insertions. Equivalently, apply the same exterior test directly to (2), using it on the native tensor.
* One can now extend the proportionality in either direction. The Lean proof uses the consecutive-ring and periodic-transfer lemmas from the earlier [fusion note](length-dependent-fusion.tex). The comparison requires no canonical form of $M$.

Use the vertical letters $V_{ij}(u,v)=M'^{uv}_{ij}$, with $i,j$ horizontal bond indices. By CPSV Proposition 4.13 and Theorem 4.14, in active coordinates

$$
 V_{ij}=\bigoplus_a \mu_a\otimes B_a^{ij},\qquad
 \mu_a=\operatorname{diag}(u_{ai})_{i=1}^{m_a}>0.
$$

Here $m_a$ is a **count** and $s_a=\operatorname{Tr}\mu_a$ is the sector trace. The normal representatives $B_a$ form a basis of normal tensors (BNT). Their periodic operators $O_a(L)$ are independent at all sufficiently large $L$. Write

$$
 O_a(L)O_b(L)=\sum_c c_{abc}(L)O_c(L),\qquad
 c_{abc}(L)=\sum_{j=1}^{k_{abc}}x_{abcj}^L,\quad x_{abcj}>0.
$$

The same roots occur in the exact local product decomposition of Theorem 4.14(iii), with inactive zero complements understood. If originally given only clause (ii), take the matched decomposition of the blocked tensor from the RFP theorem. The two tables on the same representatives agree at all sufficiently large heights by independence, hence at all positive heights by uniqueness of nonzero power sums.

**Trace partners.** For each $a$ there are $b$ and matrices $X_{ij}=B_a^{ij}(x,y)$, $Y_{ij}=B_b^{ij}(u,v)$ with $\operatorname{Tr}XY\ne0$. Indeed, the one-letter span above is also the span of these horizontal matrices, since the physical change of coordinates is unitary and each retained weight is nonzero. Each sector contains a nonzero such matrix. Apply nondegeneracy of the trace pairing. Both orders of the product are nonzero. Moreover $XYX\ne0$ since otherwise $(XY)^2=0$. By the local fusion identity, $XY$ is a linear combination of horizontal matrices from labels $c$ with $k_{abc}>0$. Consequently there exist $b,c,e$ with both $k_{abc}>0$ and $k_{cae}>0$. The Lean argument for nondegeneracy uses the existing two-site slice separation lemma.

**Multiset comparison.** Taking (2) on matrix units identifies the doubled vertical letters up to a unitary with $V_{ij}\otimes D$. Hence the periodic vertical vector of the blocked tensor is multiplied by $\operatorname{Tr}D^L$. If $D=pP$ for a rank-$k$ projection $P$ and $p>0$, comparing each independent output at all sufficiently large $L$ gives

$$
 \biguplus_{a,b,i,j,h}
 \{u_{ai}u_{bj}x_{abch}\} =
 k\ \text{copies of }\{p u_{c\ell}\}_{\ell=1}^{m_c}.             \tag{6}
$$

Indeed the two multisets have equal power sums on a tail, so a Vandermonde matrix on the distinct nonzero values identifies the multiplicities. This argument recovers counts without equating empty periodic words, whose dimensions differ.

## 4. A pure insert forces the copy algebra

Now $k=p=1$. Counting (6) gives $m_c=\sum_{a,b}m_a m_b k_{abc}$. On summing over $c$,

$$
 \sum_a m_a = \sum_a m_a R_a,\qquad R_a=\sum_{b,c}m_b k_{abc}\ge1
$$

by the trace partners. Thus every $R_a=1$. Each output occurs, and there are at most as many input-pair occurrences, counting roots, as labels. Each output therefore has just one splitting $a,b$ and one root.

Choose a height at which the representatives are independent and write $z_{abc}=c_{abc}(L)$. Associativity holds for this numeric table, whose support is precisely $k_{abc}>0$. Given $z_{abc}\ne0$, choose a partner $t$ with $z_{cte}\ne0$. Then

$$
 0\ne z_{abc} z_{cte}
 =\sum_i z_{abi}z_{ite}=\sum_i z_{bti}z_{aie}.
$$

Uniqueness of the splitting at $e$ forces $a=c$. Applying associativity with a nonzero $z_{tcf}$ on the other side forces $b=c$. All products are diagonal and the count becomes $m_c=m_c^2$, hence $m_c=1$. Equation (6) now gives

$$
 c_{abc}(L)=[a=b=c]s_c^{-L},\qquad
 (s_a^L O_a(L))(s_b^L O_b(L))=[a=b]s_a^L O_a(L).              \tag{7}
$$

This is an algebraic copy table. Self-adjointness of the individual idempotents is unnecessary. Normality gives $\|O_a(L)\|_F\to1$ by the primitive transfer trace formula. From $O_a(L)=s_a^L O_a(L)^2$ and submultiplicativity of the Frobenius norm, $s_a<1$ is impossible. Each $s_a$ is its sole weight. The upper bound one on the vertical weights therefore yields $s_a=1$.

For arbitrary positive physical blocking, the earlier [blocking theorem](../../TNLean/MPS/MPDO/Fusion/BlockedCoefficientRigidity.lean) identifies the original tables by a single relabeling. Thus this conclusion about the existence of a fixed rescaling survives regrouping the horizontal spins.

## 5. A flat insert gives integers

Take $D=pP$ with $P^2=P$ and $p>0$. There is no need to assume rank one. Consider any within-label weight ratio $r=u_{ai}/u_{aj}$. Take the return product $ab\to c$, $ca\to e$ found in Section 3. In the first step, choose one weight of $b$ and one fusion root. Using (6) on the two weights of $a$ gives weights of $c$ in the same ratio $r$. Fuse them with the respective weights of $a$ using one root for the second step. This produces two weights of $e$ in ratio $r^2$. The finite set of positive ratios is closed under squaring and inversion and hence contains only one. Write $u_a$ for the common weight within a label. Equation (6) reduces to

$$
 u_a u_b x_{abch}=p u_c .
$$

Replacing $B_a$ by $(u_a/p)B_a$ sends every nonzero root to one, and gives the integer $k_{abc}$ at every positive height. This does not assert a unitary fusion category, rigidity of a category, or constancy of the raw table in arbitrary gauges.

For projective radial transfer, a normal $B$ gives $D^2=tD$ by (4). Invertibility alone gives $D=tI$ by cancelling $B$ and $B^\dagger$. More generally the previous proof applies whenever the insert has equal nonzero singular values. Thus genuine length dependence requires a **singular**, **nonnormal** insert with unequal nonzero singular values.

Here is a dimension check on padding. In a basis adapted to the range of $B$, write its top row of blocks as $(X,Y)$ and its bottom row as zero. On the $k$-dimensional range write $D_0=XX^\dagger+YY^\dagger>0$. By (4), $XD_0X^\dagger=tD_0$. Hence $X=\sqrt t\, D_0^{1/2} Q D_0^{-1/2}$ for a unitary $Q$, and

$$
 I-t QD_0^{-1}Q^\dagger = D_0^{-1/2}YY^\dagger D_0^{-1/2}.
$$

All nonzero eigenvalues of $D$ are at least $t$. At most $d-k$ exceed $t$, where $d$ is the vertical leg dimension.

## 6. A projective example with a gapped physical parent

Let the physical index be a qubit, horizontal dimension 2 and vertical dimension 9, viewed as two qutrits. For $i=0,1$ let

$$
 F_i=|i\rangle(\langle i|+\sqrt3\langle 2|),\qquad
 a=1/\sqrt{32},\qquad A^s_{lr}=[s=0]\,aF_l\otimes F_r .
$$

The products obey $F_iF_j=[i=j]F_i$. In (1) retain the two outside qutrits of adjacent vertical pairs, moving the two inside qutrits to the detached slot. This unitary permutation yields $B=a\sum_i F_i\otimes F_i$. The radial equation follows from the product rule for $F_i$, using a controlled bit flip on each pair of horizontal indices and $C=a|0\rangle\langle0|$. Both physical isometries copy the computational basis. Explicitly, for the nonzero physical letter,

$$
 A^0_{lr}A^0_{l\oplus i,r\oplus j}=A^0_{lr}C_{ij}.
$$

Both diagrams hold as local equalities. The copies also agree under either order of physical refinement. The periodic row is a single Kraus operator $R_N$, a product of $B$ on disjoint pairs $(R_i,L_{i+1})$. Since $B^2=aB$,

$$
 S_N=R_NR_N^\dagger,\quad T_N(S_N)=32^{-N}S_N,\quad
 \operatorname{Tr}(R_N^M)=(2a^M)^N>0 .
$$

The two-direction torus contraction gives the same scalar by either order of blocking. Replacing $A$ by $A/a$ makes the radial transfer exact and preserves the normalized boundary, but now $\operatorname{Tr}BB^\dagger=32$. The native one-site and two-site traces differ, so there is no trace-preserving all-insertion equation for that rescaled Gram tensor. The transfer is a scaled projection of rank $4^N$ as a linear map. This explains how the example escapes the simplicity criterion. The insert $D$ vanishes off the span of $|00\rangle,|11\rangle$, where it is

$$
 \frac1{32}\begin{pmatrix}16&9\\9&16\end{pmatrix}.
$$

It has trace one, eigenvalues $25/32,7/32$ and purity $337/512$. The normalized boundary consists of disjoint mixed entangled bonds. For $N\ge2$ one such bond has negativity $9/32$ across its two halves. The physical torus state is exactly $|0\rangle^{\otimes NM}$, with the local frustration-free parent $\sum_v |1\rangle\langle1|_v$ and gap one. The open-patch PEPS images are also the product lines. The bond variables can be dropped completely in the physical description.

**The vertical table.** Set $f_{ii}=4$, $f_{ij}=3$ for $i\ne j$. On the four active vertical levels let $A_{ij}'=(f_{ij}/5)|i\rangle\langle j|$. Contracting the lower leg of the PEPS gives the vertical letter, at horizontal bond pair $(l,l'),(r,r')$,

$$
 \frac{f_{ll'}f_{rr'}}{32}|lr\rangle\langle l'r'|
 = \frac{25}{32} A'_{ll'}\otimes\overline{A'_{rr'}} .
$$

All other levels are zero. The four-letter tensor $A'$ spans every matrix unit and is left canonical. Its doubled tensor is also injective and left canonical, and is the sole normal vertical block. Its periodic operator is $|\psi_L(A')\rangle\langle\psi_L(A')|$. The squared norm of this vector is the trace of the $L$th power of the matrix with diagonal $16/25$ and off-diagonal $9/25$. Thus

$$
 c(L)=1+(7/25)^L,\qquad
 c(n)c(n+2r)-c(n+r)^2=(7/25)^n(1-(7/25)^r)^2>0.
$$

The determinant remains nonzero after multiplying by any nonzero geometric sequence. This is genuine length dependence in the sense of the question after CPSV Theorem 4.14. The **dimer tensor itself** was already known in TNLean. The point here is its realization on the actual nine-level Gram boundary including the zero complement, together with the two compatible local blocking equations and the transfer test.

**If both inserts must have unit Frobenius norm.** Enlarge the horizontal index to $(l,x)$ with a second bit, replacing $A^s_{lr}$ by $J_{xy}A^s_{lr}$ for

$$
 J=|0\rangle(\langle0|+\sqrt{31}\langle1|).
$$

Then $J^2=J$ and $\operatorname{Tr}J=1$, so every periodic contraction is unchanged. The radial permutation sends $((l,x),(l',x'))$ to $((l,x),(l\oplus l',x'))$. The radial insert becomes $C\otimes J$, of unit Frobenius norm. Horizontal blocking is unchanged. This redundant representation has oblique unused coordinates. The original nine-level boundary with horizontal MPO bond four supplies the canonical presentation of its periodic family. Normalizing the local inserts in this way leaves the nonunit transfer rate untouched.

## 7. Vacuum and group controls

**Five-state vacuum plus dimer.** Its rank is $1+2^N$. Already $3\nmid5$, and for every blocking size $b\ge1$, $1+2^b$ does not divide $1+4^b$, whose remainder is two. Thus there is no horizontal realization of the full family. The Lean proof rules out matching even two consecutive normalized rings starting at width at least two, by the weight argument and (7). The original all-insertion channels remain valid.

**Ordered $S_3$ constraint.** Use the data of [the earlier construction](length-dependent-fusion.tex). A flag $f\in S_3$ has $k_f$ copies of equal conditional weight. A Bell bond $j$ has grade $g_j$ and weight $w_j$. The ring is diagonal in flags and bond states, with weights

$$
 6[f_1g_{j_1}\cdots f_Ng_{j_N}=e]\prod_{i=1}^N\frac{w_{j_i}}{6 k_{f_i}} .
$$

For qutrit halves take grades $e$ four times, each transposition once and each 3-cycle once, with numerators $(71,1,1,1,7,7,7,8,8)$ over 111. The raw coefficient on the identity grade is $(71^L+3)/111^L$. In the transfer-radius-one vertical BNT it is $(71^L+3)/(9\sqrt{394})^L$, since the normalizing factor is $\sqrt{6\sum_j w_j^2}$.

* **Split flags**, $k_e=1$, $k_f=2$ otherwise. Let $J=\sum_g g$ in the group algebra. The site counting element is $(2J-e)(J+3e)=17J-3e$. Its $N$th power has identity coefficient $(99^N+5(-3)^N)/6$, the rank. In particular the first two ranks are 14 and 1641. The two different exponential bases persist after any blocking, violating the strong rank law.
* **Unsplit flags**, $k_f=1$. For $q$-dimensional halves, the rank is $(6q^2)^N/6$ and the purity is $(\sum_j w_j^2)^N/6^{N-1}$. Indeed for every bond list one can choose the first $N-1$ flags freely and the last is then determined. At the native dimension $d=6q^2$, (2) forces $D$ to have rank $d$. Thus (4) forces $D=I/d$. The required purity ratio $1/d$ contradicts $\sum_j w_j^2/6>1/d$ for nonuniform weights. This covers the 54-level and 24-level versions and their positive blockings at the corresponding native dimensions.
* With inactive padding of the unsplit example the full-rank argument no longer applies. The moments fix the nonzero spectrum of $D$ to $w_j/6$ repeated six times each, by dividing the second-ring moments by the first-ring moments. This excludes normal inserts even with padding. The dimension check in Section 5 raises the qutrit lower bound to $54+(54-18)=90$, since only 18 entries have the smallest value. The next construction gives an upper bound of 486.

For the unsplit states one can remove the grade coupling in bounded depth by the controlled permutations $f_i\mapsto f_i g_{j_i}$ on disjoint flag and bond factors. The ordered global group constraint remains. Split copies admit conditional erasure and resampling by channels. This is a statement about those boundary states. A phase claim would need a bulk realization and a specified equivalence.

### 7.1. A padded realization of every unsplit ordered constraint

Here is a positive construction, including the two unsplit examples above. It works for any finite group $G$ of order $n$, any orthonormal maximally entangled basis $\phi_j$ of $Q\otimes Q$ with $Q=\mathbb C^q$, $q\ge2$, any grades $g_j$, and any strictly positive probability vector $w$. Write $\phi_j(r,l)$ for the coefficients in right, left order. Both virtual legs have dimension $nq^4$, both inserts have unit Frobenius norm and the physical qubit is again fixed at zero. Equal dimensions do not imply a symmetry interchanging the axes.

**Dilation.** Set

$$
 a^2=\frac1{n\sum_j w_j^{-1}},\qquad
 \gamma_j=\frac{w_j}{na^2},\qquad \sum_j\gamma_j^{-1}=1 .
$$

Enlarge each right half to $P=\mathbb C^{q^3}$, with basis $|j,b\rangle$. Define $\eta_j=\sqrt{\gamma_j/q}\sum_b |j,b\rangle|b\rangle$ in $P\otimes Q$. Embed the original right half isometrically by

$$
 J|r\rangle=\sum_{j,b}\sqrt{q/\gamma_j}\,\overline{\phi_j(r,b)}|j,b\rangle.
$$

Indeed $J^\dagger J=I$ by maximal entanglement. Then $(J^\dagger\otimes I)\eta_j=\phi_j$. In a basis extending the active vectors $J|r\rangle$, put $\xi_j=(J\otimes I)\phi_j$ and $P_j=|\xi_j\rangle\langle\eta_j|$. Thus $P_jP_k=[j=k]P_j$ and $P_jP_k^\dagger=[j=k]\gamma_j|\xi_j\rangle\langle\xi_j|$. The planes spanned by $\xi_j,\eta_j$ for distinct $j$ are orthogonal.

**Local tensor.** Use $H=\mathbb C[G]\otimes Q\otimes P$ on either axis. Write $L_f|h\rangle=|fh\rangle$ and define columns from the translation register into $H$ by

$$
 E_{ru}|h\rangle=|h,r,u\rangle,\qquad
 K_{lb}|h\rangle=\sum_{j,r,u}\phi_j(r,l)\overline{\eta_j(u,b)}\,|g_j h,r,u\rangle .
$$

The horizontal matrix at vertical output $(f,l,r)$ and input $(f',b,u)$ is

$$
 A^{(f,l,r),(f',b,u)}=a[f=f'] K_{lb} L_f E_{ru}^\dagger .          \tag{9}
$$

Here $l,b,r$ range over $q$ values, $u$ over $q^3$. Output outside the active right half is zero. The physical zero is implicit. In a horizontal product the internal pair of halves carries $P_j$, and the two flags $f,k$ occur in the order $f g_j k$. On the $j$th plane of the internal pair perform $(f,k)\mapsto(fg_jk,f)$, extending by identity on the unused complement. Regroup outside halves and retained flag first. This is a unitary on the two vertical legs. It gives (1) with

$$
 B=aI_G\otimes\sum_j P_j,\qquad \operatorname{Tr}BB^\dagger=na^2\sum_j\gamma_j=1.
$$

Indeed the left exterior bond still has its original grade before the combined flag. The internal pair and the freely summed detached flag produce exactly $B$. The same permutation works on the bra because both vectors of $P_j$ belong to its control subspace.

**Radial unitary.** The important point is to implement the same basis change on both open horizontal legs. Put $\kappa=\sum_j\gamma_j/q^2$. The $E$ columns are orthonormal, and

$$
 K_{lb}^\dagger K_{l'b'}=\kappa[l=l'][b=b']I_G .
$$

This follows by summing $u$ first, using $\sum_u \eta_j(u,b)\overline{\eta_k(u,b')}=[j=k][b=b']\gamma_j/q$, then summing $r$ by maximal entanglement. Stacking two sites replaces $K,E$ by

$$
 X_{lb}=\sum_z K_{lz}\otimes K_{zb},\qquad
 Y_{ru}=\sum_w E_{rw}\otimes E_{wu}
$$

where $w,z$ run over active levels. These families have mutually orthogonal columns within each family with squared norms $q\kappa^2$ and $q$. For $R|h,h'\rangle=|h,h^{-1}h'\rangle$ their mixed Gram matrix satisfies

$$
 Y_{ru}^\dagger X_{lb}
 =\sum_j\phi_j(r,l)\overline{\eta_j(u,b)}\,L_{g_j}\otimes L_{g_j}
 =R^\dagger((E_{ru}^\dagger K_{lb})\otimes I_G)R .                 \tag{10}
$$

In the first equality the internal contraction is $\langle\eta_j|\xi_k\rangle=[j=k]$, including the case of coincident grades.

Choose $U,V$ from the group register into $H$ with $V^\dagger V=qI$, $U^\dagger U=q\kappa I$ and $V^\dagger U=I$. In each group fiber take $\sqrt q|0\rangle$ for $V$ and $|0\rangle/\sqrt q+\sqrt{q\kappa-1/q}|1\rangle$ for $U$. The prescribed images

$$
 W X_{lb}=(K_{lb}\otimes U)R,\qquad W Y_{ru}=(E_{ru}\otimes V)R
$$

have exactly the same joint Gram matrix as the sources. The map on their span is therefore a well-defined isometry and extends to a unitary $W$. Since $R(L_f\otimes L_f)R^\dagger=L_f\otimes I$, the stacked matrix $a^2 X_{lb}(L_f\otimes L_f)Y_{ru}^\dagger$ conjugates to (9) tensored with $C=aUV^\dagger$. Unequal flags and inactive outputs vanish on both sides. This proves radial blocking, with $\operatorname{Tr}CC^\dagger=na^2q^2\kappa=1$ and $\operatorname{Tr}C^N=na^N$. Both physical refinements are the same copy isometry.

**Boundary and physical contraction.** Closing (9) gives the flag projectors times the $P_{j_i}$ on successive bonds with coefficient $na^N$ if the ordered product is the identity and zero otherwise. The row $R_N$ satisfies $R_N^2=na^N R_N$, so $T_N(S_N)=n^2 a^{2N} S_N$. The Gram operator has eigenvalues

$$
 n^2 a^{2N}\prod_i\gamma_{j_i}=n^2\prod_i(w_{j_i}/n)
$$

on the allowed configurations. Its trace is $n$. After normalization this is exactly the unsplit family, embedded on each site. The earlier canonical MPDO still presents it after extending physical letters by zero. In particular the qutrit example has genuine length dependence with both virtual dimensions 486, the qubit example with 96. The coefficient refers to this canonical comparison presentation. No minimality or canonical form of the larger doubled tensor is required.

Finally $\operatorname{Tr}(R_N^M)=(na^N)^M n^{N-1}q^{2N}>0$. The same gap-one on-site parent as in Section 6 applies. The ordered constraint and the Bell entanglement are both absent from the periodic physical state. This also explains why a gap hypothesis on the physical product state by itself cannot restore rigidity for projective Gram boundaries.

### 7.2. Which coefficients occur in the two padded examples?

Here are details of the comparison tensor, following the Bell-bond appendix of [the fusion note](length-dependent-fusion.tex). On the active levels write $\phi_j(r,l)=(U_j)_{lr}/\sqrt q$ for the Weyl shift and phase matrices. For $q=2$ take grades $(e,e,t,c)$ for one transposition $t$ and one 3-cycle $c$, and numerators $(71,1,1,1)$ over 74. With bond indices $x=(g,r,s)$ and $y=(h,t',u)$, take the raw vertical letters

$$
 Z_f^{x,y}=\frac1q\sum_j w_j[g=g_j f h]\,
    U_j |r\rangle\langle s| U_j^\dagger\otimes |t'\rangle\langle u| .
$$

The vertical letter is the direct sum of $Z_f^{x,y}/n$ over flags, extended by zero. Contraction gives the claimed state, since the shared matrix-unit indices produce the Bell projector and the group trace implements the ordered constraint. Contracting just two letters and summing the shared index gives the direct sum over internal Bell labels $j$ of $w_j Z_{f g_j k}^{x,y}$ for flags $f,k$. Thus a unitary controlled by that Bell label, replacing $(f,k)$ by $(f g_j k,f)$, retains the original letter and detaches the distribution $w_j/n$ over $j,f$. This proves the all-insertion fixed point property.

For clarity the horizontal slices are $1/n$ times a basis of the regular group algebra tensored with the full $q^2$ matrix algebra, left multiplied by

$$
 \frac1q\sum_j w_j L_{g_j}\otimes U_j^{\mathsf T}\otimes U_j^\dagger .
$$

This matrix lies in the same algebra and is invertible by $w_0>1/2$. The slices therefore still form a basis. On each irreducible horizontal summand they span the full matrix algebra, giving normal blocks after transfer normalization. Transposing the array shows that the joint vertical letters span the direct sum of the full matrix algebras on the flags. They are injective in each summand and give independent traces at every positive height. By matrix-unit contraction and $\operatorname{Tr}(U_j^\dagger U_k)=q[j=k]$, the left and right Kraus sums for each $Z_f$ equal $\tau^2 I$ for $\tau^2=n\sum_j w_j^2$. Hence the BNT is $Z_f/\tau$ with multiplicity weight $\tau/n$. The fusion roots from $f,k$ to $v$ are $w_j/\tau$ for $f g_j k=v$. Their sum over both inputs for fixed output is $n/\tau$, as required by the idempotence clause of CPSV Theorem 4.14.

For either example the following ratio cancels even independent nonzero changes of scale for each label at each height.

$$
 \frac{c_{e,e,t}(L)c_{e,t,e}(L)}{c_{e,e,e}(L)^2}
 =\left(\frac{u^L}{71^L+b}\right)^2,\qquad
 (u,b)=(1,1)\text{ or }(7,3)\quad(q=2,3).
$$

It is positive and tends to zero. Even permutations of a fixed finite table could give only finitely many ratios. The vertical variation survives all these changes. It coexists with the gap-one physical product parent.

## 8. Physical rigidity for two local equations

The following additional result is an **analytic proof**. It uses no gap, injectivity or canonical form. It is particular to exact single-column and single-row removal with one physical isometry per merged pair and scalar residual loops.

**Theorem.** Suppose a homogeneous tensor satisfies both local equations of Section 1 and has a nonzero periodic vector on the $2\times2$ torus. Then every periodic vector is nonzero. There are orthonormal single-site vectors $|i\rangle$, positive integers $n_i$ and phases $\phi_i$, independent of size, such that for all $N,M\ge1$ the normalized vectors up to global phase are

$$
 \frac{\sum_i n_i\,\phi_i^{NM}|i\rangle^{\otimes NM}}
      {(\sum_i n_i^2)^{1/2}} .                                     \tag{8}
$$

In particular any extra boundary structure can be removed **at the level of the periodic physical family**. This does not produce an invertible local virtual gauge between tensors.

**Loop compatibility.** Contracting (1) along a whole pair of columns cancels the virtual unitaries. The fine vector is the coarse vector with $V$ applied to every spin of one column, times $b_M=\operatorname{Tr}B^M$. The analogous row factor is $c_N=\operatorname{Tr}C^N$. These identities include self-loops at width or height one. The $2\times2$ hypothesis implies $b_1,b_2,c_1,c_2$ and the $1\times1$ vector are nonzero by removing lines in both orders. In particular all single rows and columns are nonzero. Whenever the starting torus is nonzero, comparison of norms after adjoining one line of each type gives

$$
 |b_M|\,|c_{N+1}|=|c_N|\,|b_{M+1}|.
$$

Taking $N=1$ and then $M=1$ shows that both absolute values are geometric with common positive ratio $q$, so every torus is nonzero. Conversely a single nonzero torus with both sides at least two implies the $2\times2$ hypothesis.

All nonzero eigenvalues of $B$ are the same number $\beta$ of modulus $q$. Indeed $|b_M|^2$ is the power sum of the pairwise products of the eigenvalues with their conjugates. Uniqueness of power sums forces every nonzero product to equal $q^2$. Thus $b_M=m_B\beta^M$ and similarly $c_N=m_C\gamma^N$, with positive integer multiplicities and $|\gamma|=q$. Closing the radial equation around the horizontal direction and summing physical indices against their conjugates gives

$$
 T_N(S_N)=|c_N|^2 S_N=m_C^2 q^{2N}S_N.
$$

Projective invariance is therefore automatic here. A single scalar rescaling of the site can make these rates one precisely when $m_C=1$, using a scalar of modulus $1/q$. Preserving the horizontal normalization as well requires $q=1$.

**Spectra.** After normalization only phases remain in the removal identities. For $N,M\ge3$ a site, or an oriented nearest-neighbor pair, can be left untouched when increasing either dimension by one. Translation invariance therefore makes its density matrix independent of size. Conversely, expanding a single site shows that each adjacent pair has exactly the one-site nonzero spectrum. For a size-three edge one can first enlarge the torus away from that edge.

**A three-neighbor argument.** Let $A$ be a spin and $B,C,D$ three distinct neighbors. Then $S(A|B)=S(A|D)=0$. Strong subadditivity gives $S(A|BC)\le0$, and weak monotonicity gives $S(A|BC)+S(A|D)\ge0$. The latter follows from strong subadditivity on a purification, conditioning on $D$ and the purifying system. Thus $I(A:C|B)=0$. By [Hayden, Jozsa, Petz and Winter, quant-ph/0304007v2, Theorem 6 and Corollary 7](https://arxiv.org/pdf/quant-ph/0304007v2), the pair $AC$ is separable. This works for every edge. A one-dimensional chain lacks the third neighbor.

**From separable to perfectly correlated.** Refine any separable decomposition of $AC$ to unit product vectors $|a_i c_i\rangle$ with positive weights $p_i$. Write $x_{ij}=|\langle a_i|a_j\rangle|^2$ and $y_{ij}=|\langle c_i|c_j\rangle|^2$. Equality of the three purities gives

$$
 \sum_{ij}p_i p_j x_{ij}(1-y_{ij})=
 \sum_{ij}p_i p_j y_{ij}(1-x_{ij})=0 .
$$

Hence each pair of overlaps is either $(0,0)$ or $(1,1)$. Merging identical rays leaves a deterministic matching of orthonormal bases on both supports.

**Consistency.** For two incident edges $AB,AC$, the support on $AB$ is spanned by $|a_i b_i\rangle$. Any extension to $ABC$ has the same support restriction tensored with the third space, by positivity. Tracing out $B$ therefore makes $AC$ diagonal on $A$ in the $a_i$ basis. Conditioning on any matched basis vector of $C$ yields a pure state of $A$, necessarily one of the $a_i$. Thus all incident bases agree as rays, even for degenerate one-site spectra. Translation invariance gives two fixed permutations of this common alphabet. Each has third and fourth powers equal to the identity by periodicity and positive probability of every active label. Both permutations are trivial. Connectivity forces support on the uniform configurations.

**Size dependence.** Inserting a column into a uniform branch leaves other columns available to read its old label. Since the fine support is uniform, $V|i\rangle=x_i|ii\rangle$ for a phase $x_i$, and similarly $V'|i\rangle=y_i|ii\rangle$. Applying the adjoint isometries to the fine vectors now extends uniform support to all smaller tori. Let $a_i(N,M)$ denote the unnormalized amplitude of the uniform configuration in this basis. It gains $m_B(\beta x_i)^M$ when adding a column and $m_C(\gamma y_i)^N$ when adding a row. Comparing the two orders of enlargement gives $\beta x_i=\gamma y_i=q\phi_i$.

At $N=1$ the amplitude as a function of $M$ is the trace of the $M$th power of one matrix, the row operator for the physical bra $\langle i|$. It is geometric with nonzero base $m_C q\phi_i$. Uniqueness of power sums forces every nonzero eigenvalue of that matrix to equal the base and its positive integer algebraic multiplicity $n_i$ to equal the prefactor. Growing the width gives

$$
 a_i(N,M)=n_i m_B^{N-1}m_C^M(q\phi_i)^{NM}.
$$

This proves (8). Every nontrivial bipartition has the same nonzero squared Schmidt values $n_i^2/\sum_j n_j^2$. If the Gram boundary itself has these ranks at unbounded widths, the rank law forces a pure insert and hence copy fusion. A virtual boundary with genuine length dependence cannot have this interpretation.

A copy tensor with $n_i$ repeated labels for $i$, emitting $\phi_i|i\rangle$ and identifying the four virtual indices, generates exactly (8) after normalization. The single-site phases can be removed by an on-site unitary. The commuting nearest-neighbor penalties $I-\sum_i|ii\rangle\langle ii|$ have the span of the uniform configurations as ground space and no spectrum in $(0,1)$. Every local frustration-free check annihilating the vector on a proper patch must annihilate each of these branches. This does not identify the full kernel of an arbitrary given Hamiltonian. In particular it does not import the stronger code hypotheses of [the exact physical blocking result](exact-physical-blocking/README.md).

**Exact amount of virtual degeneracy.** In this two-axis setting, (4) has $t=q^2$. The unitary on the range of $B$ constructed in Section 2 has just one eigenvalue $\beta/q$, hence is scalar. Consequently $B^2=\beta B$ and $m_B=\operatorname{rank}D$. Closing the radial local equation expresses every two-row Kraus matrix as $c_N$ times an isometric mixing of one-row Kraus matrices. Thus $T_N^2=|c_N|^2 T_N$. The trace as a linear map is $\sum_{\mathbf s}|\operatorname{Tr}K_{\mathbf s}|^2$, exactly the squared norm of the $N\times1$ torus. Dividing by $|c_N|^2$ gives

$$
 \dim\ker(T_N-|c_N|^2 I)=\operatorname{rank}T_N
      =(\operatorname{rank}D)^{2(N-1)}\sum_i n_i^2 .
$$

Genuine length dependence therefore requires at least $4^{N-1}$ independent fixed matrices after dividing out the transfer rate. In the one-branch examples all this freedom is virtual.

## 9. Scope, sources and verification

[CPSV, Theorem 4.14, equations (87)–(89)](../../Papers/1606.00608/MPDO-22-12-17-2.tex#L970) supplies the vertical framework. [Bultinck et al., arXiv:1511.08090v2, equations (9)–(17)](https://arxiv.org/pdf/1511.08090v2) treat Hermitian projector MPOs with a compatible insertion and injective blocks, obtaining integer fusion in that setting. For a flat insert our vertical operator divided by $kp^L$ is idempotent, but need not be Hermitian and the multiplicity powers are initially length dependent. The trace-partner argument proves the required equalities of weights directly. These arguments do not assume pulling through, a zipper, or a unitary fusion category. Integer multiplicities alone do not establish those structures. [Cirac et al., arXiv:2011.12127v2, §II.E.4, Fig. 13](https://arxiv.org/pdf/2011.12127v2) discuss several distinct higher-dimensional refinements. The hypotheses here exclude a residual entangled physical state, overlapping disentanglers and changes of scale available only for entire plaquettes. There is no classification of general string nets or general gapped phases here, and no implication of chirality from variation with $L$.

The proposed contributions relative to these sources and the earlier TNLean results are the exact copy obstruction, its transfer and weight criteria, flat-insertion rigidity, the two projective PEPS constructions and the torus argument. The rank-law test, the input MPDO examples, their basic fusion formulas and the general vertical canonical-form theorem predate this note. This comparison is not an exhaustive priority claim.

### Lean entry points

The formal results use the existing QICLean pin. The nine new modules elaborate with the project options. A dependency check by `#print axioms` on the 76 public declarations cited in the new blueprint section found only `propext`, `Classical.choice` and `Quot.sound`. The following files are imported by the root module.

* [RadialPurity](../../TNLean/PEPS/Tensor/SquareLattice/RadialPurity.lean) proves `IsPEPSHorizontalBlocking.rowTransfer_two`, `IsPEPSBoundaryRFP.insert_eigen`, `insert_pure_of_fixed`, `insert_pure_of_simple` and `insert_square_of_normal_or_unit`.
* [VerticalInsertion](../../TNLean/MPS/MPDO/Fusion/VerticalInsertion.lean) and [InsertionPurity](../../TNLean/MPS/MPDO/Fusion/InsertionPurity.lean) prove the vertical power factor and the horizontal transfer identity, including `norm_weight_sq_of_insertion`.
* [PureInsertion](../../TNLean/MPS/MPDO/Fusion/PureInsertion.lean) proves `exists_trace_pair`, `fused_weights` and `unique_splitting`. [CopyFusion](../../TNLean/MPS/MPDO/Fusion/CopyFusion.lean) proves `copy_of_vertical_equality` and `coeff_copy_of_vertical_equality`. [FlatInsertion](../../TNLean/MPS/MPDO/Fusion/FlatInsertion.lean) proves `exists_return`, `weight_eq_of_flat` and `integer_rescale_of_flat_insertion`.
* [BoundaryFusion](../../TNLean/PEPS/Examples/BoundaryFusion.lean) combines the two theories in `insertion_of_consecutive`, `vertical_equality_of_consecutive`, `weighted_copy_of_fixed` and `integer_rescale_of_projective`.
* [ProjectiveDimer](../../TNLean/PEPS/Examples/ProjectiveDimer.lean) proves `IsPEPSBoundaryRFP.not_vacuumDimer` and, in namespace `TNLean.PEPS.ProjectiveDimer`, `boundaryRFP`, `radial`, `row_eigen`, `not_fixed`, `vertical_letter`, `canonical`, `coeff` and `blocked_rescaled_hankel`. Positivity follows from `localBoundaryMPOTensor_isMPDO`, nonvanishing from `boundaryRFP.mpo_localBoundaryMPOTensor_ne_zero site_ne` and the channels from `localBoundaryMPOTensor_isRFPViaTS boundaryRFP`.
* [RadialGram](../../TNLean/PEPS/Tensor/SquareLattice/RadialGram.lean) proves `RadialGram.exists_radial_unitary`, the general step from the two frame Gram identities and (10) to the common radial unitary, for every flag satisfying the displayed intertwining law.

The all-width virtual degeneracy statements, the padding dimension inequality, the optional redundant normalization, the physical torus and parent statements, and the group examples including the Bell dilation are analytic apart from the stated general step. The [independent SymPy check](check-radial-fusion.py) covers both local equations, two short rows, four heights, both insert norms in the redundant construction, ordered group counts and the two frame Gram tests. It uses exact arithmetic.

```sh
scripts/lake_build_locked.sh TNLean.PEPS.Examples.ProjectiveDimer TNLean.PEPS.Tensor.SquareLattice.RadialGram
scripts/lake_build_locked.sh
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
python3 docs/new-results/check-radial-fusion.py
```
