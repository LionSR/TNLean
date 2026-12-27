# Five cuts give a cylinder theorem without any tensor ansatz

**Proposed structural result.** Let $P$ project onto a translation-invariant ground space of rank at most $q$ on a two-dimensional torus. Translation invariance here is only for the projector and only horizontally, in fixed unit cells. Suppose
$$
 PX(1-P)YP=0 \qquad \text{whenever the supports are farther than }r. \tag{1}
$$
This follows from the uniform zero-field gap and exact physical refinement in [the filtered-code note](filtered.md), even with ground-state degeneracy. No PEPS, charge, filters, commuting reference, cylinder extension hypothesis or entropic area-law axiom is required in this result.

For sufficiently many horizontal cells there is an orthonormal basis of the code with the following structure.

* In each basis vector, after grouping columns into strips of fixed sufficient width, the state is exactly a product of pure bonds between adjacent strips in suitable bases of their supports.
* Different basis vectors have orthogonal supports on every sufficiently thick strip. The orthogonal projectors onto the supports of the reduced code on neighboring pairs of these strips commute. Their common range on the ring is exactly the original code.
* On proper runs of these grouped strips, with at least one full strip outside, the maximally mixed code state obeys the quantum Markov equality across any nonempty middle run.

The strip bases can act on the **whole circumference**. These assertions do not provide two-dimensional local commuting terms. That distinction is the obstruction to turning this result alone into a general chirality theorem.

## Proof

Use $M$ elementary strips of width greater than $r$ with $M\ge 4(q^2+3)$. For clarity take compatible sizes and translation by one such strip. Later merge consecutive elementary strips in groups of at least $q^2+3$. All arguments are finite-dimensional and the dimension of a strip is unrestricted.

**1. Local measurements on the code are classical.** Write $\widehat X=PXP|_{\operatorname{im}P}$ and let $U$ implement one-strip translation on the code. For any $X,Y$ supported on at most two consecutive strips each, the sequence
$$
    [\widehat X,U^k\widehat Y U^{-k}]
$$
vanishes on at least $q^2$ consecutive translations. Indeed the supports are separated there, so (1) allows inserting $P$ between the two operators in either order. The sequence satisfies the characteristic recurrence of the invertible operator $\operatorname{Ad}_U$ on the code matrix algebra, whose dimension is at most $q^2$. The recurrence runs both ways, so it vanishes everywhere. All these compressions, adjoints included, admit a common orthonormal eigenbasis.

Fix a unit eigenvector $v$. If $X$ is on one or two consecutive strips and $Y$ is any distant operator, (1) gives
$$
  \langle XY\rangle_v = \langle v|\widehat X\widehat Y|v\rangle
       =\langle X\rangle_v\langle Y\rangle_v .
$$
Thus the associated two regions are in a product state. One region may be arbitrarily large.

**2. The five-cut argument.** Around the torus label four consecutive elementary strips $A,B,C,D$ and call the remainder $E$. In any of the four-part partitions used below the opposite pairs are products, since each pair contains a narrow member. Purity then equates the sums of opposite entropies. Write the entropy of a run simply as $S(AB)$, for example. The three partitions give
$$
\begin{aligned}
 A|B|C|DE &: & S(A)+S(C)&=S(B)+S(ABC),\\
 A|BC|D|E &: & S(A)+S(D)&=S(BC)+S(E),\\
 AB|C|D|E &: & S(AB)+S(D)&=S(C)+S(E).
\end{aligned}
$$
Subtract the last two equations and substitute the first. This yields
$$
  S(AB)+S(BC)=S(A)+S(C)=S(B)+S(ABC). \tag{2}
$$
In particular $I(A:C|B)=0$ and $I(A:B)+I(B:C)=2S(B)$. Four equal parts alone would not have supplied both equalities.

**3. The bonds are pure.** Use the [Hayden–Jozsa–Petz–Winter structure theorem](https://arxiv.org/abs/quant-ph/0304007) for equality in strong subadditivity. On the support of $B$ it gives
$$
  B=\bigoplus_j L_j\otimes R_j,\qquad
  \rho_{ABC}=\bigoplus_j p_j\,\rho_{A L_j}\otimes\rho_{R_j C}.
$$
With $J$ the classical block label,
$$
  I(A:B)= I(A:J)+\sum_j p_j I(A:L_j)_j
       \le H(p)+2\sum_j p_j S(L_j)_j
$$
and similarly on the right. Their upper bounds sum to $2S(B)$, so both inequalities saturate. In particular $I(A:J)=I(C:J)=H(p)$. Since $A$ and $C$ are independent even without conditioning, $J$ must be deterministic. One direct verification is the information identity $I(A:C)=I(A:J)+I(C:J)-I(AC:J)+I(A:C|J)$ in the extension retaining $J$. Its right side is at least $H(p)$.

Consequently $B=L_B\otimes R_B$ on its support, with $\rho_{ABC}=\rho_{A L_B}\otimes\rho_{R_B C}$. Do this at every strip. The factorizations at $A$ and $B$ together give
$$
  \rho_{AB}=\rho_{L_A}\otimes\rho_{R_A L_B}\otimes\rho_{R_B}.
$$
For instance, first factor off $L_A$, then take the partial trace over $L_A$ of the other factorization to split off $R_B$. Equality at the two sites requires $I(R_A:L_B)=2S(R_A)=2S(L_B)$, hence the shared bond has zero entropy. Each pure marginal factors from its complement. Iterating gives the global pure bond product.

**4. The labels can be read within bounded width.** Two different basis vectors must differ on some pair marginal. Otherwise every pair support of the first also contains the second. In the first vector's strip coordinates those supports enforce all individual pure bonds and leave only its line. For a distinguishing pair operator $X$ the sequence of differences of its translated diagonal entries on the two vectors again satisfies the same invertible recurrence. Every $q^2$ consecutive translations contain a distinguishing one. Thus in any $q^2+3$ consecutive strips one can locate such a pair with a full elementary strip of buffer on each side.

For every operator $Y$ in the complement of this wider strip, (1) gives $[\widehat X,\widehat Y]=0$. Since $\widehat X$ is diagonal with distinct values on the chosen two vectors, the off-diagonal matrix element of $Y$ between them is zero. This says the partial trace of their cross operator over the wider strip vanishes. In coefficient-matrix notation it is orthogonality of all vectors obtained on that strip by partial inner products against the complement. Their reduced supports are orthogonal.

Group into wider strips. Internal bonds are now fixed vectors within a group. The code support on each group is an orthogonal direct sum of the sector supports. Each two-group projector imposes equality of neighboring labels and the corresponding pure bond. Two such projectors commute, since terms with different labels on their overlap multiply to zero, and within a label the two constraints act on different tensor factors. Around the ring only a constant sector label survives, with all bonds fixed. Finally on proper consecutive runs the entropy of the code mixture is the entropy of the common sector label plus the average of the two outer bond entropies. These terms cancel in the conditional mutual information. This proves all assertions.

## Use and limits

The [filtered-code proof](filtered.md) uses an adaptive cover without translation invariance. The present translation-invariant version gives a single pure bond decomposition in each sector on a regular grid, which is stronger than commutation on a chosen cover. The remaining requirement for the path is to produce the strip supports as exact kernels of uniformly controlled microscopic terms throughout the interpolation. Orthogonalization of a strip as one giant site supplies no such control. Thin noncontractible strips cannot be substituted for an overlapping pair of contractible disks in the entanglement-bootstrap theorem.

The decomposition for one-dimensional commuting Hamiltonians and the MPS fixed-point normal form are established results of [Beigi](https://arxiv.org/abs/1105.1019) and [Cirac et al.](https://arxiv.org/abs/1606.00608). Here the input is an arbitrary spin code satisfying (1). The translation recurrence and extra cut derive the sector and entropy structure directly, with no bound on a one-dimensional bond dimension as the circumference grows.
