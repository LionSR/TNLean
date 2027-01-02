# A small physical record for local PEPS approximation

Suppose one wants to retain the mean local density matrix of a very large
quantum state. Measure all spins outside a square. A typical outcome might
change the mean. Instead keep **a bounded number of outcomes**, with new
weights, and write their labels on the last row of a slightly larger
square. The resulting pure ket has exactly the original mean. This works
even for a macroscopic superposition.

This observation separates two costs in
[Cirac, Garre-Rubio and Pérez-García, Question 9](https://arxiv.org/pdf/1903.09439#page=15).
The record cost depends only on the test. The cost of representing the
retained kets can be controlled for **finite-range** interactions by the
[open-square theorem](../../TNLean/PEPS/Approximation/RangePolynomialPEPSClosedConstant.lean).
The fold and the comparison to an even sample follow the strategy of
[Titov, PC-12187](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md).
Recording the ensemble removes the fluctuation estimate from the projection
step. The [periodic assembly](periodic-patch.md) uses two cyclic counters.

## Three statements with different quantifiers

Let $q\ge2$. Specify a finite labelled test $R$ in an $r\times r$ window,
$r\ge1$. Write $\rho_L$ for its marginal on a side-$L$ torus. A tensor
*realizes* $\sigma$ when its periodic contractions are eventually nonzero
and their normalized pure kets have limiting marginal $\sigma$, even if the
test is translated differently at every size. Every output below is one
tensor, repeated at **all** sites, with physical dimension $q$.

1. **A cluster point.** For any sequence of pure samples with a common
   marginal across translates at each sufficiently large size, choose a
   cluster point $\rho$ of $\rho_L$. Given $\epsilon>0$, a tensor of bond
   $$
   (m+r+3)^2 q^{\lfloor m^2/2\rfloor},\qquad
   m=\max\{r+1,2|R|+2,\lceil (16r+24)/\epsilon\rceil\}
   $$
   realizes some $\sigma$ with $\|\sigma-\rho\|_1\le\epsilon$.
   If the samples have a full local limit over moving translates, the
   same bound gives an actual limit of trace distances to the samples,
   at most $\epsilon$. In this last assertion even exact translation
   symmetry at finite sizes is unnecessary.
2. **One even sample.** Fix a Hermitian term on a $k\times k$ square,
   $k\ge1$, of operator norm at most $J>0$. Sum its translates at side
   $2m\ge k$. Suppose this Hamiltonian has a unique ground line and gap
   at least $\Delta>0$. For $m>r$ and $q^m\ge s=2q^{2|R|}+1$, a tensor
   realizes $\sigma_m$ with
   $$
   \|\sigma_m-\rho_{2m}\|_1\le(8r+14)/m,\qquad
   D=(m+r+3)^2 s(\lfloor C m^c\rfloor+1)\le16s(C+1)m^{c+2}.
   $$
   The constants $C,c>0$ are those of the finite-range open theorem at
   $(q^4,4k,4k^2J,\Delta)$. The side $2m$ supplies the sample. The tensor
   is then used at every sufficiently large side $L$, odd or even.
3. **A full limit with a rate on even samples.** Suppose the interaction
   in part 2 has the stated line and gap at every sufficiently large size.
   Assume $\rho_L\to\rho$ and $\|\rho_{2m}-\rho\|_1\le B/m^\alpha$
   eventually, for $B\ge0,\alpha>0$. For each $0<\epsilon\le1$, one
   tensor of bond $O(\epsilon^{-(c+2)/\min(\alpha,1)})$ achieves a limit
   of trace distances to the finite targets at most $\epsilon$.
   The implicit constant can depend on the test, interaction, gap,
   thresholds and rate.

No estimate on how quickly different tori approach one another is proved
here. The last two assumptions in part 3 remain separate. Part 1 may
choose different tensors for different cluster points.

## Why the record is enough

Take the first $(m-1)\times(m-1)$ square $B$ of the sample. There are
$h=(m-r)^2>0$ placements of the bounding window in $B$. For any ket $v$
on $B$, define $F(v)$ as the mean of its **unnormalized** marginals on
those placements. Its trace is $\|v\|^2$.

For every computational basis word $z$ outside $B$, let $v_z$ be the
corresponding column of the sample ket. The partial trace gives
$\sum_z F(v_z)$ equal to the initial mean. This includes zero columns.
The matrices belong to a real vector space of dimension $2q^{2|R|}$.
Apply Carathéodory's theorem to their uniform average, then multiply back
by the number of words. Thus
$$
 \sum_z F(v_z)=\sum_{i=1}^{t}F(c_i v_{z_i}),\qquad t\le s .
$$
Here $c_i$ is the square root of the rescaled weight. No division by an
outcome probability occurs.

Use distinct basis words $u_i$ on the unused sites of the side-$m$ patch.
The last row alone has capacity $q^m$. Form the ket
$$
 \phi=\sum_i c_i v_{z_i}\otimes |u_i\rangle .
$$
Tracing out the words kills every cross term. This gives the desired
mean exactly, and taking the trace shows $\|\phi\|=1$. No individual
placement has to be typical.

### A hand check with nine positions

Take $m=4$, qubits and a one-site test. On the inner nine sites leave
eight zeros and denote the central qubit by $X$. With one discarded qubit
$Z$ use
$$
 \frac{2|+\rangle_X|0\rangle_Z+|-\rangle_X|1\rangle_Z}{\sqrt5}.
$$
Put the other 54 discarded spins of an $8\times8$ sample in $|+\rangle$.
This example checks projection alone. It imposes no Hamiltonian or
symmetry condition. The $2^{55}$ product outcomes give two different
normalized columns in proportions $4:1$. Keeping a single outcome gives
off-diagonal entry $\pm1/18$ in the nine-position mean. Recording the two
outcomes on one rim qubit gives
$$
 \frac{8|0\rangle\langle0|+
        (4|+\rangle\langle+|+|-\rangle\langle-|)/5}{9}
 =\begin{pmatrix}17/18&1/30\\1/30&1/18\end{pmatrix}.
$$
Omitting the record would give the central ket proportional to
$3|0\rangle+|1\rangle$, with probability $9/10$ of zero instead of $1/2$.
The [exact check](check-projected-torus.py) traces the sparse ket and
checks the fold on 10,368 translated supports.

## The two ways to represent the patch

For part 1, choose an arbitrarily large sample accurate to $\epsilon/2$
at every translate. The exact open snake of the **small** ket $\phi$
has bond at most $q^{\lfloor m^2/2\rfloor}$. The sample size drops out.

For part 2, fold each coordinate by $j\mapsto\min(j,2m-1-j)$. Each
open site holds four spins. A torus step becomes an open step or no
step, including at the seam. Each translated support lies within distance
$2k$ of its folded anchor, so has diameter at most $4k$. Fix any point
of a folded support. A term producing it can be recovered from a choice
of one of the four preimages and one of $k^2$ offsets. Hence collecting
terms with identical supports costs at most $4k^2J$. The regrouping is
a basis permutation. It preserves the ground line and gap exactly.
Translation symmetry of the original marginal follows from invariance
of the line and allows a phase on the ket.

Use the open-square approximation with vector error $1/m$ after
normalization and phase adjustment. Each marginal changes by at most
$2/m$ in full trace norm. Now project all but $B$ on the first sheet.
At every open site the measured letters fix three or four of the old
physical arguments. Thus each retained outcome uses the same virtual
legs as the folded PEPS. Impose its word on the rim and take the PEPS
direct sum, placing the scalar coefficient at one root. This multiplies
the open bond by at most $s$. The intermediate grouping into $q^4$
has disappeared.

In both cases apply the periodic assembly with period $b=m+r+2$.
The two counters cost $(b+1)^2$ on a bond. At least $(m-r)^2$ of the
$b^2$ limiting phases give the prescribed interior mean. Every remaining
phase costs at most two in full trace norm, so the extra cost is at most
$2(1-(m-r)^2/b^2)\le(8r+12)/m$. This proves parts 1 and 2. In part 3,
take $m$ of order $\epsilon^{-1/\min(\alpha,1)}$ to make the sum of
the finite comparison and the even-sample error at most $\epsilon$.
Continuity of the trace norm gives the asserted limit.

## Proof map

All names are in [TNLean.PEPS.Approximation.Projection](../../TNLean/PEPS/Approximation/Projection).
Import `Projection.Cluster` and `Projection.Polynomial` under
`TNLean.PEPS.Approximation`.

| Step | Lean declarations |
| --- | --- |
| Project and compress | `marginal_trans`, `compress_sum`, `short_list` |
| Remove cross terms | `tagged_marginal`, `norm_eq_of_marginal_sum` |
| Realize the record | `exists_mean_ket`, `slice_tagged`, `exists_mean_patch` |
| Fold the interaction | `Fold.owner_offset`, `Fold.anchors_le`, `Fold.reindex_supported`, `Ground.fold` |
| Read the first sheet | `Fold.localRead`, `project_first_sheet`, `rim_error`, `transfer` |
| Part 1 | `from_sample`, `universal`, `of_cluster`, `of_limit`, `GappedFamily.cluster` |
| Part 2 | `Ground.finite_comparison`, `bond_le` |
| Part 3 | `GappedFamily.even_comparison`, `polynomial_scale`, `GappedFamily.polynomial` |
