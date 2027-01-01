# How many squares fit on one pure rectangle?

Take a square torus in a unique gapped ground state. Cut it vertically
and place independent copies side by side. A window across a join can
see that its two sides are independent. Can a single pure state repair
every join at once, while retaining translation symmetry?

**Yes, for up to exponentially many copies.** This is the reverse
direction of [shortening one circumference](torus-seams.md).
It concerns finite samples in [Question 9 of Cirac, Garre-Rubio and
Pérez-García](https://arxiv.org/pdf/1903.09439#page=15). The other
circumference stays fixed. Comparing different square ground states
and bounding the bond dimension of one tensor require further arguments.

## The statement

Fix a local dimension $q\ge1$, interaction range $R$, bound $J\ge0$
on the sum of incident term norms per site, gap $\Delta>0$ and a
constant $D>0$. There are $a>0$ and $b_0$ such that whenever

$$
 b\ge b_0,\qquad 20b\le n\le Db,\qquad 1\le k\le e^{ab},
$$

the following holds. Let $\Omega$ be a normalized unique ground state
on the $n\times n$ torus with these local bounds and gap at least
$\Delta$, and suppose its density is translation invariant. There
exists **one** normalized pure state $u$ on the original $q$-level
spins of the $kn\times n$ torus with translation-invariant density.
For every cyclic strip of width $w+8b\le n$, every subset of that
strip and every corresponding placement in the square, the reduced
densities of $u$ and $\Omega$ differ by at most $e^{-ab}$ in full
trace norm. Corresponding sites have the same column offset from
the strip start and may have a common row shift.

Only the square needs a Hamiltonian. For a sum of translates of a
single local term, uniqueness gives the required symmetry of the
density. The vector itself may carry a translation phase.

## First fix the state, then choose the cut

Number the copies by $j$ modulo $k$. Write a physical column as
$jn+s$ with $0\le s<n$. For $2b\le c\le n-3b$, match this column
to residue $s$ of copy

$$
 v_c(j,s)=
 \begin{cases}
 j & s<c,\\
 j+1 & s\ge c .
 \end{cases}
$$

A cut is allowed for any test missing residues $[c,c+b)$. The
construction uses $v_{2b}$ as the physical labelling, then changes
the comparison to $v_c$ separately for each test. Here is why a
single state suffices.

1. Let $y=\Omega^{\otimes k}$. The repeated first gap consists of
   residues $[-b,b)$, and its collar extends this to $[-2b,2b)$.
   All $v_c$ agree there. The two retained arms are $[b,c)$ and
   $[c+b,n-b)$ in every copy.
2. Each arm has exactly the same marginal in $y$ and $v_c y$,
   since on one arm the copy labels stay fixed and on the other
   they cycle uniformly. The combined mutual information between
   the two arms in either state is at most $k\mu$, where
   $\mu=C_0e^{-rb}$ is the [square band estimate](torus-information.md).
   Indeed both sets are preserved, and entropy adds over copies.
   The same bound holds between the first gap and the exterior
   of its collar in $y$. Pinsker's inequality through the common
   product marginal bounds the joint trace error by $2\sqrt{2k\mu}$.
3. The [two-copy gluing argument](torus-seams.md) swaps the first
   gap with a second copy of $y$ and corrects the swap on its
   collar. The correction depends only on $y$ and this first gap
   and collar. The cost in vector norm is at most
   $\sqrt{2\sqrt{2k\mu}}+2(k\mu)^{1/4}$ by Uhlmann's theorem
   for the two arms and for the swap. Since the change of labels
   fixes the gap and collar, the same correction works for all
   $c$. The physical marginal thus has full trace error at most
   twice this cost on each allowed test. Write this bound as
   $\varepsilon$.

For an arc starting at residue $s$, use $c=\max(2b,s+w)$ when
$s<3b$ and $c=\max(2b,s+w-n)$ otherwise. In the first case the
whole arc lies below the cut. In the second, its high columns
in block $j$ move to $j+1$ and any wrapped low columns already
belong to $j+1$. The test avoids the gap and lands in **one**
copy. Translation invariance of $\Omega$ permits every placement.
Averaging the physical density over both translations retains the
bound by convexity.

### Check a wrap by hand

Let $n=20$, $b=1$, $k=3$ and start an eight-column test at $57$
on the 60-cycle. Then $s=17$ and $c=\max(2,17+8-20)=5$.

| Physical columns | Block | Residues | Comparison copy |
| --- | --- | --- | --- |
| $57,58,59$ | $2$ | $17,18,19$ | $2+1=0\bmod 3$ |
| $0,1,2,3,4$ | $0$ | $0,1,2,3,4$ | $0$ |

The missing residue $5$ works in every block. The example checks
the geometry alone. The exponential estimate has a separate
large-$b$ threshold.

## Removing the extra spins

Purify the averaged density with register $P$. Split each block into
halves $X_i,Y_i$ of widths $\lfloor n/2\rfloor,\lceil n/2\rceil$.
Extend either half by $b$ columns at each end. This still has width
at most $n-8b$, and misses every other member of its own family.
For the example above the buffers are $[-1,11)$ and $[9,21)$
relative to each block start. They can overlap the opposite family.

In any order of the blocks, the [buffered transfer estimate](torus-information.md)
bounds $I(X_i:P X_{<i})$ by

$$
 B=C e^{-db}+12\sqrt{\varepsilon/2}\,(1+n^2\log q).
$$

The dimensional factor refers to one square even for exponentially
many blocks. The chain rule and nonnegativity of mutual information
now give $I(\bigcup_i X_i:P)\le kB$, and the same for $Y$. The
two left sides sum to $2S(P)$ by purity. Thus $S(P)\le kB$.

Take $a\le r/2$ so that $k\mu\le C_0e^{-rb/2}$. With this uniform
replacement inside $\varepsilon$, the sum $\varepsilon+2B$ is at
most $e^{-d'b}$ for some $d'>0$ and all sufficiently large $b$.
Take $a\le d'/2$ as well. Then
$\varepsilon+2kB\le k e^{-d'b}\le e^{-ab}$.
In particular $S(P)<\log 2$. The largest eigenvalue of the
physical state exceeds $1/2$ and its eigenline is unique, hence
translation invariant as a projector. Replacing the state by that
projector costs at most $2S(P)$ in full trace norm, which was
already included in the estimate.

## Proof map

All declarations below are in `TNLean.PEPS.TorusExtension`.

| Mathematical step | Checked declarations |
| --- | --- |
| Independent copies and one-copy readout | [`copies_information`](../../TNLean/PEPS/Approximation/TorusExtension/Information.lean), [`slot_matches`](../../TNLean/PEPS/Approximation/TorusExtension/Action.lean) |
| A single gluing for every allowed cut | [`Joined` and `join_copies`](../../TNLean/PEPS/Approximation/TorusExtension/Joined.lean) |
| Cyclic labelling and averaging | [`single_copy`](../../TNLean/PEPS/Approximation/TorusExtension/Interval.lean), [`Joined.strips` and `extend`](../../TNLean/PEPS/Approximation/TorusExtension/LongStrips.lean) |
| Entropy cost of a purifier | [`family_entropy`](../../TNLean/PEPS/Approximation/TorusExtension/Family.lean), [`long_entropy`](../../TNLean/PEPS/Approximation/TorusExtension/Halves.lean) |
| Uniform rate and pure state | [`extension_cost`](../../TNLean/PEPS/Approximation/TorusExtension/Growth.lean), [`long_rectangle`](../../TNLean/PEPS/Approximation/TorusExtension/LongRectangle.lean) |
