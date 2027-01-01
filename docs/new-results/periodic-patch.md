# From an open patch to one tensor on every large square torus

Take a normalized pure PEPS on an open $m\times m$ square, with
$q\ge2$ letters and maximum bond at most $D\ge1$. Fix a window width
$1\le r\le m$. Write $b=m+r+2$. We construct a single four-leg tensor
of bond
$$
                       (b+1)^2D.
$$
Its periodic contraction is a nonzero ket on the original physical
spins for all sufficiently large sides $L$. The contraction at each
size is normalized by a single scalar.

Choose any labelled subset $R$ of the window. Write $\bar\rho$ for
the mean of the patch marginals over the $(m-r+1)^2$ positions of the
whole window inside the patch. The normalized torus marginal $\sigma_L$
at **any** translate has a limit $\sigma$. For every density matrix $\rho$,
$$
 \|\sigma-\rho\|_1\le \|\bar\rho-\rho\|_1+\frac{8r+4}{m}.
 \tag{1}
$$
For $L\ge b^2$ and $L>(b+1)|R|$,
$$
 \|\sigma_L-\sigma\|_1\le
 4\left(\frac bL+(b+1)^{-L}\right).
 \tag{2}
$$
All distances use the full trace norm. The tensor can be chosen
before $R$. In (1) the mean is taken **inside** the norm. A patch
with poor individual translates can still work.

[Question 9 of Cirac, Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15)
asks for one tensor at fixed accuracy, and separately about polynomial
bond cost. The two cyclic counters and the physical flags follow
[Titov, §4](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md).
Here a guard interval makes the window depend on just two readings,
including across irregular seams. The choice of penalty yields the
explicit finite-size estimate (2).

## Where the purity comes from

A clock on a coordinate cycle runs through $0,\ldots,b-1$, then
returns to zero or first visits $b$. If $L=kb+s$ with $0\le s<b$
and $L\ge b^2$, insert one extra step in $s$ of the $k$ intervals.
The first $r$ phases are guards. Mark phase $r$ and leave phase
$r+1$ blank. Phases $r+2,\ldots,b-1$ are the patch coordinates.

Use one horizontal clock $c$ and one vertical clock $d$. Put the
open state on every product of patch intervals. Elsewhere fix the
letter to $1$ if $d(y)=r$ and $c(x)\ne r$, to $0$ otherwise. In
particular a marked column always carries zero. This gives a unit
vector $u_{c,d}$.

At a site, the top and right outgoing bonds carry the same pair of
readings. Require the horizontal reading to agree with the one below
and be a successor of the one on the left. Exchange the two directions
for the vertical reading. Thus every valid assignment is exactly one
pair of cyclic words. There is no distinguished origin.

Each bond also carries a data index of size $D$. At patch coordinates
use the corresponding open tensor, zero on out-of-range edge labels.
Supply a default index on missing incoming edges and force a unique
default on missing outgoing edges. Off the patch fix both outgoing
data labels. The data sums separate by patch, with no multiplicity
from unused labels. Multiply by $(b+1)^{-1}$ per extra reading at
each site. If $e(c)$ counts extra lines, the resulting pure vector is
$$
             \sum_{c,d}(b+1)^{-L(e(c)+e(d))}u_{c,d}.
$$

Two distinct words differ in their sets of marked coordinates.
Indeed, the zero set is obtained by shifting that set back by $r$,
and determines every phase. If the horizontal words differ, choose a
column marked only in the first and a row marked in the second.
The two letters there are $0,1$. If only the vertical words differ,
choose a row marked only in the first and a common phase-$r+1$ column.
The letters there are $1,0$. Each regular phase occurs at least
$L/(b+1)$ times, so in either case a witness can be chosen outside
the test. This argument also works for the empty test. The branches
are orthogonal, and every mixed term vanishes under the partial trace.
The marginal therefore has independent clock probabilities proportional
to $(b+1)^{-2Le(c)}$ on each axis.

## Why all sizes have the same limit

Let $p$ be the probability to read the extra phase at one anchor.
Rotation of a word preserves its weight. Thus $p=\mathbb E[e(c)]/L$,
and every regular reading has probability $(1-p)/b$. The minimum
possible extra count is $s=L\bmod b$. Relative to one minimum word,
all nonminimum words together have weight at most
$(b+1)^L(b+1)^{-2L}$. Hence $p\le b/L+(b+1)^{-L}$.

At offset $0\le t<r$ a reading $j$ with $r\le j<b$ is visible exactly
when the initial reading plus $t$ equals $j$ as integers. After a
reset one cannot reach $j$ so quickly. Thus any visible patch sites
lie in the same copy and the other visible letters are known from
the two initial readings. Even a test straddling a seam has a fixed
matrix for each pair of readings. Each pair is realized, for example
at side $b^2+1$. Replacing one reading law by the uniform regular law
changes the average by at most $2p$ in trace norm. This proves (2).

The uniform average has $(m-r+1)^2$ phases with a complete window
inside a patch. Its restriction to those phases gives exactly
$\bar\rho$. The other phases cost at most
$2(1-(m-r+1)^2/b^2)\le(8r+4)/m$, proving (1).

## What this gives for a target sequence

Suppose unit pure targets have the same limiting marginal $\rho$
along every sequence of translated anchors. For translation-invariant
density matrices, convergence at one anchor suffices. Choose one large
sample of side $m$ accurate to $\epsilon/2$ at every anchor, with
$(8r+4)/m\le\epsilon/2$. Such uniform accuracy follows by choosing
a violating anchor at every bad size. Cut the coordinate cycles of
the sample at zero and keep the entire vector. Its exact open snake
PEPS has bond at most $q^{\lfloor m^2/2\rfloor}$. Equation (1) now
gives a **single** repeated tensor whose distance to the actual moving
targets has a limit at most $\epsilon$. For $q=1$ take the scalar
tensor $1$.

This proves existence under the local-limit hypothesis even without a
gap. The sample size can depend arbitrarily on the accuracy. Polynomial
cost would follow from patches with $m,D$ polynomial in $1/\epsilon$
and accurate mean interiors. Neither the existence of the full target
limit from an unperturbed gap nor those polynomial patch bounds are
asserted here.

## A two-spin check

Take $m=r=q=2$, one Bell pair $(|00\rangle+|11\rangle)/\sqrt2$
on each horizontal row. The open bond is $2$ and the periodic bond is
$98$. Test a horizontal pair. If each regular phase has mass $a$,
the probability of a marked row with neither column marked is
$a(1-2a)$. An entire Bell pair is seen with probability $2a^2$,
contributing $a^2$ to both the $11$ probability and the $00,11$
coherence. A single spin is $1$ with probability
$a(1-a)+2a^2$. At $a=1/6$ the limiting marginal in binary order is
$$
 \frac1{36}\begin{pmatrix}
 27&0&0&1\\0&2&0&0\\0&0&2&0\\1&0&0&5
 \end{pmatrix}.
$$
At $L=37$ one interval is long, giving $a=6/37$. At $L=42$
both uniform spacings are possible, and
$a=(1+7^{-504})/(6+7\cdot7^{-504})$.

Run `python3 docs/new-results/check-periodic-patch.py`. It builds
the coherent ket explicitly for sides 12, 13 and 14, and checks
the clock counts and exact two-spin matrices for sides 36 through 60.

## Proof map

The modules below are in
[Periodic](../../TNLean/PEPS/Approximation/Periodic/).
The [coherent-sum lemma](../../TNLean/PEPS/Approximation/Local/CoherentMarginals.lean)
also applies to other families of pure branches.

| Mathematical step | Module and declarations |
|---|---|
| Clock existence and suppression | `ClockExistence`, `Clock.exists_minimal` and `ClockPenalty`, `Clock.last_le` |
| Actual four-leg contraction | `RepeatedTensor`, `Rule.coefficient` and `NativePatch`, `OpenBonds.value` |
| Separation into patches | `PatchContraction`, `Patch.contraction` and `Patch.coefficient` |
| Physical witness and exact mixture | `Records`, `Grid.separated` and `Mixture`, `Patch.mixture` |
| Labelled window and all-size rate | `Window`, `Window.marginal_branch` and `FiniteError`, `Window.finite_error` |
| Mean interior bound | `InteriorBound`, `Window.limit_error` |
| One tensor for all subsets | `Synthesis`, `synthesize` and `synthesize_approximation` |
| Full-sequence comparison | `ConvergentTargets`, `exists_tensor_of_localLimit` and `OneLetter`, `Entry.approximates_one_letter` |
