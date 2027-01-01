# How to shorten one circumference of a gapped square

A vertical strip can occupy almost the entire width of a rectangle
and still leave room to change how it is read on a square. The cut
used to read the strip may depend on the strip. The state realizing
all the comparisons has to be chosen once.

## The result

Fix an on-site dimension $q\ge1$, interaction range $R$, bound $J$
on the sum of incident term norms, spectral gap $\Delta>0$ and
constant $D>0$. There exist $a>0$ and $b_0$ with the following property.

Take a normalized unique ground vector $\Omega$ on a periodic
$n\times n$ square with those bounds and translation-invariant
density. For instance, the interaction may be the sum of all translates
of an arbitrary Hermitian $R\times R$ term of norm at most $J/R^2$.
Let $m,n$ be positive integers and let the integer $b$ satisfy
$$
 b\ge b_0,\qquad 64 b\le m\le n\le D b.
$$
There exists a **single pure state** $u$ on an $m\times n$ torus
of the original $q$-dimensional spins with both properties below.

1. Its density is exactly invariant under all translations.
2. In every cyclic strip of width $w$ with $w+8b\le m$, its marginal
   has full trace-norm distance at most $e^{-ab}$ from the corresponding
   marginal of $\Omega$. One may take all $n$ rows. The two starting
   columns and a common shift of row labels are arbitrary.

There is no divisibility condition. For example, fix $0<\alpha<1$,
take $\alpha n\le m\le n$ and choose $b=\lfloor\alpha n/128\rfloor$.
At large $n$ the hypotheses hold with $D=256/\alpha$, and the error
is exponentially small in $n$. The fraction of lost columns can
be decreased by taking a smaller fixed fraction for $b$.

This result concerns the comparison problem behind
[Cirac, Garre-Rubio and Pérez-García, §2.2, Question 9](https://arxiv.org/pdf/1903.09439#page=15).
It supplies the first reduction in the
[proposed two-direction comparison](https://github.com/LionSR/TNLean/pull/11733).
The square can be even or odd. The rectangle has no assumed
Hamiltonian or gap. In particular the theorem supplies no gap
for changing the other circumference, no identification with a
ground state on a smaller square and no PEPS bond bound.

## One gate for many cuts

We use the following elementary consequence of purification. If two
unit vectors have marginals at trace distance $\delta$ on a specified
set of sites, a unitary on the complement takes one vector within
$\sqrt\delta$ of the other. Throughout, distance means the full trace
norm. This is Uhlmann's theorem with the fidelity inequality.

Let $x,y$ be unit vectors on the same sites. Choose a gap $B$,
a disjoint collar $S$ and put $E=(B\cup S)^c$. Assume
$I_y(B:E)\le\mu$. Write $L$ for the exchange of $B$ between two
copies and $\Psi=y\otimes y$.

**Fix the gate.** The doubled $B$ marginal is unchanged by $L$,
as is the doubled $E$ marginal. The mutual information between
the two doubled regions equals $2 I_y(B:E)$ before and after
exchange. By Pinsker each joint marginal is within $2\sqrt\mu$
of their common product. A unitary $U$ on the two collars then
satisfies
$$
 \|U\Psi-L\Psi\|\le 2\mu^{1/4}.
$$
Fix $P=U^\dagger L$. It depends only on $y,B,S$.

**Choose the second gap later.** Suppose $D'$ is disjoint from
$B\cup S$ and the marginals of $x,y$ agree to error $\delta$
on $(B\cup D')^c$. After exchange the entire discrepancy between
$x\otimes y$ and $\Psi$ can be corrected up to $\sqrt\delta$
by a unitary $R'$ on $D'$ of the first copy and $B$ of the second.
Indeed, trace out these two sets after exchange. What remains is
the disputed marginal tensored with the same pure state $y$.
This gives
$$
 \|R'L\Psi-L(x\otimes y)\|\le\sqrt\delta.
$$
Since $R'$ and $U$ have disjoint supports, the two vectors
$$
 p=P(x\otimes y),\qquad r=R'\Psi
$$
satisfy $\|p-r\|\le\sqrt\delta+2\mu^{1/4}$. Their first-copy
marginals are **exactly** those of $x$ off $B\cup S$ and of $y$
off $D'$, respectively. For a test off $D'$ the trace error of
$p$ against $y$ is therefore at most $2(\sqrt\delta+2\mu^{1/4})$.

A permutation of first-copy sites fixing $B\cup S$ commutes
with $P$. This is what allows different comparisons to use
different placements of $x$ without changing $p$.

## Placing a strip

All intervals below are half open. Take $y=\Omega$ and
$$
 B=[-b,b),\qquad B\cup S=[-2b,2b)
$$
as full-height bands on the $n$-cycle. Insert the $n-m$ unused
columns at $c$ in the shorter cycle by sending
$$
 \iota_c(i)=
 \begin{cases}
 i & i<c,\\
 n-m+i & c\le i<m .
 \end{cases}
$$
All row labels stay fixed. Complete the map on the first $m$ columns
to a permutation $\tau_c$ of the square. Use the gate once with
$x=\tau_{2b}\Omega$ and take $\iota_{2b}$ on the first copy as
the physical embedding.

Let $2b\le c\le m-3b$. Changing charts by
$\tau_c\tau_{2b}^{-1}$ fixes $B\cup S$. Keep the two pieces
$$
 A=[b,c),\qquad C=[n-m+c+b,n-b).
$$
Together with $B$ these read every physical column outside
$[c,c+b)$. Each piece has the same marginal in $\tau_c\Omega$
as in $\Omega$. The first is fixed, and the second comes from
$[c+b,m-b)$ by translation. On both the original and rearranged
square the two pieces have mutual information at most
$\mu=C_0e^{-a_0 b}$. Indeed, $A$ lies in $[0,c+b)$ with clearance
$b$ and both possible partners are outside. The same estimate for
$B$ inside $B\cup S$ supplies the gate input. These are precisely
the macroscopic buffer estimates in
[How two windows certify a pure state](torus-information.md).

The two joint states on $A\cup C$ are each close to their common
product. Thus $\delta=2\sqrt{2\mu}$ suffices. With
$D'=(A\cup B\cup C)^c$ the construction gives one state with
trace error
$$
 \eta=2\big(\sqrt{2\sqrt{2\mu}}+2\mu^{1/4}\big)
$$
for every admissible cut.

For a width-$w$ strip starting at $s$ with $0\le s<m$, choose
$$
 c=
 \begin{cases}
 \max(2b,s+w) & s<3b,\\
 \max(2b,s+w-m) & s\ge3b .
 \end{cases}
$$
Here $w+8b\le m$. Either $s+w\le c$, or
$c+b\le s$ and $s+w\le m+c$. In either case the strip misses
$[c,c+b)$ and its offsets map to consecutive offsets on the
$n$-cycle, including across the origin. Translation invariance
of $\Omega$ gives any desired origin for the comparison.

**Check by hand.** For the geometry alone take $n=31$, $m=20$,
$b=2$, $w=4$. The choices illustrate all three cases.

| Start | Cut $c$ | Physical columns | Columns of the square |
|---|---|---|---|
| 1 | 5 | 1, 2, 3, 4 | 1, 2, 3, 4 |
| 9 | 4 | 9, 10, 11, 12 | 20, 21, 22, 23 |
| 18 | 4 | 18, 19, 0, 1 | 29, 30, 0, 1 |

For $c=5$ the pieces are $[2,5)$ and $[18,29)$. The latter
came from $[7,18)$. Both it and its preimage miss $[0,7)$.
The example illustrates placements only. The final large-buffer
purity criterion need not hold for these small numbers.

## Recovering purity and exact symmetry

Average the physical density over both translations. Each test
has the same error bound because its translate was already covered.
Purify the average using one auxiliary copy of the rectangle.

To discard that copy set $h=8b$. Every band excluding a gap of
width $h$ now fits the strip bound. The cut $c=m-3h$ provides
a comparison for the first half of the physical columns with
clearance at least $h$. The cut $c=2h$ does the same for the
other half. This uses $8h\le m$. If $P'$ is the purifier and
$X,Y$ are those halves, purity gives
$$
 2S(P')=I(X:P')+I(Y:P').
$$
Each term is at most
$$
 B_0=K e^{-d h}+12\sqrt{\eta/2}\,(1+n^2\log q)
$$
by the two-window comparison. For large $b$, $B_0<\log 2$.
The leading eigenvalue is at least $e^{-B_0}>1/2$, so its
eigenline is unique and its projector retains every symmetry.
Replacing the average by this projector costs at most $2B_0$
in trace norm. Since $n\le Db$, the combined error
$\eta+2B_0$ is exponentially small in $b$.

## Verified declarations

The namespace is `TNLean.PEPS.TorusSeams`. The
[entry point](../../TNLean/PEPS/Approximation/TorusSeams/Rectangle.lean)
imports the whole construction.

| Step | Lean declarations |
|---|---|
| Double the reference state and localize the exchange | `exchange_error`, `shoulder_unitary`, `moved_unitary` |
| Choose one gate and keep both exact descriptions | `uniform_gate`, `glue_pair`, `glue_charts` |
| Estimate the retained pieces | `square_bands`, `BandBound.arranged`, `retained_error` |
| Shorten the first cycle, with a register | `shorten`, `two_cuts` |
| Read a cyclic interval and average | `choose_cut`, `arc_align`, `StripCharts.strips`, `Strips.twirl` |
| Use two buffered comparisons and control the error | `Strips.charts`, `StripCharts.halves`, `extraction_cost` |
| Extract the physical state | `pure_rectangle`, `translated_rectangle` |
