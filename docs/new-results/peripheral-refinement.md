# Two steps to the peripheral dynamics of a quantum channel

How small can the local Hilbert space of a fine lattice be if blocking must
reproduce the prescribed coarse dynamics exactly? On a ring the answer can
be much smaller than the cost of reproducing the whole transfer map. An
input that is never reached again can carry many independent Kraus
operators while contributing nothing to any cyclic trace.

## Results

Let $F$ be a channel on $M_D(\mathbb C)$, with $D\ge1$. Write $X_F$ for the
span of its eigenmatrices with eigenvalues of modulus one, $P_F$ for the
spectral projection onto this span, $E_n=F^n P_F$ and $\chi$ for Choi rank,
the minimum number of Kraus operators. Products of maps mean composition.
The projection is a channel, obtained as a subsequential limit of powers,
and commutes with $F$. Put

$$
a_D=\max\{D,2D-2\},\qquad b_D=\max\{a_D,\lfloor D^2/4\rfloor\}.
$$

**Fixed transfer map.** There is one channel $G$ on $M_D$ satisfying

$$
G|_{X_F}=F|_{X_F},\qquad G^n=E_n\quad(n\ge2),\qquad
\chi(G)\le\min\{b_D,\min_{n\ge1}\chi(E_n)\}.
\tag{1}
$$

If $X_F$ contains an invertible matrix, $\chi(G)\le a_D$. Thus a tensor
with the same virtual space and a single fine physical alphabet works for
all these scales. The restriction $n\ge2$ matters. For the uniform reset
$F(Y)=\operatorname{tr}(Y)I/D$, $\chi(E_1)=D^2$, while the optimal
simultaneous realization uses exactly $D$ letters.

**Divisible targets.** Suppose $E=F^p$, $p\ge1$, and
$\operatorname{ran} E\subseteq X_E$. Then $E$ has a channel root of
rank at most $\chi(E)$, agreeing with $F$ on $X_F$. For $p\ge2$ the
root can also satisfy the bounds in (1). For each $D\ge7$ and **each**
$p\ge2$ the worst minimum rank on these targets is exactly
$\lfloor D^2/4\rfloor$. The same uniform optimum holds for (1).
The lower bound uses idempotents with transient inputs and holds even
for roots assumed only completely positive.

**Periodic states.** For all $F$, including those with transient inputs,
there are $h\le D$, $r\le a_D$ and one left-canonical tensor
$A=(A_a)_{a=1}^r$ on bond $h$. For every $n\ge2$ we have
$r\le\chi(E_n)\le r^n$. For every tensor $B$ on bond $D$ with transfer
map $E_n$ and $s\le r^n$ physical labels there is an isometry
$V:\mathbb C^s\to(\mathbb C^r)^{\otimes n}$ satisfying

$$
|V_{nN}(A)\rangle=V^{\otimes N}|V_N(B)\rangle\quad(N\ge1).
\tag{2}
$$

Here the amplitude of a word is the trace of the product of its matrices.
Every minimal $B$ qualifies. A coarse alphabet of size $D^2$ at $n=2$
forces $r\ge D$ by the isometry alone, so the linear order is sharp.
For fixed channels with full recurrent support the uniform reset gives
the same linear lower bound.

These statements concern **projected** powers. A decaying mode of $F$ can
survive arbitrarily many finite steps, so in general $E_n\ne F^n$.
No estimate on convergence is assumed. A [finite-time extension](#keeping-decaying-modes)
handles logical transitions with local noisy resets. It gives a quadratic
to linear reduction even for primitive channels with a mode that
survives at every finite time.

## The recurrent part

Use the cycle decomposition of [Wolf and Pérez-García, Theorem 8](https://arxiv.org/pdf/1005.4545)
and the [asymptotic projection of Albert, Eq. (9)](https://arxiv.org/pdf/1803.00109).
After choosing eigenbases in the noisy factors, the recurrent subspace
has dimension $h=\sum_{i=1}^K m_i d_i$. Write $R$ for its orthogonal
projection, $Q=I-R$ and $t=D-h$. Let $S_{ia}$ embed the $d_i$-dimensional
logical space into the $a$th noisy coordinate of sector $i$.
These isometries have mutually orthogonal images. There are strictly
positive probabilities $w_{ia}$, a permutation $\pi$ and unitaries
$U_i:\mathbb C^{d_{\pi(i)}}\to\mathbb C^{d_i}$ with

$$
\begin{aligned}
\iota(X)&=\sum_{i,a}w_{ia}S_{ia}X_i S_{ia}^\dagger,\qquad
 X_F=\operatorname{ran}\iota,\\
 F\iota(X)&=\iota(\alpha X),\qquad
 (\alpha X)_i=U_i X_{\pi(i)}U_i^\dagger.
\end{aligned}
$$

Set $Y_{ia}=S_{ia}^\dagger Y S_{ia}$ and $L(Y)_i=\sum_aY_{ia}$. Then

$$
P_F(Y)=\iota(L(Y))+P_F(QYQ).
\tag{3}
$$

To see this, if a channel $P$ fixes both $\rho\ge0$ and $A\rho$,
write $B=P^*(A)$. Schwarz for $P^*$ gives
$\operatorname{tr}(B^\dagger B\rho)\le\operatorname{tr}(A^\dagger A\rho)$.
Both cross terms in $\operatorname{tr}((B-A)^\dagger(B-A)\rho)$ equal
$\operatorname{tr}(A^\dagger A\rho)$. Hence $(B-A)\rho=0$. Apply this
with $P=P_F$, $\rho=\iota(I)$ and $A=\sum_{ia}S_{ia}Z_iS_{ia}^\dagger$.
As $\rho$ is invertible on $R$, $P_F^*(A)R=A$. Testing against every $Z_i$
shows $P_F(RY)=\iota(L(Y))$. Taking adjoints removes the other cross term.

**Replace a reset with a measurement and a coherent preparation.**
Put $\zeta_i=\exp(2\pi\mathrm i/m_i)$ and

$$
V_{ia}=\sum_{b=0}^{m_i-1}\sqrt{w_{ib}}\,\zeta_i^{ab}S_{ib}.
$$

The $m_i$ isometries $V_{ia}$ all give the same noisy diagonal $w_i$.
Their uniform mixture prepares the full noisy state by Fourier
orthogonality. For each edge $j=\pi(i)\to i$ couple a uniform label $a$
to an input label $b$ of law $w_j$. A transport plan $q_{ab}$ with at most
$m_i+m_j-1$ nonzero entries suffices. For instance, fill one row or
column at each step. Use one Kraus matrix per occupied entry,

$$
\sqrt{q_{ab}/w_{jb}}\ V_{ia} U_i S_{jb}^\dagger .
\tag{4}
$$

The resulting operation $T$ reads only the blocks $Y_{jb}$. Its output
has the same diagonal blocks as $\iota(\alpha L(Y))$ by the column sums.
The row sums give $T\iota(X)=\iota(\alpha X)$. Thus the next application
cannot see the extra coherences left by (4).

Its cost is at most $\ell=2\sum_i m_i-K\le 2h-1$. On recurrent inputs
the exact cost of $E_n$ is $s_n=\sum_i m_i m_{\pi^n(i)}$. Indeed, in
(3) the Kraus operators on this corner are the weighted maps from each
input slice to each output slice along the path, with the corresponding
product of unitaries between them. Distinct pairs have disjoint matrix
blocks. For every $n$,

$$
s_n-\ell=\sum_i(m_i-1)(m_{\pi^n(i)}-1)\ge0.
\tag{5}
$$

For the uniform reset a permutation coupling in (4) gives just $D$
operators. A square root with $r$ operators supplies at most $r^2$
two-letter words. Since this reset has rank $D^2$, $r\ge D$.

## A real measurement for arbitrary resets

There is one case in which $\ell$ can exceed $a_D$. Equality
$\ell=2D-1$ forces $t=0$, $K=1$ and $d_1=1$. The projected dynamics
then simply sends $Y$ to $\operatorname{tr}(Y)\rho$ at every positive
time, for some density matrix $\rho$. We show that **any** such reset,
including a singular one, has a square root with at most $2D-2$ letters
when $D\ge2$. This last saving makes the uniform cost sharp at $D=7$.

In an eigenbasis $(e_i)$ of $\rho$ with eigenvalues $\lambda_i$, take
the first $D$ rows of a real Hadamard matrix of order $N$, the smallest
power of two at least $D$. Repeated tensor products of
$\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ suffice.
The columns $f_b$ give a measurement with effects
$f_b f_b^\dagger/N$ and $D\le N\le2D-2$. Each basis state makes this
measurement uniform. The same holds for the two states

$$
u_\pm=\sqrt{1-y/2}\ e_i\ \pm\mathrm i\sqrt{y/2}\ e_j,\qquad
0\le y\le 2,\quad i\ne j .
$$

Indeed every column has real entries of modulus one. The sum of the
two projectors is $(2-y)e_i e_i^\dagger+y e_j e_j^\dagger$.

**Packing the measurement outcomes.** Assign an ensemble of mass one
to each outcome so that the sum of the ensemble density matrices is
$N\rho$. Start with $n=D$ coordinates of mass $x_i=N\lambda_i$ and
$m=N$ outcomes. Maintain $\sum_i x_i=m\le2n-2$. While $m\ge n$, choose
distinct $i,j$ with $x_i+x_j\ge2$ and $x_j\le2$. If the largest mass is
at least two, take the largest and smallest. Otherwise take the two
largest, whose average is at least one. Assign $u_+$ and $u_-$ to two
outcomes with $y=x_j$. Remove coordinate $j$ and replace $x_i$ by
$x_i+x_j-2$. This removes two outcomes and one coordinate, preserving
the inequality. If $0<m<n$, fill the remaining outcomes with basis
states by a sparse coupling. This needs at most $m+n-1\le2n-2$ terms.
Adding back the pairs proves the budget $2D-2$. An empty remainder
requires no terms.

For every ensemble member $u$ of weight $w$ at outcome $b$ use the
Kraus operator $\sqrt{w/N}\,u f_b^\dagger$. The first step makes the
next measurement uniform for every input state, so the second prepares
$\rho$. This also fixes $\rho$ itself. For $D=7$, the eight outcomes
use two pairs followed by at most eight residual terms. The paired
construction draws on the two-coordinate mixing idea in
[frame synthesis](https://arxiv.org/abs/1204.3306), with the relative
phase chosen here to preserve measurement probabilities.


## A shared register for transient inputs

Write $J:\mathbb C^t\to\mathbb C^D$ for an isometry onto $Q$. The
transient part of the first projected step determines an instrument,

$$
E_1(JYJ^\dagger)=\iota((B_i(Y))_i),\qquad
 B_i(Y)=\sum_{k=1}^{c_i} C_{ik}Y C_{ik}^\dagger,\qquad c_i=\chi(B_i).
$$

Each $B_i$ is obtained by extracting one output slice and dividing by
its weight. The same is true at any later step, after following the
permutation to the new output sector and undoing its unitary transport.
Thus $c_i\le td_i$ and $c_i\le\chi(E_n\operatorname{Ad}_Q)$ for every
$n\ge1$, where $\operatorname{Ad}_A(Y)=AYA^\dagger$. One matrix filter
on either side of a map cannot increase its Kraus rank.

Pad every list by zeros to length $c=\max_i c_i$. On transient inputs
use just the $c$ matrices

$$
H_k=\sum_i V_{i0} C_{ik} J^\dagger .
$$

Sharing the index $k$ creates cross-sector coherences. Their diagonal
blocks vanish, so the next step discards them. Let $G_0$ have the
matrices in (4) and the $H_k$. All outputs lie on $R$, their measured
blocks agree with those of $E_1$, and $G_0$ agrees with $F$ on $X_F$.
Taking traces proves trace preservation. Applying $T$ once more gives
$G_0^2=E_2$, and agreement on $X_F$ gives $G_0^n=E_n$ for every $n\ge2$.

By (3) the Choi ranks on the two input corners add. Their vectorized
Kraus spans have disjoint input supports. Consequently

$$
\chi(G_0)\le\ell+c\le s_n+\chi(E_n\operatorname{Ad}_Q)=\chi(E_n)
\quad(n\ge1).
\tag{6}
$$

This proves (1) except possibly for the uniform bound. For $t=0$ use the
paired reset instead whenever $\ell>a_D$. It has rank at most $a_D<\ell$
and still satisfies (6). Thus $\chi(G_0\operatorname{Ad}_R)\le a_D$
in every case.

## How to save the last Kraus operator

Choose $i$ attaining $c$ and let $d=d_i$. Counting the other sectors
gives $\ell+2d\le2h+1$. For $t=1$ this gives
$\ell+d\le2h=2D-2$, and for $t=2$ we have $\ell+2d\le2D-3$.
If $t\ge3$ and $d\le h-1$, then

$$
\ell+td\le 2h+1+(t-2)(h-1)\le ht\le\lfloor D^2/4\rfloor.
$$

Only one logical sector filling the entire recurrent space can exceed
$b_D$. In the decomposition $\mathbb C^h\oplus\mathbb C^t$, this case has
a unitary $V$ and a channel $B:M_t\to M_h$ with

$$
G_0(Y)=
\begin{pmatrix}
 VY_{11}V^\dagger+B(Y_{22})&0\\0&0
\end{pmatrix}.
$$

If $\chi(B)<ht$ the cost is already at most $ht$. Otherwise let
$W=|0\rangle\langle1|$ on the transient space. Subtract a multiple of
$L=\operatorname{Ad}_{V^\dagger} B\operatorname{Ad}_W$ from $B$. Since
the Choi matrix $J_B$ is positive definite and $J_L\ne0$, the largest
admissible coefficient is

$$
a=\|J_B^{-1/2}J_L J_B^{-1/2}\|^{-1}.
$$

At this endpoint $C=B-aL$ is completely positive and $\chi(C)<ht$.
Put $Z=\sqrt a\,W$. Since $Z^2=0$,

$$
\operatorname{Ad}_V C+C\operatorname{Ad}_Z=\operatorname{Ad}_V B.
$$

Take $G$ with one matrix $V\oplus Z$ and the matrices of $C$ in the
upper-right corner. The displayed identity gives $G^2=G_0^2$. On
recurrent inputs $G$ agrees with $G_0$, so $G^3=G_0^3$. Hence
$\operatorname{tr}G(Y)=\operatorname{tr}G^3(Y)=\operatorname{tr}Y$.
The direct and delayed paths now cost $1+\chi(C)\le ht$. Use this
replacement only when $\chi(G_0)>b_D$, so (6) is retained.

## Why the quadratic cost is necessary

Let $h\ge t\ge1$ and $ht>1$. On the rectangular corner
$\mathbb C^t\to\mathbb C^h$ take the $ht$ mutually Hilbert–Schmidt
orthogonal isometries

$$
A_{ab}|j\rangle=e^{2\pi\mathrm i bj/t}|(a+j)\bmod h\rangle,\qquad
 0\le a<h,\quad 0\le b<t.
$$

Different shifts have disjoint entries and equal shifts give a geometric
sum. Omit $H=A_{00}$. With $R$ the projection onto the first $h$
coordinates, take $E$ with Kraus matrices $R$ and
$A_{ab}/\sqrt{ht-1}$ in the upper-right corner for $(a,b)\ne(0,0)$.
They satisfy the trace condition, have independent vectorizations and
send all inputs into a corner on which $E$ is the identity. Thus $E$ is
an idempotent of rank $ht$. In particular, $E$ itself is a root at every
positive order.

**Rigidity.** Write $S$ for the span of these matrices. It contains $R$,
satisfies $RX=X$, $XR\in\mathbb C R$ for $X\in S$, and $S^2=S$.
Use the bilinear trace pairing and put $N=H^\dagger$ in the lower-left
corner. Then $NR=N$, $NH=Q$ with $H$ in the upper-right corner, and

$$
\operatorname{tr}(NX)=0\ (X\in S),\qquad
 \operatorname{tr}(ZX)=0\ (X\in S)\ \Longrightarrow\ QZR\in\mathbb C N.
\tag{7}
$$

This is exactly the one missing basis direction. Let $\mathcal V^p=S$,
where powers of spaces denote spans of products. Since
$\mathcal V^k S=S\mathcal V^k$, every $W\in\mathcal V^k$ has $QWR=0$.

We prove $Q\mathcal V^k=0$ by descending from $k=p$ to $1$.
Given $Q\mathcal V^{k+1}=0$ and $W\in\mathcal V^k$, we have $QW^2=0$.
Choose $B\in\mathcal V^{p-k}$, $A\in\mathcal V^k$ with $BAR=R$.
Such products span $S$, their restrictions to $R$ are scalars, and one
nonzero scalar can be rescaled. For $X\in S$, $BXW\in S^2=S$.
Cyclicity of the trace and (7) yield

$$
QWNBR=\lambda N.
$$

If $\lambda=0$, multiply on the right by $ARH$ to get $QW=0$.
Otherwise multiply on the left by $QW$ and on the right by $H$.
Then $QWQ=QW$ and $QW^2=0$ give $0=\lambda QW$.

Now $S\mathcal V\subseteq\mathcal V$ since $R\mathcal V=\mathcal V$
and $SR=\mathbb C R$. Choose factors $X\in\mathcal V$,
$Y\in\mathcal V^{p-1}$ with $XYR=R$. Left multiplication by $Y$
embeds $\mathcal V$ in $S$, with left inverse multiplication by $X$.
Interchanging the two powers in the choice of factors gives an embedding
of $S$ in $\mathcal V$ since $\mathcal V S=S\mathcal V\subseteq\mathcal V$.
Hence $\dim\mathcal V=\dim S$. The Kraus span of any completely positive
$p$th root satisfies this product identity by Kraus freedom. Trace
preservation of the root is unnecessary.

Taking $t=\lfloor D/2\rfloor$ and $h=D-t$ gives the obstruction
$\lfloor D^2/4\rfloor$ for all $D\ge4$. It matches $b_D$ for $D\ge7$.
As $E^2=E$, its second projected power is $E$ as well. This proves both
optimality assertions. We do not determine all optima for $D<7$.

## Back to matrix product states

**Discarding transient inputs.** Work with $G_0$ before the possible
delayed path. Let $U:\mathbb C^h\to\mathbb C^D$ have $UU^\dagger=R$.
The channel $\bar G=\operatorname{Ad}_{U^\dagger}G_0\operatorname{Ad}_U$
has rank at most $a_D$ by the recurrent construction and at most $\chi(G_0)$ by compression.
Set $r=\min\{a_D,\chi(G_0)\}$ and pad a minimal family of $\bar G$ to
$r$ letters to obtain $A$. For $n\ge2$, (6) and word counting give

$$
r\le\chi(E_n)\le\min\{D^2,\chi(G_0)^n\}\le r^n.
$$

For any representation $B$ of $E_n$, positivity of the summands in
$Q E_n(I)Q=0$ implies $QB_j=0$ for every $j$. The compressed matrices
$U^\dagger B_j U$ represent $\bar G^n$ since $G_0$ already has supported
output. Their traces on all nonempty words agree with those of $B$
by inserting $UU^\dagger$ before each $B_j$. Kraus freedom gives the
isometry into the $r^n$ words of length $n$ whenever $s\le r^n$,
proving (2). In the extremal example every cyclic word containing a
rectangular shift has zero trace. The compressed channel is the identity.
In fact one tensor on bond $h=\lceil D/2\rceil$ with a single nonzero
matrix $I_h$, padded to any $r\ge1$, works for **every** representation
of the example and precisely the orders allowed by $s\le r^p$.
For minimal coarse representations the two exact costs at order $p$ are

$$
 \chi_{\mathrm{root}}=\lfloor D^2/4\rfloor,\qquad
 r_{\mathrm{ring}}=\left\lceil\lfloor D^2/4\rfloor^{1/p}\right\rceil .
$$

For instance $D=8$ requires $16$ Kraus matrices for every channel root.
The ring needs $4$ letters for $p=2$ and $2$ letters for $p=4$. The
separation relies on a redundant virtual description of these states.
It gives no quadratic lower bound for a minimal periodic MPS.

**Same physical alphabet.** If $E=F^p$ has peripheral range, each
peripheral eigenmatrix of $E$ belongs to $X_F$ by spectral mapping.
Equivalently, return times for $E$ give return times for $F$ by multiplying
by $p$. Hence $P_F E=E=E P_F$. For $p\ge2$, (1) now gives
$G^p=E$ and $\chi(G)\le\chi(E)$. For $p=1$ take $G=F$.

If $E$ is represented by a tensor $B$ with $s$ letters, pad the root
to $s$ letters. Its $p$-letter products and $B$ represent the **same**
map. Since $s\le s^p$, Kraus freedom gives the local isometry with the
same physical dimension at both scales. This proves the converse in
[de las Cuevas, Cirac, Schuch and Pérez-García](https://arxiv.org/pdf/1708.00029)
for peripheral range, without assumptions on the number of blocks.
The paper's source in this repository calls the result Theorem 4.1
([definitions](../../Papers/1708.00029/main.tex#L717),
[converse](../../Papers/1708.00029/main.tex#L812)). The arXiv PDF labels
it Theorem 17. For a sum of periodic blocks with weights of modulus one,
the existing forward implication gives equivalence on this class.

**Which orders work?** If $E^{q+1}=E$ for some $q\ge1$, all outputs
are peripheral and every $p$ coprime to $q$ works. Choose $j$ with
$jp\equiv1\pmod q$ and start from the root $E^j$. For a single periodic
block of period $m$ and peripheral range, $E^{m+1}=E$. Conversely, a
channel root must be irreducible. If its period is $a$, blocking by $p$
can stay irreducible only for $\gcd(a,p)=1$, and then its period stays
$a=m$. The forward theorem for the block therefore gives

$$
 B\text{ admits a }p\text{-refinement}\quad\Longleftrightarrow\quad
 \gcd(m,p)=1.
$$

The same test applies if the ordinary linear rank of $E$ is at most $m$.
Its $m$ peripheral eigenvalues already give $m$ independent outputs.
In general the coprimality condition remains necessary for one periodic
block. Sufficiency here uses peripheral range.

## Keeping decaying modes

The sparse construction also applies directly to some finite-time
dynamics, with no spectral projection. Allow any directed graph on the
sectors, with one rectangular logical matrix $A_e$ per edge
$e:j\to i$. Several edges may connect the same ordered pair. Let the
sectors fill the bond space and assume $\sum_{e:j\to i} A_e^\dagger A_e=I$
for each source $j$, summing over all targets. The channel $F$ has Kraus
operators

$$
 K_{eab}=\sqrt{w_{ia}}\,S_{ia} A_e S_{jb}^\dagger .
$$

In (4) replace $U_i$ by $A_e$ and use a separate coupling for each edge.
Write $G$ for the resulting operation. We have $G\iota=F\iota$, and $G$
and $F$ give identical measured blocks on every input. In particular $G$
preserves trace. Since it reads only those blocks and $F$ has range in
$\operatorname{ran}\iota$, $G^2=GF=F^2$ and hence $G^n=F^n$ for $n\ge2$.
The cost is at most

$$
  L=\sum_{e:j\to i}(m_i+m_j-1).
$$

**Why this fits the coarse alphabet.** Suppose the $K_{eab}$ are linearly
independent. One can arrange this by choosing a minimal Kraus family for
each ordered pair of sectors, since different pairs of slices occupy
disjoint matrix blocks. Retain one noisy label $z_i$ per sector and let
$P_0$ project onto the corresponding logical copies. Place each $A_e$
in its sector block to get a matrix space $S_0$ on the logical space.
Assume $\dim S_0 U\ge\dim U$ for every logical subspace $U$, with
$S_0 U$ denoting the linear span of all images. An invertible logical
combination suffices, as happens for a cycle cover by invertible edges.
Below we also give a primitive example where every combination is singular.

Let $S$ be the Kraus span on the original bond space. The operation
$\mathcal T=\{Z:ZP_0=P_0 Z\in S\}$ in the formal statement extends
$S_0$ by arbitrary operators on the complement. In fact the selected
pairs of noisy labels give precisely the matrices of $S_0$ in the
corner. The dimension condition on $S_0$ is equivalent to the same
condition on $\mathcal T$ for all ambient subspaces. To see sufficiency,
project any subspace to the two corners. Their dimensions add up to
at least the original dimension and their images can be taken
independently. Necessity follows by testing subspaces in the first corner.

We claim $\chi(F^n)\ge L$ for every $n\ge1$. Let $K$ be the span of the
operators with $a=z_i$ or $b=z_j$. Counting the intersection once gives
$\dim K=L$. Every $Y\in K$ satisfies $(I-P_0)Y(I-P_0)=0$. Thus
$YP_0=P_0Y=0$ implies $Y=0$.

For the proof, the following two facts about matrix spaces are useful.

1. If $\mathcal T$ shrinks no vector subspace, then
   $\dim\mathcal T M\ge\dim M$ for every matrix subspace $M$. Apply
   the vector inequality to one column and induct on the other columns
   in the kernel of that projection. The same holds on the right,
   because $\mathcal T(M\mathcal T)^\perp\subseteq M^\perp$ for the
   nondegenerate pairing $\operatorname{tr}(XY)$. Iterate for powers.
2. Suppose $X$ commutes with $\mathcal T$, $X\mathcal T\subseteq S$,
   $\operatorname{rank}X^2=\operatorname{rank}X$, and no nonzero
   $Y\in K$ kills $X$ on both sides. For $n\ge2$ put $k=n-1$. Map
   $Y\in K$ to $YX^k$, and on the kernel map $Z$ to $X^kZ$.
   The second map is injective since all positive powers of $X$
   have the same kernel and image. Multiply the first image on
   the right by $\mathcal T^k$ and the second on the left by
   $\mathcal T^k$. These operations lose no dimension by part 1.
   Both spaces lie in $KS^k+S^k K$. The second vanishes on
   right multiplication by $X$, whereas in the first space every
   matrix has the form $BX^k$ and $BX^{k+1}=0$ forces $BX^k=0$.
   Thus the spaces are disjoint and their dimensions sum to at least
   $\dim K$.

Taking $X=P_0$ proves the claim by $\dim S^n=\chi(F^n)$.

**A separate test on the supplied root.** With $\mathcal T=\mathbb C I$
one only needs $X\in S$ of unchanged rank under squaring and the
two-sided condition. If $X$ has maximal rank in $S$, the latter holds
for **every** $K\subseteq S$. Indeed $YX=XY=0$ gives $(X+Y)X=X^2$,
so $X+Y$ has the same image as $X$ by maximality. Now the image of $Y$
lies in both the image and the kernel of $X$, whose intersection is zero.
In particular any example where the supplied root has larger Choi rank
than a power must lose matrix rank on squaring *every* maximal-rank
element of $S$.


**A primitive example with a surviving qubit mode.** Use the six-cycle
$0\to1\to\cdots\to5\to0$ with noisy dimensions $(1,m,m,m,1,1)$ and
a qubit in each sector. At sector $5$ take the cycle edge or stay put
with probability $1/2$ each. Along every transition apply
$H(Y)=Y/2+\operatorname{tr}(Y)I/4$ to the qubit. Its Kraus operators
are the identity and the three Pauli matrices weighted by the square
roots of $(5,1,1,1)/8$. Multiply by the square root of the transition
probability. The identity edges along the cycle give the required
invertibility on $P_0$.

For large enough $n$ every pair of sectors is connected by a path of
length $n$. Each $H^n$ maps nonzero positive inputs to positive definite
outputs. Together with the positive noisy weights this proves
primitivity. The stationary sector probabilities are
$\pi=(1,1,1,1,1,2)/7$. With the Pauli matrix $\sigma_z$ we have
$F\iota((\pi_i\sigma_z)_i)=\iota((\pi_i\sigma_z)_i)/2$, a mode still
present at every finite blocking length.

A reachable ordered pair $(j,i)$ contributes $4m_i m_j$ to the Choi
rank, since $H^n$ has full Choi rank for all $n\ge1$. For $D=6m+6$,

$$
 \chi(F)=4(2m^2+2m+3),\qquad \chi(F^2)=4(m+2)^2,\qquad
 2(m+2)\le\chi(G)\le 4(6m+1).
$$

The lower bound holds for every square root by counting two-letter
words. For $m\ge3$ the supplied rank exceeds the coarse rank. A single
replacement lowers the quadratic cost to linear order while preserving
*every* power from two on.

**An example with singular logical span.** Use the same graph and
probabilities with qutrits. Use the identity operation along every edge
except $4\to5$, where we take

$$
 J(Y)=\tfrac12(\operatorname{tr}(Y)I-Y^\mathsf{T}).
$$

Its three Kraus matrices are $(|a\rangle\langle b|-|b\rangle\langle a|)/\sqrt2$
for $a<b$. Every logical combination is singular, since its restriction
to the input at $4$ is a skew-symmetric $3\times3$ matrix with values at
$5$. Yet the span contains a trace-preserving unital family. Drop the
loop and rescale the outgoing cycle edge of $5$ to probability one.
Under this family an orthogonal projection onto $U$ maps to a positive
contraction supported on $S_0U$ with trace $\dim U$. This proves the
dimension condition.

We have $J^2(Y)=(Y+\operatorname{tr}(Y)I)/4$. For any sufficiently
large length we can go twice through $4\to5$ between any two sectors,
waiting as needed at $5$. This proves primitivity. On a skew-symmetric
logical mode $J$ acts by $1/2$. The corresponding sector coefficients
$(1,r^{-1},r^{-2},r^{-3},r^{-4},2r)$ give an eigenmode of $F$ at
$r\in(1/2,1)$ satisfying $(r-1/2)r^5=1/4$.

The only two-step paths using $J$ go from $3$ to $5$ and from $4$ to
$0$ or $5$. All other reachable pairs contribute just one logical
Kraus operator. Thus for $D=9m+9$ we get

$$
 \chi(F)=2m^2+2m+5,\qquad \chi(F^2)=(m+2)(m+4),\qquad
 \chi(G)\le6m+3.
$$

Again the square already forces a linear lower bound. For $m\ge5$
the supplied rank exceeds the square rank. Both primitive families and
their counts are worked out here on paper. The general graph theorem,
dimension bound and refinement implication are in Lean.


## Scope and checks

The starting question is [TNLean issue 664](https://github.com/LionSR/TNLean/issues/664).
The [gap note](../paper-gaps/dccsp17_root_kraus_rank_thm41.tex) records
earlier low-dimensional, injective, unital and word-expansion results.
The seven-dimensional cyclic reset in that note exhibits the failure of
a bound on a *supplied* root. Here (4)–(6) allow replacement for arbitrary
peripheral dynamics, including noiseless quantum subsystems and a
transient complement. The construction uses the sparse probability
coupling from [QICLean](https://github.com/LionSR/QICLean/blob/main/QICLean/Channel/PSDConeAutomorphism/SparsePositiveCoupling.lean).

The refinement question arises in
[continuum limits of MPS](https://arxiv.org/abs/1708.00880).
Earlier results on [finite-time erasure](https://arxiv.org/abs/1205.0693)
and [proper roots of completely positive maps](https://arxiv.org/abs/1812.08123)
study the time or order of erasure. Here we prescribe the projected
dynamics and bound the number of Kraus labels. We impose no properness
condition on a root. Neither unrestricted bounded-root selection nor a
continuum limit for arbitrary MPS follows from these statements.

The following files are under
[`TNLean/MPS/FundamentalTheorem/Refinement`](../../TNLean/MPS/FundamentalTheorem/Refinement).
The principal declarations are in `MPSTensor` except for the `Matrix` lemmas.

| Result | Module | Declaration |
| --- | --- | --- |
| Simultaneous transfer dynamics | `PeripheralRootRank` | `exists_channel_asymptotic_powers_choiRank_le` |
| Bounded root with prescribed peripheral action | `PeripheralRootRank` | `exists_replacement_root_choiRank_le_of_peripheralRange` |
| All completely positive roots of the examples | `TransientExample` | `Transient.exists_idempotent_all_roots_quadratic` |
| Sharp uniform rank | `PeripheralExtremal` | `isLeast_root_choiRank_of_peripheralRange` and `isLeast_asymptotic_powers_choiRank` |
| Exact state versus channel cost | `PeripheralExtremal` | `exists_idempotent_sharp_refinement_costs` |
| One tensor at fixed bond | `PeripheralAlphabet` | `exists_tensor_for_asymptotic_powers` |
| Packing the outcomes | `PairedPreparation` | `Reset.exists_paired_preparation` |
| Reset with any spectrum | `ResetChannel` | `Reset.exists_channel_sq_reset` |
| Optimal uniform reset | `UniformReset` | `exists_optimal_uniform_reset_tensor` |
| One tensor for ring amplitudes | `PeripheralAlphabet` | `exists_tensor_for_asymptotic_mpv` |
| Same-alphabet converse | `PeripheralRefinement` | `isPRefinable_of_isPDivisibleChannel_of_peripheralRange` |
| Period test | `PeripheralRefinement` | `IsPeriodic.isPRefinable_iff_coprime_of_peripheralRange` |
| Rank unchanged by squaring | `StableCorner` | `Matrix.hasWordExpansion_of_maximal_rank_sq` |
| Branching dynamics | `SectorGraph` | `SectorTransport.exists_channel_graph_powers` |
| Cost and refinement with decay | `SectorGraph` | `SectorTransport.cost_le_choiRank_graph_pow` and `SectorTransport.isPRefinable_of_graph_root` |

From the checkout with its pinned Lean toolchain, use Bash to build the
entry points and inspect their assumptions.

```bash
base=TNLean.MPS.FundamentalTheorem.Refinement
scripts/lake_build_locked.sh \
  "$base".{PeripheralRefinement,UniformReset,PeripheralExtremal,PeripheralAlphabet,SectorGraph}
scripts/lake_build_locked.sh -- lake env lean --stdin <<'LEAN'
import TNLean.MPS.FundamentalTheorem.Refinement.ResetChannel
import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralExtremal
import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralAlphabet
import TNLean.MPS.FundamentalTheorem.Refinement.PeripheralRefinement
import TNLean.MPS.FundamentalTheorem.Refinement.SectorGraph
#print axioms MPSTensor.Reset.exists_channel_sq_reset
#print axioms MPSTensor.SectorTransport.isPRefinable_of_graph_root
#print axioms MPSTensor.isLeast_root_choiRank_of_peripheralRange
#print axioms MPSTensor.isLeast_asymptotic_powers_choiRank
#print axioms MPSTensor.exists_idempotent_sharp_refinement_costs
#print axioms MPSTensor.exists_tensor_for_asymptotic_mpv
#print axioms MPSTensor.IsPeriodic.isPRefinable_iff_coprime_of_peripheralRange
LEAN
OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peripheral-refinement.py
```

The [independent check](check-peripheral-refinement.py) uses rational
transport plans and double-precision matrix calculations. It compares
superoperators on all matrix units, recovers local isometries from blocked
products and checks ring amplitudes. The sign-frame test covers 88 reset
spectra in dimensions 2 through 12, including exact zero eigenvalues.
In dimension seven the largest family in the test has 12 terms.
The jump examples at $D=8,9$ reduce
the cost from $17,21$ to $16,20$. The omitted-shift examples at these
dimensions have ranks $16,20$. The primitive example at $D=24$ has
supplied rank $108$, square rank $100$ and replacement rank $76$.
The check includes powers two through six and the decaying qubit mode.
For the singular qutrit example at $D=54$ the corresponding ranks are
$65$, $63$ and $33$. The script compares the Choi matrices of
$F^2$, $GF$ and $G^2$. The numerical checks illustrate the
construction. The lower bounds on **all** roots are algebraic.
