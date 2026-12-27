# An area law for weakly filtered quantum wires

Let $\Psi=\bigotimes_j\Omega_j$ be a product of vertical quantum spin
chains in a finite three-dimensional box. Each $\Omega_j$ is a unit vector
and the unique ground state of a frustration-free (FF) Hamiltonian on that
wire. The interactions may vary within a wire and between wires. Assume

* a uniform bound on the site dimensions, the interaction range and the
  sum of the interaction norms meeting each site,
* a common positive lower bound on the **full wire gaps**, and
* a circuit $W$ of bounded depth and range, with disjoint supports in
  each layer and complex gates $G$ satisfying $\|G-I\|\le\varepsilon$
  in operator norm.

For a sufficiently small positive $\varepsilon$ depending only on those
bounds, every cube $A$ of side $R$ satisfies

$$
 S_{1/2}\big((W\Psi/\|W\Psi\|)_A\big)\le C R^2.
$$

Here the subscript means the reduced density matrix and logs are natural.
There is no open-interval gap hypothesis in this assertion. The gates
can mix wires and need not be unitary. A threshold below one makes them
invertible. No finite bond dimension independent of length is assumed.

There are two further conclusions with different hypotheses.

1. For invertible gates the orthogonal projectors onto $(W\ker h_i)^\perp$
   give a local FF parent with unique ground state $W\Psi$ up to scale.
   To bound its gap uniformly by the argument below we additionally assume
   uniform gaps above the **entire** kernels of the open restrictions,
   retaining any physical endpoint terms they contain, and may decrease
   $\varepsilon$.
2. With biased coloured Motzkin wires the logarithm of the **exact**
   Schmidt rank across a central cube can be at least
   $R^3\log s-O(R^2)$ even in this regime. Here $s\ge2$ is the number of
   colours. This lower bound itself only needs nonzero amplitudes and a
   bound on the operator Schmidt rank of the inverse filter.

The [cube theorem](../../TNLean/MPS/AreaLaw/FilteredWires/Cube.lean),
[output-gap theorem](../../TNLean/MPS/AreaLaw/FilteredWires/OutputGap.lean)
and [rank theorem](../../TNLean/MPS/AreaLaw/FilteredWires/MotzkinCube.lean)
are proved separately. For nearest-neighbour wires, the entropy and rank
theorems include the geometry of the box and the physical circuit. The
finite-range reduction, the construction of the open-gap cover and the
application of the Motzkin spectral estimates are explained below. The arguments concern circuits on product inputs.
There is no implication here for unrestricted three-dimensional FF
Hamiltonians, nor any hypothesis about a classical record of occupied sites.

## 1. Full-wire estimates

Use sites $0,\ldots,L-1$ of dimension $q\ge2$. Write $H=\sum_i h_i$
with $0\le h_i\le I$ supported on sites $i,i+1$, $h_i\Omega=0$,
$P=|\Omega\rangle\langle\Omega|$ and $H\ge g(I-P)$ for $0<g\le1$.
Two consequences are needed.

**Clean insertions.** Apply $\sqrt{I-h_i}$ in increasing order of $i$ and
repeat this sweep $t$ times, calling the result $D$. Detectability for
positive contractions with at most two noncommuting neighbours gives

$$
 \|D-P\|\le \rho^t,\qquad \rho=(1+g/9)^{-1/2}.
$$

For a clean interval $[b,c)$ with $b+t+1\le c$, write $D=X Y$.
In the first sweep from the left in the product, put bonds $i\ge b$
in $X$ and bonds $i<b$ in $Y$. Move the dividing index one to the
right at each successive sweep. Only bonds with indices differing by
at least two pass each other. Thus $X$ acts on $[b,L)$ and $Y$ on
$[0,c)$. Both are contractions with $X^\dagger\Omega=Y\Omega=\Omega$.
For any prefix operator $A$ before $b$ and suffix operator $B$ from $c$,

$$
 \langle A\Omega,D B\Omega\rangle=\langle A\Omega,B\Omega\rangle,\qquad
 |\langle A\Omega,(D-P)B\Omega\rangle|
 \le \rho^t\|A\Omega\|\|B\Omega\|.
$$

These are the Schmidt-weighted norms. Compression to the two spaces of
ray vectors gives the clean transfer estimate. The proof can stay on the
physical Hilbert space, avoiding inverses of tiny Schmidt probabilities.
At a physical endpoint one can instead use $D=P$ for any length, including
an empty cell. The split is $P I$ or $I P$.

**Schmidt moments.** For any fixed $0<\alpha<1$ there is $C_\alpha$
depending only on $q,g,\alpha$ such that at every cut the probabilities
satisfy $\sum_i p_i^\alpha\le C_\alpha$. Here is the precise use of the
one-dimensional result. The FF per-cut approximation from
[the AKLV development](../../blueprint/src/chapter/ch35_aklv_frustration_free_mps.tex)
gives squared error at most $x^{n+1}$ with log rank bounded by
$O_{q,g}(1+z^{2/3}(1+\log(z+1)))$, $z=\log(128/x^{n+1})$.
Choose $x=e^{-3/\alpha}$. Absorb the sublinear part into a constant plus
$\alpha z/3$, so the rank is at most $K4^n$ for a uniform integer $K$.
The probability tail after that rank is at most $x^{n+1}$. On successive
blocks apply $\sum_{i\in J}p_i^\alpha\le |J|^{1-\alpha}
(\sum_{i\in J}p_i)^\alpha$. The geometric ratio is at most
$4^{1-\alpha}e^{-3}<1$. This retains the logarithmic factor in the
approximation theorem. A von Neumann entropy bound alone would not give
the required moment.

## 2. A marked complex partition inequality

A direct induction removes the need to count connected sets. Take a finite
event set $V$, neighbourhoods $N(x)$, and $N(A)=\bigcup_{x\in A}N(x)$.
Let $w$ be the ordinary weight, $f$ the marked weight and $B$ the set of
events touching marks. Assume $w(\varnothing)=1$. For disjoint $A,T$,

$$
 f(A\cup T)=f(A)w(T)\quad\text{if }T\cap(B\cup N(A))=\varnothing,
$$

and assume the same with $w$ in place of $f$ and no marks. Write
$d_A=\prod_{i\in A}d_i$, with $d_i\ge0$. Suppose
$|w(A)|\le d_A$, $|f(A)|\le M_0 d_A$ and, for $0\le u_i\le1/2$,

$$
 d_i\prod_{j\in N(i)}(1+4u_j)\le u_i.
$$

Put $Z(U)=\sum_{T\subseteq U}w(T)$ and $F_A(U)=\sum_{T\subseteq U}f(A\cup T)$.
For $A$ disjoint from $U$ one has

$$
 |F_A(U)| \le M_0d_A\,|Z(U)|
 \prod_{j\in (B\cup N(A))\cap U}(1+4u_j). \tag{1}
$$

Induct on $|U|$, simultaneously for all marked sums, including the
ordinary sum. If the displayed product has empty index set, factor out
$f(A)$. Otherwise expose an index $i$ in that set, with
$T=U\setminus\{i\}$. In the occupied branch the new neighbours cost
at most $\prod_{j\in N(i)}(1+4u_j)$, so together with $d_i$ they cost
at most $u_i$. For the ordinary sum, applied with $A=\varnothing$ and
the **same** exposed $i$, induction on $T$ bounds the occupied part by
$u_i|Z(T)|$. Thus $|Z(U)|\ge(1-u_i)|Z(T)|$ for any deletion. In the
marked sum the two branches cost at most $(1+u_i)|Z(T)|$ times the
remaining factors. Use $(1+u_i)/(1-u_i)\le1+4u_i$. This proves (1)
and nonvanishing starting from $Z(\varnothing)=1$.

It is enough that each closed neighbourhood have total activity at most
$1/16$. Indeed $u_i=2d_i$ works since $\prod_{j\in N(i)}(1+8d_j)
\le e^{1/2}<2$. In particular the cost in (1) at $A=\varnothing$
is at most $\exp(8\sum_{i\in B}d_i)$. This estimates the modulus of the
actual complex denominator. Taking absolute values before summing that
denominator would lose the conclusion.

## 3. The physical marked sum

Choose $\delta>0$ with $\delta\le 1$ and $\rho^t\le\delta^2/2$.
Tile each wire into consecutive cells, splitting at both cube faces.
An internal cell has length at least $t+1$. The last cell below the
interval and the first above it carry the marks. An absent exterior can
be an empty endpoint cell. Wires missing the cube have identity pins
and no marks.

Expand each gate of $W^\dagger W$ as identity plus the matrix-unit
expansion of $G-I$ on its support, using separate tags for different
occurrences. Every coefficient has modulus at most $\varepsilon$.
Every matrix unit is a product of single-site contractions. Each event
selects one alternative. A cell sees every alternative of a gate touching
it. Multiply selected local factors in the original order at each site.
If more than one alternative of an occurrence is selected give the
configuration weight zero. This can be enforced at any touched cell
seeing all alternatives. Empty-support scalar gates can be removed
from the normalized problem.

Give each cell one more, private event of coefficient $\delta$.
If a gate is selected there, selecting the private event as well gives
zero. In an untouched cell the two choices are $P$ and $(D-P)/\delta$.
After coefficients are included their sum is $D$. This defines a weight
for every subset of events. Multiply the ordered cell operators on each
wire, take the expectation in $\Omega_j$, then multiply over the wires
and include all scalar coefficients once.

At a cut let $Q$ and $\widehat Q$ be the exterior and complementary
Schmidt projections with $Q\Omega=\widehat Q\Omega$ and
$\|Q\Omega\|^2=p$. At zero eigenvalues the complementary projection
can be zero. In a marked expectation insert $Q\widehat Q$ at the cut.
For an exterior operator $A$,

$$
 (Q\widehat Q)A\Omega=Q A Q\Omega.
$$

Thus on a wire the two pin insertions sandwich the physical product
between copies of the input projected at the two **exterior** ends.
The complementary projections need not commute across distinct cuts.
Each insertion is used from its own exterior ray.

To see that the recombined clean sweeps can all be deleted, propagate
an observable from the left in the adjoint word. For an incoming prefix
vector $A\Omega$, $D^\dagger A\Omega=Y^\dagger A\Omega$ is again a
prefix vector after the cell. The analogous suffix rule is
$D B\Omega=X B\Omega$. The pin identity above also preserves the
appropriate ray, with the roles of the projections interchanged if
needed. Hence one can delete one sweep at a time between a propagated
prefix and suffix. This proves the exact identities

$$
 Z(V)=\|W\Psi\|^2,\qquad F_\varnothing(V)=\|W\Psi_{\boldsymbol i}\|^2,
 \qquad
 \Psi_{\boldsymbol i}=\bigotimes_j Q_{j,-}Q_{j,+}\Omega_j.
$$

**The pin price.** On either exterior maintain two bounds
$\|v\|\le a$ and $v=A\Omega$ with $\|A\|\le b$ on the traversed ray.
Initially $a=b=1$. A physical contraction and a vacuum reset preserve
the bounds. A rescaled defect multiplies $a$ by at most $\delta/2$.
Its action on a suffix vector is

$$
 \delta^{-1}(D-P)A\Omega=
 \delta^{-1}\big(XA-\langle\Omega,A\Omega\rangle I\big)\Omega.
$$

The new operator bound is $2b/\delta$. The prefix uses the adjoint
split. Thus $ab\le1$ throughout. The norm after the pin is at most
both $a$ and $b\sqrt p$, hence at most $p^{1/4}$. The intervening
operators are contractions. Applying this independently at the two
ends of every marked wire proves $|f(A)|\le M_0d_A$ for
$M_0=\prod_{\text{pins}}p_i^{1/4}$, $d_i$ the modulus of the scalar
coefficient. With no pins the bound is $d_A$. This step needs only
two ends per wire and does not divide by the probability of a joint
sector.

Join events if they meet equal or consecutive cells on a wire. Include
in $B$ the events on each marked cell and its two neighbours.
Separated event sets have a vacuum between them. The identity
$P T P=\langle\Omega,T\Omega\rangle P$ proves the factorization in
(1), including for complex coefficients and marked words. Taking the
square root gives the normalized estimate

$$
 \frac{\|W\Psi_{\boldsymbol i}\|}{\|W\Psi\|}
 \le \exp\left(4\sum_{x\in B}d_x\right)
       \prod_{\text{pins}}p_i^{1/8}. \tag{2}
$$

## 4. Counting and the entropy bound

Let $M$ bound the number of private events and $F(t)$ the number of
gate alternatives in any closed neighbourhood. Choose, in this order,

$$
 \delta=\frac1{32(M+1)},\qquad \rho^t\le\delta^2/2,\qquad
 \varepsilon=\frac1{32(F(t)+1)}.
$$

This spends at most $1/32$ on each kind of event. If there are $m$
marked wires then $B$ is covered by the neighbourhoods of at most
$2m$ private events, so $\sum_{x\in B}d_x\le m/8$.

The sectors sum exactly to $\Psi$ by the two exterior resolutions of
the identity on the Schmidt supports. Each nonzero sector is a product
across the region cut, since the projections fix both exterior rays on
each marked wire. The operator Schmidt rank of $W$ is at most $q^J$
where $J$ is the sum of the sizes of supports of gates crossing the cut.
Indeed a gate touching $a,b$ sites on the two sides has operator Schmidt
rank at most $q^{2\min(a,b)}\le q^{a+b}$ if it crosses and at most one
otherwise. These ranks multiply as upper bounds.

Apply the trace-norm triangle inequality to the coefficient matrices of
**all** the sectors. Their individual trace norms are bounded by the
square root of their ranks times their Hilbert norms. Thus for the
normalized output coefficient matrix $T$,

$$
 \|T\|_1\le q^{J/2} e^{4\sum_B d_x} C_{1/8}^{\,2m},\qquad
 S_{1/2}(TT^\dagger)=2\log\|T\|_1
 \le J\log q+(1+4\log C_{1/8})m .
$$

### From the box to the finite hypotheses

The following construction explains the quantifiers in the finite
theorem. In particular $M$ can be chosen **before** $t$.

* For finite-range wires first shift each term by its least eigenvalue,
  which costs at most a factor two in the local strength. Block the
  vertical coordinate at the two cube faces and at intervals of length
  between $r$ and $2r$, where $r$ bounds the original interaction diameter
  in sites and is at least one. A short exterior segment can be one
  endpoint block. Each term meets at most two consecutive blocks, since
  every intervening block has length at least $r$. Assign single-block
  terms to an incident bond. Divide all bond sums by a common bound on
  their norms, using the local strength assumption. This preserves FF
  and a positive uniform lower gap. One may embed the block spaces into
  a common dimension, adding on-site penalties for the complement,
  extending local checks by zero and gates by identity on their local
  complements. The valid subspace is invariant, and the added sectors
  cost at least one before rescaling. Such changes preserve the
  normalized output on the valid subspace. The implicit constants
  depend on the blocking.
* Tile the three portions of a marked wire by cells of lengths from
  $t+1$ to $2(t+1)$ by absorbing the remainder. Allow short cells at
  the two physical ends. For an unmarked wire take the lower and upper
  cells to be empty endpoint cells and tile the whole middle. If the
  middle portion of a marked wire is too short for this construction,
  $R$ is bounded in terms of the uniform parameters and the elementary
  bound $S_{1/2}\le |A|\log q$ in the original spins suffices. This
  also handles boxes too short for the bond convention.
* If each gate touches at most $s_0\ge1$ blocked sites, a gate event
  touches at most $s_0$ cells. Including their immediate neighbours
  uses at most $3s_0$ cells, so take $M=3s_0$. With at most $d_0$
  gate occurrences meeting a blocked site, a possible bound is
  $F(t)=3s_0\cdot 2(t+1)\cdot 2d_0 q^{2s_0}$. This includes both copies
  of the circuit and every matrix unit, even if its coefficient is zero.
* Use the disjoint union of the occurrence-labelled matrix units and
  cell positions for the event set. The incident list consists of the
  cell's own private index and all alternatives of each touching
  occurrence. A site belongs to exactly one cell. The prescribed cell
  product in `Gate.Presentation.cell` has this incidence, the restricted
  ordered site factors and the private branch above. Different private
  tags distinguish the cells. Neighbourhoods include all events in
  each incident cell and the adjacent cells on the same wire. Take
  the centres to be the private indices of the marked cells.
* Now $m\le R^2$. In the nearest-neighbour formulation write $r_0$
  for the coordinate diameter of each gate and $d_0$ for the maximum
  number of occurrences meeting a site. Every support lies in a box of
  size $s_0=(2r_0+1)^3$ around any one of its sites. Every crossing
  gate contains an inside site within one of the six boundary strips.
  Each strip has at most $r_0R^2$ sites. Charging the gate to that site
  gives $J\le 6r_0d_0s_0R^2$.

The cube theorem uses a common length and spin dimension on a rectangular
box. The circuit hypotheses are nonempty supports, coordinate diameter
and number of occurrences per site as above, and the gate norm bound.
The proof constructs the slabs, the occurrence-labelled event type, the
two neighbourhood counts, the Schmidt labels, both Gram expansions and
the normalized sector bound. The intermediate prism theorem takes just
a footprint size and a total crossing charge in place of horizontal
geometry. For finite-range blocking the region remains such a prism,
possibly with a different height. The norm and rank estimates do not
depend on the aspect ratio.

## 5. A separate output-gap argument

Return to the microscopic terms $h_i\ge0$. Let $A_i=\ker h_i$ and set
$Q_i$ to be the orthogonal projector onto $(W A_i)^\perp$. Invertibility
gives $\bigcap_i W A_i=W(\bigcap_i A_i)$, so $\sum_i Q_i$ is FF with
the desired unique ground line. A subspace supported on $S$ is invariant
under every operator outside $S$. Its orthogonal complement is invariant
too, by taking adjoints, and its orthogonal projection is therefore local.
Transport by a gate enlarges the support by at most that gate's support.
A disjoint invertible gate maps the subspace onto itself. Keeping gates
in order only when they intersect the current support therefore gives
exactly the same transported subspace. The same retained product works
simultaneously for all kernels in the initial patch. This proves bounded
range for the microscopic parent, with no smallness requirement.

For the gap, assume all open intervals used below have a gap at least
$g_*>0$ above their full zero spaces, **including any endpoint checks
inherited from the physical wire**. Decrease $g_*$ as necessary for
normalization. In the following discussion lengths are measured in
nearest-neighbour units.

Choose chunks of length between $t+1$ and $2(t+1)$, independently of
the entropy tiling. Use each adjacent pair as a block, with $B_a$ the
common kernel of all terms in that block and $C_a$ their indices. A wire
too short for two chunks can use one whole-wire block. Each term belongs
to at least one and at most two blocks. For finite-range terms one can
first group into bounded vertical units as above. On each triple use
bond sums of just the included terms, assigning single-unit terms to a
bond in the triple. With the dividing index at the start of the middle
chunk, bonds at or to its right annihilate the last-pair kernel and
indices below the dividing index plus $t$ annihilate the first-pair
kernel. Every triple term occurs in one of the two pairs. All sums can
be rescaled by a uniform bound. On a two-chunk block the unfiltered
projector comparison follows from $h_i\le\|h_i\|P_{A_i^\perp}$
and the open gap, after the same uniform decrease of $g_*$.

For an adjacent pair let $U,V$ be the last-pair and first-pair kernels
and $J=U\cap V$. On the triple use the detectability sweep with
$P_J$ in place of a rank-one vacuum. The split in Section 1 fixes
$x\in U$ on the bra side and $y\in V$ on the ket side. Thus

$$
 |\langle x,y\rangle|\le\theta\|x\|\|y\|,\qquad
 x\in U,\quad y\in V\cap J^\perp,\qquad
 \theta=(1+g_*/9)^{-t/2}.
$$

For disjoint initial blocks the projections commute and one can use
$\theta=0$. Let $m_*\ge1$ bound the number of **other** blocks meeting
a given block after enlarging supports by the light cones. This bound
is independent of $t$. The horizontal enlargement has fixed radius and
on each nearby wire an enlarged block intersects a bounded number of
blocks because chunk lengths are comparable. The number $n(t)$ of gates
retained for the union of any two blocks can grow with $t$.

Choose $t$ so $\theta\le1/(16m_*)$, and assume each gate deviation is
at most $\varepsilon_*=1/(48m_*(n(t)+1))$. A retained product $T$ with
$k\le n(t)$ factors satisfies $\|T-I\|\le2k\varepsilon_*$ by induction,
using $\|G\|\le1+\varepsilon_*$ and $2k\varepsilon_*\le1$.
Thus $\|T-I\|\le\eta=1/(24m_*)\le1/2$.

For $Tx\in TU$ orthogonal to the new intersection and $Ty\in TV$,
replace $y$ by $z=y-P_Jy$ inside the pairing. The subtracted vector
maps into the common kernel. Use

$$
 \langle Tx,Tz\rangle=\langle x,z\rangle+
 \langle(T-I)x,z\rangle+\langle Tx,(T-I)z\rangle .
$$

Since $\|x\|\le2\|Tx\|$ and $\|z\|\le\|y\|\le2\|Ty\|$, the new
Friedrichs cosine is at most $4\theta+6\eta\le1/(2m_*)$. This avoids
choosing continuous eigenvectors or using an implicit perturbation
threshold. For the excitation projectors $P_a,P_b$ of the two blocks
the two-projection inequality gives
$\{P_a,P_b\}\ge-(P_a+P_b)/(2m_*)$. Distant checks commute. Squaring
$H_c=\sum_a P_a$ therefore gives $H_c^2\ge H_c/2$.

Finally on each block the input satisfies

$$
 g_*\,\operatorname{dist}(x,B_a)^2 \le
 \sum_{i\in C_a}\operatorname{dist}(x,A_i)^2 .
$$

The same local product transports all these subspaces. Distances under
it change by factors between $1/2$ and $2$, so the transported comparison
costs at most $16$. Summing with covering multiplicity $r_*$ yields
a microscopic gap at least $g_* /(32r_*)$, in particular $g_*/64$ for
$r_*=2$. This uses the open gaps on **two** chunks for comparison and on
**three** for the angle. The full-wire estimate by itself supplies neither.

## 6. A volume-sized exact minor

Take a box of side $3R$ and its central cube of side $R$. On each of
the $R^2$ columns crossing the cube take the balanced Motzkin state
with amplitudes $\tau^{\mathrm{area}}$ for a fixed $0<\tau<1$.
Fix a spectator configuration of nonzero amplitude on the other wires.
Index the rows on a column by $R$ coloured up-steps in the cube. Index
the columns by $R$ horizontal steps below and $R$ coloured down-steps
above, reading the colours from the top down. Stack matching forces
equality of the two colour strings. Each diagonal entry on one wire is
$\tau^{R^2}$ before normalization. At $R=2$ and $s=2$ the word
$00u^1u^2d^2d^1$ has area four and swapping its last two colours gives
zero amplitude. The four wires give a $256$ by $256$ diagonal minor.

In general the minor has $s^{R^3}$ nonzero diagonal entries. The
inequality $\operatorname{SR}(Jv)\le\operatorname{OSR}(J)\operatorname{SR}(v)$
applied to $J=W^{-1}$ and $v=W\Psi$ proves

$$
 \log\operatorname{SR}(W\Psi)\ge R^3\log s-\log\operatorname{OSR}(W^{-1}).
$$

The inverse gates have the original supports in reverse order, giving
the same surface bound on their operator Schmidt cost. This argument
is insensitive to the size of the nonzero entries. They can be extremely
small.

**Which Motzkin gaps are available?**
[Wang and Lemm, Sections 2–4](https://arxiv.org/html/2612.00117v1)
treat fixed finite $s$ and $0<\tau<1$. The argument in Section 4
uses their Theorem 3.1 to obtain a uniform unpinned open gap and
Lemma 2.4 to add both physical pins. Their Lemma 2.3 states a
two-ended estimate. The one-ended case follows separately from its
proof. The open ground sectors in Lemma 2.2 have disjoint basis support
and are indexed by the unmatched down and up colour strings. A left
pin is diagonal after compression and annihilates sectors with no
unmatched down-step. Otherwise move the first such step past its
balanced prefix of length $j$. For fixed $j$ this is injective and
lowers the area by $j$. Summing $\tau^{2j}$ shows that the left
penalty in that sector is at least $1-\tau^2$. Reflect and interchange
up and down for the right pin.

For clarity, write $P$ for the open kernel projection, $D$ for the
sum of the retained endpoint projections and $\gamma$ for the open
gap. For $v$ perpendicular to the surviving kernel, $Pv$ lies in the
penalized sectors. Consequently

$$
 (1-\tau^2)\|Pv\|^2
 \le \|D^{1/2}Pv\|^2
 \le 2\langle v,Dv\rangle+4\|(1-P)v\|^2,\qquad
 \gamma\|(1-P)v\|^2\le\langle v,H_{\rm open}v\rangle .
$$

Together these give a positive uniform lower gap with either or both
pins. With no pin use the open theorem directly. The rank proof is
independent of this external spectral input.

## 7. Relation to other results and scope

* [Gosset and Huang](https://arxiv.org/abs/1509.06360) use
  detectability and the FF light cone for correlation decay. We only
  require the weaker rate from repeated sweeps, keeping the norms of
  **vectors** on the two rays. [Huang, Theorem 1(a)](https://arxiv.org/pdf/1403.0327)
  proves the fixed-order one-dimensional Rényi law even at constant
  ground-state degeneracy. Here the input is unique and FF, and the
  moment follows internally from the [AKLV](https://arxiv.org/abs/1301.1162)
  per-cut estimates.
* The deletion proof is in the spirit of Dobrushin's induction, as
  discussed by [Bissacot, Fernández and Procacci](https://arxiv.org/abs/1002.3261).
  Equation (1) treats marked complex weights factorizing away from the
  marks. Individual events need not be mutually exclusive hard-core
  polymers. The proof never pays a separate count of attached animals.
* [Mariën, Audenaert, Van Acoleyen and Verstraete](https://arxiv.org/abs/1411.0680)
  study von Neumann entropy under adiabatic and quasi-adiabatic
  evolution. The normalized nonunitary product here calls for control
  of the denominator. The two-dimensional
  [subvolume](https://arxiv.org/abs/1905.11337) and
  [area](https://arxiv.org/abs/2103.02492) bounds of Anshu, Arad and
  Gosset concern locally gapped FF systems. They do not give (2).
  [Kuwahara](https://arxiv.org/abs/2610.15199) gives higher-dimensional
  counterexamples to a universal Rényi law below order one under a
  global gap. A claim for the full class of gapped inputs would require
  substantially different hypotheses.

### Why a bound on each angle is insufficient

For a pure tripartition with marginal $\sigma=\rho_{XY}$ let
$\Pi_X,\Pi_Y$ project onto the spaces of vectors obtained from the state
by arbitrary operators on $X,Y$. Restrict marginal eigenvalue
denominators to their positive supports. Normalized matrix units on the
two rays give
$\operatorname{Tr}\Pi_X\Pi_Y=\sum_{i,j,k,l}|\sigma_{kl,ij}|^2/(p_i q_l)$
up to simultaneous interchange of the two index pairs. Indeed the
normalized ray vectors are $|k\rangle\langle i|\Omega/\sqrt{p_i}$ and
$|j\rangle\langle l|\Omega/\sqrt{q_l}$, including all output indices.
A zero marginal eigenvalue forces the corresponding rows and columns
of $\sigma$ to vanish. Average with the Hermitian-conjugate expression
and use the arithmetic–geometric mean inequality. The trace dominates
$\sum|\sigma_{kl,ij}|^2/\sqrt{p_iq_jp_kq_l}$. Its logarithm therefore
bounds the sandwiched order-two divergence from $\rho_X\otimes\rho_Y$,
which [dominates mutual information](https://arxiv.org/pdf/1306.3142).
The trace is the sum of squared principal cosines, with one contribution
of one from the vacuum. Even exponentially small individual remaining
cosines need not have a small sum without multiplicity control. This
observation is independent of the wire proof and is not a Lean theorem
in this development.

## Reproduction and precise formal scope

The namespace is `TNLean.MPS.AreaLaw.FilteredWires`. From the repository
root run

```sh
scripts/lake_build_locked.sh \
  TNLean.MPS.AreaLaw.FilteredWires.Cube \
  TNLean.MPS.AreaLaw.FilteredWires.OutputGap \
  TNLean.MPS.AreaLaw.FilteredWires.MotzkinCube
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
OPENBLAS_NUM_THREADS=1 python3 scripts/check_filtered_wires.py
```

* `exists_cube_law` starts with `Gapped` on each unit input, `Box.Circuit`
  on the gate list, the local norm bound and containment of the cube.
  `exists_prism_law` constructs the height partition and
  `exists_slab_law` constructs the presentation used in `exists_wire_law`.
  `GateExpansion.sector_le` is (2) and `norm_partition_le` is the
  marked sum inequality. `exists_schmidt_moment_bound` covers every
  fixed order strictly between zero and one.
* `Parent.ground` and `Parent.projected_check_local` give the ground
  space and locality statements. `Parent.exists_output_gap` takes
  `Parent.Cover` (input supports, two-chunk comparison, overlapping
  triples with a gap and a covering multiplicity) and `Parent.Geometry`
  (degree of enlarged blocks and number of retained gates). It produces
  a uniform threshold and a quadratic-form gap above the common kernel.
  `Parent.gap_iff` identifies the corresponding spectral statement.
* `Motzkin.cube_log_rank` uses physical spin coordinates, a bijection
  between basis indices and letters, any invertible gate list satisfying
  `Box.Circuit` and any nonzero rescaling. `Motzkin.rank_physical`
  embeds the slab matrix in the physical cut. `Gate.circuit_inverse` and
  `Gate.inverse_rank` derive the inverse identity and its surface cost.
  The more general `Motzkin.filtered_log_rank` permits any nonzero
  spectator state and a left inverse of controlled operator Schmidt rank.

The NumPy script is an independent check. Two four-qubit wires have
cell dimensions $2,4,2$. On each, the amplitudes on $|aabb\rangle$
are proportional to $\sqrt{p_a r_b}(1+2\cdot10^{-6}(-1)^{a+b})$.
The two neighbouring support projections give an exact split sweep
with nonzero defect. This small example tests the finite inequality
directly, without requiring the conservative uniform cell length.
Three complex gates give six Gram events and there are six private
events. The script checks every subvolume, all 25 choices of free or
doubly pinned wires and the original physical Gram norms. A reference
run gave maximum absolute discrepancy $1.11\cdot10^{-15}$ and
$S_{1/2}=1.9826$ against the finite bound $5.50067$. It also counts
1,961 balanced words among the $5^8$ length-eight words and checks
the $R=2$ diagonal minor.
