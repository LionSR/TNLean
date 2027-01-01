# Can a larger square choose a different ground state?

**A proposed proof of exponential local convergence and of a polynomial
local PEPS bound.** The mathematical argument below is for review. The
[proof map](#proof-map) distinguishes the verified finite lemmas from the
remaining geometric arguments. In particular there is no claim here that
Lean proves the full implication from the torus hypotheses.

## The question

Fix a translation-invariant finite-range interaction of bounded strength
on a square lattice of $q$-dimensional spins. On the square torus of side $n$
write $H_n=\sum_x h_x$, let $E_n$ be its lowest eigenvalue and put
$e_n=E_n/n^2$. Combine terms at the same anchor if necessary. Suppose that
for every $n\ge n_0$ the ground line is unique and the spectral gap is at
least $\Delta>0$. Denote the ground density matrix by $\omega_n$. It is
translation invariant even if a ground vector acquires a phase.

The issue in [Cirac, Garre-Rubio and Pérez-García, §2.2, Question 9](https://arxiv.org/pdf/1903.09439#page=15)
is one pure PEPS tensor, repeated at every site for **all sufficiently large
sizes**, with a prescribed error on a fixed finite region $R$. We identify
regions by their labelled lattice offsets and use the full trace norm.

**Proposed comparison.** For each fixed integer $k\ge2$, put $N=kn$.
For some $c,\lambda>0$ and all sufficiently large $n$,
$$
 |E_N-k^2 E_n|+\|\omega_N(R)-\omega_n(R)\|_1\le e^{-cn}
 \qquad (R\text{ contained in a square of side }\lambda n). \tag{1}
$$
Consequently each fixed local marginal has a full-sequence limit, attained
exponentially fast. Constants can depend on $k$, the range, strength, site
dimension and gap. The size threshold also respects $n_0$. There is no
hypothesis on any rectangle, boundary condition other than the square
torus, or perturbed Hamiltonian.

**PEPS consequence.** For each $R$ and $0<\epsilon\le1$ there is a tensor $A$
with physical dimension $q$, independent of $L$, whose periodic contraction
is nonzero for every sufficiently large $L$ and satisfies
$$
 \lim_{L\to\infty}\|\omega_L(R)-\rho_{A,L}(R)\|_1\le\epsilon .
$$
Here $\rho_{A,L}$ is the state of the normalized ket. The bond dimension
is $O(\epsilon^{-(c_0+2)})$, with $c_0$ an exponent of the finite-range
open-square theorem for the folded interaction. The implicit constant
can also depend on the test and the starting size. Existence without the
polynomial bound needs only local convergence. Section 10 gives both
constructions and their inputs.

[Titov's projected-patch argument](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md)
treats each accumulation point. It gives a polynomial estimate
against the even finite-volume marginals for nearest-neighbour
interactions. A local limit with a power rate along those sizes then
suffices for polynomial accuracy against the full sequence. The question addressed here is why the **unperturbed square gaps**
should force such a limit and rate. A uniqueness assumption on infinite
volume states would be an additional hypothesis.

**Why the pressure derivative alone is insufficient.** Take the diagonal vacuum
and matching penalties from [Li and Zou, Supplement §VIII](https://arxiv.org/pdf/2611.06528).
Penalize unlike vacuum and tile neighbours, plus mismatched tile edges.
The all-vacuum configuration is the only zero-energy configuration on
a periodic square because the tile set admits no periodic tiling.
Keep only one letter per tile, omit the extra spin, and give each
penalty unit weight. The commuting penalties give an integer gap. A square cut out of a
perfect plane tiling costs only $O(n)$ after wrapping. A uniform reward
$t$ per tile therefore gives limiting ground energy density
$\min(0,-t)$, with a corner at zero. The unperturbed marginals are
constant. A corner obstructs a differentiability argument without
obstructing local convergence.

### The idea in three steps

1. A square can be made wider or narrower while preserving its marginals
   on vertical strips. The shorter cylinder is almost pure. No claim about
   its spectral gap is needed.
2. To change the other circumference we remove two horizontal seams.
   For enlargement it suffices to join with constant overlap. For reduction
   we also need decoupling in the other direction. If that failed, filtering
   a partial swap by alternating layers of vertical strips would produce an
   orthogonal state. This state could be repeated back onto the original
   square with positive overlap, contradicting the square gap.
3. The two seams give two vectors with complementary local errors.
   Their *matrix element* of the time evolution is almost constant. Going
   up alone might locate an excited level. Going down as well excludes
   a lower competing level on the larger square.

**A three-dimensional check of step 3.** In an orthonormal basis $g,a,b$
take $G=|a\rangle\langle a|+2|b\rangle\langle b|$,
$Q=(g+a)/\sqrt2$, $R=(g+b)/\sqrt2$. Neither vector is an eigenvector.
The first term kills the ket $R$, the second kills the bra $Q^\dagger$.
For every $t$, $\langle Q,e^{itG}R\rangle=1/2$. Adjoining a fourth
basis vector of energy $-1$ leaves this identity intact. This is precisely
the ambiguity resolved by the reverse comparison.

## 1. A uniform entropy bound at finitely many tips

Use the sup metric and natural logarithms. For fixed aspect ratios, write
$\varepsilon_n$ for a bound $C e^{-c n}$, allowing constants to change
finitely many times. A strip or gap called macroscopic has width at least
a fixed positive multiple of $n$. Work first on the ground state of a
square of side comparable with $n$.

We need two estimates.

* A vertical band and an arbitrary exterior separated in $x$ by
  macroscopic gaps have mutual information at most $\varepsilon_n$.
  This also holds with axes exchanged. For a bounded union of bands
  with macroscopic intervening gaps, use the chain rule, including
  earlier bands in the exterior.
* In a rectangle $V$, suppose $U\subset V$ has clearance
  $d(x,V^c)\ge c\,w(x)-C$ for $x\in U$, where
  $w(x)=\min(n,d(x,F))$ and $F$ consists of a bounded number of marked
  points. Then $I(U:V^c)\le C'$ **independently of $n$**. A mark can be
  on a side. A full circular coordinate of $V$ is allowed.

The second estimate must remain bounded when the tips are one lattice
spacing from the exterior. Merely discarding disks of radius $O(\log n)$
would cost $O(\log^2 n)$ information.

### Input and locality

Fold both coordinates of the torus by $j\mapsto\min(j,M-1-j)$ for a
side $M$, rotating first so a fold runs through the midpoint of each
coordinate interval of $V$, up to one step. In each coordinate the two
ends then have folded radii differing by at most one. Thus the distance
to the folded exterior decreases by at most a constant. Distances to the
folded marks can only decrease, up to rounding. Discard the bounded
number of target points near a mark if needed. They cost at most
$2\log q$ each by the entropy chain rule. Enlarge to the full fibres
and use monotonicity. Fibres have at most four spins. For odd sides pin
any unused spins by one-site penalties of gap at least $\Delta$.
The open square has uniformly bounded range, strength and local dimension.

Use the cell estimate of [Polynomial PEPS approximation of gapped square-grid ground states, Lemma 3.2](https://github.com/openai/math/tree/main/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026)
in its [finite-range form](../../TNLean/PEPS/Approximation/Information/CellConditionalInformationFromGap.lean).
For a grid of side $s\ge1$, condition on any union of other whole cells.
The conditional mutual information of a cell with a disjoint exterior
at distance at least $c s$ from the closed cell is at most
$C(1+\log s)^K$. The constants are independent of the size of the square.

We record the locality estimates used below. For bounded finite-range
interactions the commutator of a norm-one singleton with an evolved
norm-one operator at distance $d$ is at most $C e^{v|t|-\mu d}$,
independently of the size of the second support. Start the usual
Lieb–Robinson iteration at the singleton by reversing time. At a support
$S$ remove by unitary conjugation the homogeneous commutator with the
evolved sum of terms meeting $S$. This bounds the commutator by its
initial bound plus the sum, over those terms, of twice their norms
times the integrals of the commutator bounds starting at their supports.
Iterating counts chains of overlapping terms with weights
$(C|t|)^j/j!$. There are at most $C^j$ chains and distance $d$ requires
$j\ge c d-O(1)$. An exponential weight in $j$ gives the estimate.
For an arbitrary starting support multiply by its size. Omitting
distant terms in the evolution of a local operator consequently costs
the integral of these bounds over the omitted terms, by Duhamel's formula.

### Resetting the information

Here is the version of the two-copy reset of Lemma 3.3 of the same paper
that keeps track of the distance at each site. Suppose $I(R:C)\le B$
for two disjoint regions. For two copies of the ground vector write
$p=\Omega^{\otimes2}$ and let $F_R$ swap $R$. There is a contraction $W$
on the intervening buffer with
$$
 z=\langle F_R p,W p\rangle\ge e^{-2B}.
$$
Indeed root fidelity with the product of the two marginals is at least
$e^{-B/2}$ by the relative entropy bound. Uhlmann's theorem gives an
isometry of the buffer, possibly enlarging it, with this overlap against a
product of purifications. The largest Schmidt probability across the
purified split is at least $e^{-B}$. Pull back the swap of the purifying
side of $R$. The resulting matrix element is the purity of one side,
at least $e^{-2B}$. The buffer is again physical.

Let $H$ be the doubled Hamiltonian and $H'=F_R H F_R^\dagger$.
Average $e^{itH'}W e^{-itH}$ against a centered Gaussian of variance
$a u$, truncating at $|t|\le b u$. Before localization the resulting
contraction sends $p$ to $z F_R p$ and its adjoint sends $F_R p$ to
$z p$, up to $C e^{-c u}$ by the gap and the Gaussian tail.
Choose $b$ small relative to the available clearance and then fix $a>0$.

Let the smaller cores be $X\subset R$, $Y\subset C$. Write $d_y$ for
the distance of a core site to the complement of its larger region.
The integrand can be localized off both cores with norm error at most
$$
 C(1+|t|)e^{v|t|}\sum_{y\in X\cup Y} e^{-c d_y}.                 \tag{2}
$$
For the evolved $W$ average over site unitaries at each core site and
use the singleton bound. For the relative factor
$e^{itH'}e^{-itH}$ the left generator is the evolution under $H'$ of
$H'-H$, supported initially near the boundary of $R$. For each core
site sum the commutator bounds over the individual difference terms,
one distance ring at a time. The ring sizes are polynomial and can be
absorbed by reducing $c$. Average the generator off the cores and
integrate the error. The localized generator is Hermitian, so its
propagator is unitary. This proves (2).

Suppose the sum in (2) is at most $C e^{-c' u}$ and $B=o(u)$, with
uniform constants. After reducing $b$, the localized contraction $M$
still satisfies both vector estimates with exponential errors.
For its polar unitary $U$, extended on the kernel within the same
support, use
$$
 \|(|M|-z)p\|\le z^{-1}\|(M^\dagger M-z^2)p\|.
$$
The two estimates on $M$ and $M^\dagger$ bound the right side by
$O(e^{-c''u}/z)$. Thus $U p$ is within $O(e^{-c'''u})$ of $F_R p$.
The former operation preserves the reduced state on the two cores
in one replica. The latter makes it a product. This proves exponential
trace decoupling in $u$.

For macroscopic gaps use $u=n$. Enlarge the band and the exterior a little
while retaining macroscopic separation. Rounding the band to a fixed
number of cells of side a small multiple of $n$ and applying the cell
estimate gives $B=O((1+\log n)^K)$. Equation (2) has exponentially small
spatial sum. Entropy continuity on $O(n^2)$ sites gives the first estimate.

### A collar that shrinks at different rates

On the folded square the two sets satisfy $d(x,E)\ge c\,w(x)$ for
$x\in U$, where $E$ is the folded exterior. Process scales $s=n,n/2,\ldots$
down to a large fixed $s_0$, stopping at the last $s\ge s_0$. At scale $s$
retain $x\in U$ with $w(x)\ge s$ and all $y\in E$. For any point $z$ let
$b_s(z)$ be $w(z)$ rounded down to this dyadic scale sequence and clipped
below at $s$. Put
$$
 r_s(z)=\alpha(s+b_s(z))-\log_2(b_s(z)/s)\, b_s(z)^{2/3}.
$$
Here $\alpha$ is small compared with $c$. Use the unions $X_s,Y_s$ of
closed lattice balls of these radii about the respective retained points.
For large $s_0$, writing $b=b_s(z)$, we have
$$
 \tfrac12\alpha b\le r_s(z)\le2\alpha b,\qquad
 r_{2s}(z)-r_s(z)\ge\alpha s+b^{2/3}.                           \tag{3}
$$
Indeed $\log_2(b/s)b^{-1/3}$ tends uniformly to zero as $s_0$ grows.
The second formula is equality when $b\ge2s$ and follows from
$2\alpha s\ge\alpha s+s^{2/3}$ otherwise.

Enlarge each radius by $b^{2/3}/2$ and round the enlarged target to
the cells touching it, on a grid of side $\beta s$ with $0<\beta<\alpha/2$.
Call the resulting regions $R,C$, rounding only the target. Their
separation is at least a constant times $s$, also from the closed cells.
In fact distances of opposite centers control
$\max(s,w(x),w(y))$ since $w$ is 1-Lipschitz. By (3), the group of
cells selected using old centers lies inside $X_{2s}$, and $C\subset
Y_{2s}$. At the initial scale there are no old centers. Only boundedly
many additional cells occur, since new centers lie within $2s$ of
the marks or this is the initial scale. Thus, assuming the preceding
information bound is at most one, the chain rule and the cell bound
give $I(R:C)\le 1+C'(1+\log s)^K$.

Each core site $y$ now has clearance at least $c'\max(s,w(y))^{2/3}$
by the extra half-collar and the Lipschitz bound. At most $C h^2$ sites
have $w\le h$ for $h<n$, and the whole square has $O(n^2)$ sites.
Consequently (2) has spatial sum at most $C e^{-c''s^{2/3}}$.
Resetting at $u=s^{2/3}$ gives trace error $\eta_s\le C e^{-c'''s^{2/3}}$.

Use continuity only for the **new part** $X_s\setminus X_{2s}$, of size
$O(s^2)$. The information of the intersection with $X_{2s}$ with $Y_s$ is
bounded by the previous invariant by monotonicity. For the new part
conditioned on the intersection, compare to the product of $X_s$ and
$Y_s$ using conditional entropy continuity twice. The cost is at most
$C(s^2\eta_s+h_2(\eta_s))$ with $h_2$ binary entropy. This is summable
over dyadic scales, with sum below one for sufficiently large $s_0$.
The induction closes. Finally add the $O(s_0^2)$ unprocessed sites.
This proves the constant tip bound.

## 2. Replacing the first circumference

Start with the ground state of side $w$ where $w=n$ or $N=kn$.
Change its horizontal circumference to the other size $m$, keeping
height $w$. Fix $\gamma>0$ small. We claim that a state $\sigma$ of
the resulting rectangle has **all** full-height strip marginals of
width at most $n-\gamma n$ accurate to $\varepsilon_n$ in consecutive
coordinates, even across the join.

Partition the horizontal circle into a motif of length $n$ repeated
$w/n$ times. A motif has a fixed large number of cells of widths much
smaller than $\gamma n$, rounded to integers. Each cell has a retained
band $A_i$ followed by a gap $B_i$. Give $B_i$ a shoulder $S_i$ in the
two adjacent retained bands. The enlarged gaps $B_i S_i$ are pairwise
disjoint and all mentioned widths are macroscopic.

First, the joint state on the retained bands is exponentially close to
the product of their marginals. Apply the first estimate of Section 1
to the chain rule for total correlation, then Pinsker's inequality.
Second, $I(B_i:(B_i S_i)^c)\le\varepsilon_n$. Thus a channel on $S_i$
can reinsert $B_i$ from the state after discarding it, to exponential
accuracy. To see this for pure $B S E$, use trace decoupling of $B E$.
An isometry of $S$ makes the vector close to a product of purifications
of $B$ and $E$ by Uhlmann's theorem. On the input $S E$ apply that
isometry, discard the first purifying factor, prepare a fresh purification
of $B$, and undo the isometry with any trace-preserving completion.
The error increases by at most a constant times a square root. The
discard-and-recover channels act on disjoint regions, so their errors
telescope. They can be chosen repeated with the motif. Average each
over vertical translations on input and output. This preserves the
error on the original invariant state.

Apply exactly the same product preparation with $m/n$ motifs. The
marginal on a consecutive strip depends only on retained bands meeting
the strip or a shoulder of an enlarged gap meeting it. All other channels
disappear under trace. With cells sufficiently short these bands and
gaps form part of a consecutive chain of length less than $n$.
It occurs on both circles. This proves the claim and also gives exact
translation invariance of $\sigma$ along $y$.

For **reduction**, $m=n$, purify $\sigma$ by $P$. Take a physical
half-strip $X$ and a slightly wider strip $V$. By purity
$$
 I(X:P)\le I(X:V^c)=S(X)+S(V)-S(V\setminus X),
$$
where the complement includes $P$. The right side depends only on
the accurate strip $V$. On the input square it is exponentially small
by Section 1. Continuity costs only polynomial factors. Do the same
for the complementary half $Y$. Then
$I(X:P)+I(Y:P)=2S(P)\le\varepsilon_n$. The largest eigenvalue of
$\sigma$ is at least $e^{-S(P)}$. Its unit eigenvector $u$ has all the
same strip estimates and its density is exactly invariant under vertical
translation. In particular, boundedly many vertical strips separated by
macroscopic gaps have exponentially small total correlation whenever
their union fits in one of the accurate strips. We will choose $\gamma$
much smaller than the gaps in these uses.

For **enlargement**, $m=N$, retain an arbitrary purification of $\sigma$,
putting its purifier in the exterior. In either case call the resulting
pure state $u$. For any box $V$ inside an accurate strip and $U\subset V$,
the same entropy identity gives the uniform tip estimate for $I(U:V^c)$
whenever $U$ tapers as in Section 1. This works even with a very large
purifier.

## 3. Independent insertions and the two seams

Let a pure state on a finite set of sites have retained regions $A,C$
and missing pieces $B_i$ with disjoint enlarged regions $S_i B_i$,
$S_i\subset AC$. There exist channels $S_i\to S_i B_i$ which, applied
simultaneously to $\rho_A\otimes\rho_C$, give squared fidelity with the
original state at least $e^{-d}$, where
$$
 \begin{aligned}
 d&=S(A)+S(C)+\sum_i[S(S_i B_i)-S(S_i)]\\
  &\le I(A:C)+\sum_i I(B_i:(S_i B_i)^c).                         \tag{4}
 \end{aligned}
$$
The difference is $\sum_i S(B_i)-S(\bigcup_i B_i)$ by purity.

**Proof.** Temporarily regularize the two input states and the states
on $S_i B_i$ by maximally mixed noise, using their corresponding
marginals on $S_i$. Put $\tau=\bigotimes_i\rho_{S_i B_i}$,
$\nu=\operatorname{Tr}_{\cup B_i}\tau$, $\xi=\rho_A\otimes\rho_C$,
and extend factors by identities. For the target vector $\psi$ consider
the scalar analytic function
$$
 f(z)=\langle\psi|\tau^{z/2}\nu^{-z/2}\xi^{z/2}|\psi\rangle.
$$
It has modulus at most one on the imaginary axis, $f(0)=1$, and
it is bounded on the closed unit strip. The derivative of
$\log |f(x)|$ at zero is the expectation
of $(\log\tau-\log\nu+\log\xi)/2$, tending to $-d/2$ as noise vanishes.
The three-lines theorem bounds this derivative above by
$\log\sup_t|f(1+it)|$. At $z=1+it$ Cauchy–Schwarz bounds
$|f(z)|^2$ by the squared norm of the row
$\langle\psi|\tau^{z/2}\nu^{-z/2}\xi^{z/2}$. This is the overlap
with the channel output. The $i$th channel sends $X$ to
$K_i(X\otimes I_{B_i})K_i^\dagger$ with
$K_i=\rho_{S_i B_i}^{z/2}(\rho_{S_i}^{-z/2}\otimes I_{B_i})$.
Indeed $\operatorname{Tr}_{B_i}(K_i^\dagger K_i)=I_{S_i}$.
Consequently $\|K_i\|_F^2=\dim S_i$, so a compactness limit removes
the regularization and attains the bound, including for singular inputs.

**Turning overlap into a cyclic join.** Let the channels be implemented
by the product $V$ of isometries with their environments retained.
Use input purifications $a,c$. If $d\le D$, project $V(a\otimes c)$ onto
$\psi$ and normalize the resulting environment vector $e$. With
$\chi=V^\dagger(\psi\otimes e)$,
$$
 |\langle a\otimes c,\chi\rangle|^2\ge e^{-D}.
$$
The largest squared Schmidt coefficient of $\chi$ across the purified
inputs is at least this large. Hence on $l$ copies the expectation
of cycling the purified $A$ inputs is at least $e^{-lD}$, by summing
the $l$th powers of the squared Schmidt coefficients. This formula also
holds for subunit $\chi$.

Take two groups of enlarged gaps, on two separated seams between $A$
and $C$. Push the cycle through the isometries by sandwiching it
between $V^{\otimes l}$ and its adjoint. On untouched sites it cycles
$A$ and fixes $C$. On each enlarged gap with its environment it is
a contraction. Factor out $F$, the physical cycle on $A$, absorbing
corrections into those contractions. Include the input purifier cycle
with the first seam. Thus
$$
 \Psi=(\psi\otimes e)^{\otimes l},\qquad
 z=\langle\Psi,F P_1 P_2\Psi\rangle\ge e^{-lD},\qquad
 R=P_1\Psi,\quad Q=P_2^\dagger F^\dagger\Psi .                   \tag{5}
$$
$P_1,P_2$ act on the respective enlarged seams and disjoint extra
systems. In particular $\langle Q,R\rangle=z$. Off the first seam
$\|O R\|\le\|O\Psi\|$, and off the second
$\|O Q\|\le\|O F^\dagger\Psi\|$ for physical tests.

For example, take $l$ identical circles of successive bands $A_i,B_i,C_i,D_i$
with gaps $B_i,D_i$. Retain the original order except for connecting
$A_{i-1}$ to $B_i$, with indices modulo $l$. This gives a single longer
circle. Choose the cycle $F$ sending $A_i$ to $A_{i+1}$. Off the first
seam the order is the original one. Off the second it is the
$F^\dagger$-permuted order. The same statement applies with several
pieces per seam as long as the change from flat bands occurs inside
the enlarged seams.

## 4. A horizontal swap with controlled vertical correlations

On the rectangle $u$ of Section 2 take a horizontal band $Y$ and narrow
buffers around its two ends, with both untouched parts and both buffers
macroscopic. In each buffer, along its midline, use a row of tapered
gaps. Divide $x$ into cells of width $\beta n$ up to rounding, with
$\beta$ small and fixed. At column $x$ the missing part $B_i$ in the
cell has half-height
$$
 b(x)=\min(h/2,\ d(x,\text{cell ends})),
$$
where $h$ is a sufficiently small fixed fraction of the cell width
and of the buffer widths. The enlarged $B_i S_i$ is the rectangle
over the cell with half-height $h$. Round at lattice edges and assign
every site once. Let $A$ be the part of $Y$ left over, $C$ the remaining
exterior, including the original purifier if any. Use identical cells
on the two midlines.

**Bound on (4).** The missing pieces have bounded cost by the tip
estimate in their rectangles. For $I(A:C)$ split $A$ into columns of
cells $G$ with vertical dividing lines in the middle of the flat parts
of the gaps. Add these $G$ around the circle and denote the earlier
ones by $P$. Along every vertical side of $G$ adjacent to $P$ take a
wedge inside $G$ of depth the minimum of $h/8$ and the distances to the
two ends of the common side. Let $W$ be their union and $U=G\setminus W$.
The chain rule and conditional information duality on a pure state give
$$
 I(G:C\mid P)\le I(U:CP)+I(W:(GP)^c).
$$
For $U$ take a shielding rectangle bounded vertically by the two
midlines and horizontally by the sides adjacent to $P$, extending a
little beyond any other side. It misses $CP$. Clearance tapers only
at the gap tips and the ends of sides adjacent to $P$. For a wedge use
a box of the height of the common side extending $h/4$ to either side
within the flat part. This lies in $GP$. It misses the opposite wedge,
so if there are two wedges the chain rule handles them separately.
All the boxes fit inside accurate vertical strips. The information
cost is bounded by Section 2, with a fixed number of cells. The same
argument works with flat bands and a macroscopic gap.

In the enlargement direction use (5) with $l=k$, taking $A$ between
the two seams and the purifier in $C$. Factor out the cycle on all of
$Y$, absorbing the difference inside the two seams. This gives a pair
on an $N$ square with overlap bounded below and the two complementary
local descriptions. Only the following reduction argument needs more.

**Two replicas in the reduction direction.** Now $u$ is pure on the
physical $n\times N$ rectangle. Put $p=u^{\otimes2}$ and let $F$ be
the swap on the flat band $Y$. In (5) with $l=2$ absorb the change
from $A$ to $Y$ within the cell contractions. Take the matrix element
on $e^{\otimes2}$. This gives a physical contraction $W$ on the buffers
such that
$$
 z=\langle Fp,Wp\rangle\ge z_0>0.                               \tag{6}
$$

We need a property of $v_0=F^\dagger Wp$ and $v'_0=W^\dagger Fp$ on
separated vertical strips. Assign each auxiliary system to a column.
For $a,c$ use two independent copies of $u$, keeping the unused spins
in their original columns as purifiers. Put each new environment in
its own cell. Before taking the matrix element on $e^{\otimes2}$ all
operations are contractions within single columns or within single
cells of columns. In particular the swap on a purifier is a product
of on-site swaps.

For two separated column sets $X_1,X_2$, consider a bound on a
possibly subnormalized marginal of the form
$$
 \rho_{12}\le C\tau_1\otimes\tau_2+E,\qquad
 \operatorname{Tr}E\le\varepsilon_n,\quad E\ge0,                 \tag{7}
$$
where the $\tau_i$ are states. Use sets which, enlarged by all relevant
cell widths, are bounded unions of strips with macroscopic gaps and
fit together into an accurate strip. The input of $V$ has this property
by Section 2. A trace-norm error gives a positive error of no larger
trace by taking its positive part. The marginal of $e$ is bounded by
$e^D$ times the marginal of $V(a\otimes c)$ on those environments,
where $D$ is the cost bound of (5). This follows
by dropping the projection onto $u$ before taking partial trace.
Tensor products of a fixed number of copies preserve (7).

Bound (7) passes through a circuit of local contractions whenever the
two backward cones remain disjoint, applying the input bound to their
initial sets. At each layer discard success requirements on the gates
missing both cones. For positive output tests this can only increase
the expectation, by $K^\dagger K\le I$. Inside each cone complete each
trace-decreasing operation to a channel by adding a failure output.
This gives product upper bounds on the two outputs, with the same $C$,
and cannot increase the trace of the positive error. Drop also the
final projection onto the environment. Thus (7) holds for both $v_0,v'_0$
and continues to hold with the same constant through any such circuit,
independently of its depth. We never divide by a success probability
at intermediate stages.

## 5. Testing a possible second state on the rectangle

The next two sections concern only reduction, from $N$ to $n$. We
use the gap on the **original** $N$ square.

### A positive local comparison

Choose a real even Schwartz kernel $g$ of integral one whose Fourier
transform is supported inside $(-\Delta,\Delta)$. On the original square
put
$$
 b_x=\int g(t)e^{itH_N}(h_x-e_N I)e^{-itH_N}\,dt .
$$
Each $b_x$ annihilates the ground vector by the spectral theorem, and
$\sum b_x=H_N-E_N I$. Thus $\sum|b_x|$ has the same ground line,
zero ground energy and gap at least $\Delta$. This is the positive
replacement of local terms used in
[the area-law argument, Proposition 4.3](https://github.com/openai/math/tree/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026).

Now compute $b_x$ with the dynamics restricted to the ball of radius
$R_0=\lfloor n^{1/10}\rfloor$ about $x$, and take its absolute value,
calling the result $a_x$. These terms are positive and uniformly bounded.
They differ from $|b_x|$ by $O(n^{-\infty})$, meaning smaller than
every inverse power. Use the locality estimate for times up to a small
multiple of $R_0$, the Schwartz tail, then square-root continuity on
the squares of the Hermitian terms. The local definition of $a_x$ makes
sense unchanged on the rectangle.

Use both replicas. Let $A$ be the sum of all $a_x$ on the rectangle,
and $G$ the sum of the exact $|b_x|$ on the $N$ square. The counterpart
of $A$ on the square differs in norm from $G$ by $O(n^{-\infty})$.
All partial sums of $A$ have expectation $O(n^{-\infty})$ on $p$ by
the accurate strips of Section 2. The vector norm of each partial sum
applied to $p$ is also negligible by positivity and its polynomial norm
bound.

For fixed bounded times all partial sums have negligible leakage over
macroscopic distances. In the argument of Section 1 each support now
meets at most $O(R_0^4)$ terms and a chain advances $O(R_0)$ per step.
A bound with polynomial prefactor and exponent
$-c\,\mathrm{distance}/R_0+C R_0^4 |t|$ suffices. In particular if
$B-C$ is supported in one band, the relative evolution
$e^{itB}e^{-itC}$ can be replaced by $e^{itB'}e^{-itC'}$ with both
generators restricted to a slightly wider band, with $o(1)$ norm error.
Indeed the left generator is the evolution of $B-C$ under $B$. Localize
each term of that difference by Duhamel's formula and integrate. This
works for boundedly many disjoint bands at fixed width fractions.

### Why a second state cannot be lifted

Partition the horizontal circle into four vertical quarters called
$A_1,B_1,C_1,D_1$ with shoulders of width $n/32$ for the gaps $B_1,D_1$,
rounding throughout. Choose a strip $J$ of width $n/32$ centrally in
$A_1$ away from both enlarged gaps. Fix $\gamma$ in Section 2 much
smaller than $1/64$. Consider a sequence of unit vectors $w\perp p$
as $n$ grows, with the following two properties.

1. The information cost on the right of (4) for these quarters is bounded.
2. For every fixed $T$, $e^{itB}w=w+o(1)$ uniformly for $|t|\le T$
   and all partial sums $B$ of $A$.

These properties are incompatible. To prove this, use (5) with $k$
copies of $w$ to rejoin the horizontal circumference into the $N$
square. Both replicas are carried along. The vectors $Q,R$ are subunit
with overlap at least a size-independent constant. Include the identity
on spectators in $G$ and in its ground projection $P$. We claim that
$$
 \langle Q,e^{itG}R\rangle=\langle Q,R\rangle+o(1)
 \quad (|t|\le T).                                             \tag{8}
$$
Use the truncated terms on the square. Remove all terms meeting a small
neighborhood of the first enlarged seam, obtaining a sum $H_0$.
The right factor $e^{itH_0}$ fixes $R$ up to $o(1)$ since in the
original coordinates this is a product of partial evolutions, disjoint
from the first contraction. The relative factor to its left can be
localized away from the second enlarged seam by the preceding paragraph.
The two evolutions in this localized product fix $Q$ up to $o(1)$ in
the permuted coordinates by the same reasoning. This proves (8).
Taking a large fixed time cutoff, then using the gap and Gaussian
averaging of arbitrarily large fixed variance, gives
$\langle Q,P R\rangle=\langle Q,R\rangle+o(1)$.

On the other hand, off the first seam $R$ still comes from one
distinguished copy of $w$. More precisely write
$R=C\widetilde w$ with $C$ a contraction supported outside $J$,
$\widetilde w=w\otimes a$ and $\widetilde p=p\otimes a$, where $a$
contains the other copies and all auxiliary systems. Write $\xi=P Q$.
The physical ground line of $G$ is unique, so the $J$ marginal of
$\xi$ agrees up to $\varepsilon_n$ with that of
$\|\xi\|\widetilde p$, by Section 2. By Uhlmann's theorem a unitary
outside $J$ takes one such purification to the other to exponential
accuracy. Consequently
$$
 |\langle Q,P R\rangle|\le
 \sup_{\|O\|\le1,\ \mathrm{supp}(O)\subset J^c}
 |\langle\widetilde w,O\widetilde p\rangle|+\varepsilon_n .
$$

This supremum tends to zero. Compress $O$ against $a$ so that it acts
only on the first rectangle outside $J$. Write
$W_s(A)=\exp(-sA^2/2)$ for the centered Gaussian window of variance $s$.
Then
$$
 \|W_s(A)O p-\langle p,O p\rangle p\|\le e^{-s\Delta^2/2}+o(1)   \tag{9}
$$
for each fixed $s$, uniformly in such $O$. Indeed $p$ is approximately
fixed by the evolution of $A$, so one can use the Gaussian average of
the **Heisenberg** evolution of $O$ on $p$. At each bounded time
restrict this evolution to the strip outside the middle half of $J$.
The same restriction of the square dynamics in the corresponding
consecutive coordinates gives the same operator, up to $o(1)$.
This uses the localized truncated terms and then the norm comparison
with $G$. Transfer the squared vector norm using the accurate strip
marginal. On the square the gap gives (9) immediately. The Gaussian
tail can be made arbitrarily small by increasing the fixed cutoff.
Equivalently, keep all spectators and add a commuting spectator penalty
$\Delta(I-|a\rangle\langle a|)$ to the generators for this test alone.
Its evolution does not spread in the physical coordinates.

Property 2 implies $W_s(A)w=w+o(1)$. Orthogonality and (9) bound the
supremum in the limit by $e^{-s\Delta^2/2}$ for every $s$. This
contradicts (8) and the positive overlap.

## 6. From a weak horizontal swap to decoupling

It remains to show why failure of a strong swap would produce the
forbidden $w$. The difficulty is to improve the overlap (6) while
preserving (7) across separated vertical strips. A single global
projection could introduce long-range correlations.

### Alternating positive filters

Fix a large integer $r$ and divide the $x$ circle into $m=K r$ intervals
by equally spaced points in the continuous circle. Here $K$ is a
sufficiently large fixed integer. Test the integer anchors against the
real intervals, so no divisibility assumption occurs. In the first
layer take vertical strips around the centers, of half-width $0.4$ spacings. In the second take strips around the
endpoints with the same half-width. A strip generator $A_i$ sums the
positive terms in both replicas centered in the strip. Its support
includes the extra radius $R_0$. Within a layer the supports are
disjoint for large $n$. On a layer $L$ apply the contraction
$$
 D_L=\prod_{i\in L} W_s(A_i),\qquad
 \delta=r^{-3},\qquad s=\delta^{-2}.
$$
It is positive. Since $|x|e^{-sx^2/2}\le\delta$, commutation within
the layer gives $\|(\sum_{i\in L}A_i)D_L\|\le m\delta$.
Also $\|(1-D_L)v\|^2\le\|v\|^2-\|D_L v\|^2$.

Alternate the two layers for $r$ pairs on both $v_0,v'_0$ from (6).
There is a pair where the total loss of squared norm through the pair
for both vectors together is at most $2/r$. Stop at its end for both,
calling the results $v,v'$. Each is within $\sqrt{2/r}$ of a vector
of first-layer energy at most $m\delta$ and itself has second-layer
energy at most $m\delta$. Each filter fixes $p$ up to $o(1)$ at fixed
$r$. The overlaps with $p$ are therefore $z+o(1),\bar z+o(1)$.

For $0\le H\le\sum_{i\in L}A_i$, the squared evolution defect on
a vector of that layer energy at most $m\delta$ is at most
$2|t|m\delta$, by $|e^{itx}-1|^2\le2|t|x$ for $x\ge0$.
Any partial sum $H$ of $A$ has an evolution approximated by **three**
such factors. Omit the terms centered within $0.2$ spacings of
endpoints. Those remaining are within $0.3$ spacings of a midpoint,
giving $H_0$ from the first layer. In $H$ keep the terms supported
entirely within $0.3$ spacings of the endpoints, giving $K_0$.
For $B=H-H_0$ this replaces $e^{itH}e^{-itH_0}$ by
$e^{itK_0}e^{-it(K_0-B)}$ as in Section 5. Both generators in the
latter expression are second-layer subsums. In finite terms, for
diameter $a$, maximal support cardinality $\ell$ and incident norm
sum bounded by $b$, choose $d$ with $20m(d+1)a\le n$. The localization
error is at most $2nNb(2\ell b)^{d+1}T^{d+2}/(d+2)!$ on the
$n\times N$ rectangle, counting the two spins of the replicas as one
site. Here $a=O(R_0)$ and $\ell,b=O(R_0^2)$, so
$d=\lfloor n^{3/5}\rfloor$ works for large $n$ at fixed $r,T$.
The factorial denominator beats every power of $n$.
For $|t|\le T$ the total defect on $v$ or $v'$ is at most
$$
 2\sqrt{2/r}+3\sqrt{2Tm\delta}+o(1).                            \tag{10}
$$
In particular the first term is paid only once, regardless of $m$.

### The cost after filtering

Each backward cone expands by $O(r/m)n$ in $x$. Choose $K$ large,
and the cell width in Section 4 small, compared with the gaps needed
in the quarter split of Section 5. For each pair of sets used in (4)
these enlarged column sets are still separated and fit in one accurate
strip, omitting part of a shoulder or a gap of macroscopic width.
Thus (7) persists, with constant independent of $r$.

The same applies to $v-\langle p,v\rangle p$ and the analogous
remainder of $v'$. Use
$|a+b\rangle\langle a+b|\le2(|a\rangle\langle a|+|b\rangle\langle b|)$
and dominate a sum of two products by four times the product of the
averages of their factors. Suppose a remainder has norm bounded below.
After normalization it still satisfies (7) with a fixed constant.
Its information cost is bounded. Indeed normalize the right side of
(7) to $\sigma$. It has $o(1)$ mutual information by entropy continuity
on $O(n^2)$ physical sites and contains the normalized remainder
marginal $\rho$ with weight $a\ge1/(C+o(1))$. The entropy-of-mixing
bounds give $a I(\rho)\le I(\sigma)+\log2$.

If the remainders failed to become small in the iterated limit, take
$r\to\infty$ and, for each $r$, a sufficiently large $n$ witnessing
this failure. Choose $n$ large enough for all estimates at time budgets
up to $r$ to have vanishing localization error. By (10) and invariance
of $p$, the normalized remainder then has both forbidden properties of
Section 5. Thus $v-zp$ and $v'-\bar z p$ can be made arbitrarily small,
first choosing $r$ large, then taking all sufficiently large $n$.

### Localizing the operator in the other direction

Use the same filter sequence on $W$ itself, one strip at a time, by
$$
 W\longmapsto \int e^{it F A_i F^\dagger} W e^{-it A_i}\,d\mu_s(t),
$$
with $\mu_s$ the centered Gaussian of variance $s$. Every map is
contractive. Since $A_i p$ is negligible, the resulting operator $M$
satisfies $Mp=Fv+o(1)$ and $M^\dagger Fp=v'+o(1)$, at fixed $r$.
Taking the adjoint changes the two generators' roles and keeps the
same chronological order of the maps.

Each conjugate generator differs from the original only near the ends
of $Y$, since the two replicas occur symmetrically. Start with buffers
strictly inside the allowed ones. For fixed $r$ there are finitely
many maps. Divide the unused macroscopic clearance among them and
truncate each Gaussian at a sufficiently large fixed time. The locality
and relative evolution estimates of Section 5 replace each operation
by one in the enlarged buffers to arbitrary precision. Thus $M$ is
approximable by a contraction on the allowed buffers. By (6) and the
polar argument in Section 1 a unitary there takes $p$ arbitrarily close
to $Fp$.

It follows that any inner horizontal band and any exterior at macroscopic
vertical separation in $u$ have joint state within $o(1)$ of the product.
This is a **trace** estimate. No conversion of this qualitative error
to an entropy bound is needed.

## 7. Closing the shorter circumference

In the vertical direction write the $N$ rows of $u$ as $k$ periods
of length $n$, each of successive bands $A_i B_i C_i D_i$ with
macroscopic gaps $B_i,D_i$ and disjoint shoulders. The decoupling of
Section 6 makes the retained marginals jointly $o(1)$ from their
product by telescoping. The individual gap-versus-exterior estimates
also give $o(1)$ trace errors in the same discard-and-recover procedure
as Section 2. Use identical purifications of the identical $A_i$
marginals, possible by vertical invariance. Let $v$ be the product of
all purified retained inputs and $V=V_B V_D$ the product of the
isometries of the two groups of channels, including the identity on
untouched systems. For a unit environment vector $e$,
$$
 \|V v-u\otimes e\|=o(1).
$$

Let $F$ cycle $A_i$ to $A_{i+1}$ together with their input purifiers,
so $Fv=v$. Conjugate **only** $V_B$ by the input and output versions
of $F$. This new preparation differs from $V$ by a unitary on the
enlarged $B$ seams and their environments, since two isometries on
the same spaces are related by an output unitary. Equally, it differs
from $FVF^\dagger$ by a unitary on the enlarged $D$ seams and their
environments. Indeed conjugation of the two disjoint isometries
factors over their disjoint shoulders, and untouched output and input
permutations cancel. There are therefore unit vectors
$$
 R=U_B(u\otimes e),\qquad Q=U_D F(u\otimes e),\qquad \|Q-R\|=o(1).
$$
Use the circles $A_{i+1} B_i C_i D_i$, now $k$ separate $n$ squares.
Away from the $B$ seams the order is the old one, and away from the
$D$ seams it is the permuted one. Choose any one of the squares.
Every small box on it missing the appropriate seam has the corresponding
$N$-square marginal up to $\varepsilon_n$ on $R$ or $Q$, since it fits
in an accurate strip of $u$. The $o(1)$ error is used **only for the
overlap**. The marginal estimates use the exact vectors on the right
sides above and the support of their respective unitaries.

## 8. The two spectral comparisons

We have now constructed two pairs, using physical systems only for
the Hamiltonian and retaining any other systems as spectators.

| Direction | Hamiltonian tested | Proposed energy $E$ | Source for local boxes |
|---|---|---|---|
| Enlargement, Sections 2–4 | $H_N$ | $k^2 E_n$ | $\omega_n$ |
| Reduction, Sections 5–7 | $H_n$ | $E_N/k^2$ | $\omega_N$ |

In either row write $G=H-EI$ and $z=\langle Q,R\rangle$. The two
vectors have norms at most one and $|z|$ is bounded below. Let
$\mathcal G(O)$ be the Gaussian average of $e^{itH}O e^{-itH}$ at
variance $s=a n$. Write $\omega$ for the source state.

For a norm-one operator $O$ on a small box, the corresponding
Heisenberg filter on the source square satisfies
$$
 \|(\mathcal G_{\rm src}(O)-\omega(O))\Omega_{\rm src}\|
 \le e^{-s\Delta^2/2}.
$$
This still holds after any time translation. For $|t|\le T=b n$
replace $\mathcal G(O)(t)$ by the operator computed in a slightly
larger box, identically on source and test squares. Truncate the
Gaussian at $b n$ and use the bounded-range locality estimate of
Section 1 for times at most $2b n$. Choose $b$ small compared with
the macroscopic clearance, and $a>0$ fixed. The enlargement and all
errors can be chosen uniformly over the unit ball of tests supported
in a box of side at most $\lambda n$ for small fixed $\lambda$.
The norm error is $\varepsilon_n$. By the local descriptions of the
two vectors, transferring the squared vector norm gives
$$
 \|(\mathcal G(O)(t)-\omega(O))R\|\le\varepsilon_n               \tag{11}
$$
when the larger box misses the first seam. For the weak join use
$\|K R\|\le\|K\Psi\|$ for a local $K$ there. The analogous bound holds
on $Q$ off the second seam. These estimates also apply to the adjoint.

For each $h_x$, at least one of the estimates applies, up to a fixed
strength factor. Put $M_x=\mathcal G(h_x)-\omega(h_x)I$. Translation
invariance gives $\sum_x M_x=G$ exactly. Thus
$$
 f(t)=\langle Q,e^{itG}R\rangle,\qquad
 f'(t)=i\sum_x\langle Q,M_x e^{itG}R\rangle .
$$
Each term is small by moving $M_x$ to the bra, or moving it past the
evolution and applying (11) at $-t$ on the ket. Summing, integrating
for $|t|\le T$ and averaging again gives
$$
 \langle Q,W_s(G)R\rangle=z+O(\varepsilon_n),\qquad
 \langle Q,W_{2s}(G)R\rangle=z+O(\varepsilon_n).                \tag{12}
$$

Set $e=E_N-k^2 E_n$ and $d=\Delta/2$. In the **reverse** row, the first
identity in (12) forces some eigenvalue $x$ within $d/k^2$ of zero,
since otherwise the operator norm is exponentially small. But
$x\ge-e/k^2$, so $e>-d$. In the **forward** row every eigenvalue
except the ground energy $e$ is now at least $e+\Delta>d$.
This is where the second comparison eliminates the possibility of
a lower competing sector.

Write $P$ for the forward ground projection with identity on spectators
and $a_0=e^{-s e^2/2}$. Equation (12) gives
$$
 a_0\langle Q,P R\rangle=z+O(\varepsilon_n),\qquad
 a_0^2\langle Q,P R\rangle=z+O(\varepsilon_n).
$$
Thus $1-a_0=O(\varepsilon_n)$ and $|e|\le\varepsilon_n$ after
adjusting the exponent. Also $\|W_s(G)-P\|\le\varepsilon_n$ and
$\langle Q,P R\rangle=z+O(\varepsilon_n)$.

Move a test $O$ by translation to a site where (11) holds. Write
$B=\mathcal G(O)-\omega_n(O)I$. Equation (11) integrated on the
right gives $\|B W_s(G)R\|\le\varepsilon_n$. Hence
$$
 |\langle Q,P B P R\rangle|\le\varepsilon_n,\qquad
 P B P=(\omega_N(O)-\omega_n(O))P.
$$
The equality uses uniqueness of the physical ground line. Divide by
the retained overlap and take the supremum over contractions on the
test region. This proves (1) in full trace norm.

## 9. From fixed multiples to all sizes

Fix $R$. Along $2^j n$ the marginals are Cauchy for every sufficiently
large base $n$ by (1) at $k=2$. For any two such bases $m,n$ compare
both sequences to the sequence at $2^j mn$. Each comparison uses
just one fixed multiplier. Therefore their limits coincide. The error
at side $n$ is bounded by the doubling tail
$\sum_{j\ge0}e^{-c2^j n}\le 2e^{-cn}$ for large $n$. In particular
the full limit $\omega_\infty(R)$ exists with an exponential rate.
No control uniform in unbounded multipliers is needed. The same
iteration on energy densities gives exponentially small **total**
energy error relative to the limiting density times $n^2$.

## 10. A single tensor on the original spins

For $q=1$ or an empty test use a product tensor. Otherwise translate
$R$ into an $r\times r$ box. Let $d=q^{|R|}$, $J=2d^2+1$ and take
$m\ge\max(2,r,\lceil\log_q J\rceil)$ large enough for Section 9 at
side $2m$. We use a variant of the projected patches and two clocks
in [Titov's construction](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md).
Keeping a short ensemble makes selection elementary. Physical records
ensure exact cancellation between different clock patterns.

**The payload.** Fold the $2m$ square into an open $m$ square as in
Section 1. A folded site contains four spins. Apply the
[finite-range polynomial PEPS theorem](../../TNLean/PEPS/Approximation/RangePolynomialPEPSClosedConstant.lean)
at dimension $q^4$ to obtain a normalized vector of open bond
$D_0\le C_0 m^{c_0}$ within $1/m$ of the folded ground vector up to
phase. It is essential here that a general bounded-range interaction
is allowed. Project the other three sheets in a product basis. Each
nonzero outcome is a $q$-letter open PEPS, since the projections act
inside the folded physical legs.

For each normalized outcome average its $R$ marginal over the
$(m-r+1)^2$ translates whose offset box fits in the payload. Their
outcome-weighted mean differs from $\omega_{2m}(R)$ by at most $2/m$
by partial trace, translation invariance and the pure-state trace
bound. By Carathéodory's theorem in real dimension $2d^2$, this very
mean uses at most $J$ outcomes, with vectors $u_j$ and weights $p_j$.
No estimate depends on a lower bound for any outcome probability.

**The tile.** Set $b=m+3$. In tile coordinates $0,\ldots,b-1$ put the
payload at $2\le x,y\le m+1$ and in the row $y=1$, $2\le x\le m+1$
put an orthogonal record in the computational basis. Together use
$$
 \sum_j\sqrt{p_j}\,|u_j\rangle|j\rangle .
$$
The records are distinct length-$m$ words on the original alphabet.
The index $j$ can be copied on internal tile edges by equality tests,
with $\sqrt{p_j}$ inserted at one fixed tile coordinate.

**The two clocks.** Each clock runs $0,\ldots,b-1$ and then either
returns to $0$ or visits $b$ once before returning to $0$. Copy the
horizontal clock vertically and the vertical clock horizontally. Every
sufficiently large $L$ admits both cyclic words, since the remainder
$L\bmod b$ can be distributed as single extra positions among
$\lfloor L/b\rfloor$ intervals. Use the first $b$ positions per interval
in both axes as the tile. Put letter $0$ on clock column $x=0$, letter
$1$ on clock row $y=0$ away from those columns, and $0$ on all other
unused sites. In particular column $x=1$ away from row $y=0$ is fixed.

An outgoing right or upper edge carries both current clock values.
The incoming pair of edges suffices to check copying and successor
rules at the current site. An additional index is idle off internal
tile edges and carries $j$ and a padded PEPS index on internal edges.
Use a unique PEPS index off internal payload edges. At the vertex use
the tensor specified by the two clock values, checking all internal
tile indices agree. Each clock value $b$ contributes a factor $1/2$.
This defines one local tensor of bond at most
$$
 D\le (b+1)^2(1+J D_0).                                        \tag{13}
$$
Its contraction is a coherent sum of normalized grid kets with coefficients
$2^{-L(k_x+k_y)}$ for $k_x,k_y$ extra positions in the two words.

**Cross terms.** Different horizontal clocks have different zero sets.
At a column zero only in the first grid and a zero row of the second
grid outside the test the letters are $0,1$. Exchange the grids if
needed. If only the vertical clocks differ use a row zero only in the
first and a common clock column of value $1$ outside the test. The
letters are $1,0$. Each needed line type occurs at least $L/(b+1)$
times. Thus all cross terms vanish on tracing the exterior, including
for the empty test. The ket is nonzero and the normalized marginal
is the mixture with the squared coefficients as weights.

**The actual limit.** Each clock word has at least $k_0=L\bmod b$
extra positions. Relative to one minimal word all nonminimal words
together have squared weight at most $(b+1)2^L4^{-L}$, by counting
the initial state and all step choices. The directions factor. On
minimal grids at most $b-1$ extra lines per axis occur. The proportion
of translates within distance $r$ of one tends to zero. Every ordinary
phase pair has limiting frequency $1/b^2$, uniformly in the minimal
grids, and off the exceptional lines the local state is that of the
periodic product of tiles at that phase. Translation invariance thus
gives convergence to the uniform phase average, including phases
straddling tile boundaries.

A fraction $\theta=(m-r+1)^2/b^2$ of phases see the chosen ensemble
average. Other phases cost at most two. The limiting distance is at most
$$
 2e^{-2cm}+2/m+2(1-\theta)\le 2e^{-2cm}+(4r+10)/m.
$$
Choosing $m=O(1/\epsilon)$ sufficiently large proves the polynomial
claim by (13). One may take $c_0$ to be the explicit
`rangePEPSBondExponent` at site dimension $q^4$, folded range,
folded strength and gap $\Delta$. The doubling estimate alone
determines how large $2m$ has to be, using uniform parameters and the
fixed threshold $n_0$. No threshold for unbounded $k$ enters.

If one wants only existence assuming convergence, take
an exact $m$-square marginal in a sufficiently large volume, decompose
it into pure states and use the same ensemble selection. A basis
configuration copied throughout the payload with its coefficient
inserted at one site gives an exact bond bound $D_0\le q^{m^2}$.
This last argument needs no convergence rate or spectral assumption.

## A noncommuting example with a gap visible by hand

Take spins $\sigma_i=\pm1$ and $t=1/8$ on a square torus of side
$L\ge3$. Let $\pi$ be proportional to
$\prod_{\langle i,j\rangle}(1+t\sigma_i\sigma_j)$ and let
$\Omega(\sigma)=\sqrt{\pi(\sigma)}$. Given the four neighbours
$a$ of a site $i$, set $\phi_a(s)=\sqrt{\pi(\sigma_i=s\mid a)}$.
Use the same local term at every site, the projector
$I-|\phi_a\rangle\langle\phi_a|$ on the center, controlled diagonally
by the four neighbours.

Conjugating by the diagonal matrix of $\sqrt{\pi}$ turns this into
$I-T_i$ where $T_i$ resamples the center conditionally. The only
jointly fixed functions are constants, since both spin choices have
positive conditional probability. Neighbouring resamplings do not
commute. For $f=\sigma_i$, $T_iT_j f=T_i f$ depends strictly on
$\sigma_j$, whereas $T_j T_i f$ is independent of $\sigma_j$.

For a nonconstant eigenfunction of the average update, take a pair
of configurations attaining the largest one-spin difference of the
function. Couple both updates using the same site and uniform random
number. Updating the differing site removes the difference. At each
of its four neighbours at most one new difference appears, with
probability at most $t$. Indeed changing one neighbour changes the
probability of $+1$ by at most $t$, as follows from the conditional
mean $\tanh(\operatorname{arctanh}(t)\sum a_j)$. All other updates
leave one difference. Thus the modulus of the eigenvalue is at most
$1-(1-4t)/L^2$ by telescoping the function along spin flips. The
Hamiltonian has gap at least $1-4t=1/2$.

There is even an exact tensor in this example. Write
$\sqrt{1+tss'}=a+bss'$ with $a,b>0$, and assign the two components
$(\sqrt a,s\sqrt b)$ to each half edge at spin $s$. The product of
the four components at a vertex is the tensor of bond two. The
periodic contraction gives the desired amplitudes. Its nearest-neighbour
marginals vary with size, as can be checked by the finite sums in
[the example script](check-square-comparison.py).

## Proof map

The [Lean modules](../../TNLean/PEPS/Approximation/Cover) use namespace
`TNLean.PEPS.TorusCover`. The following are finite mathematical
statements with their own hypotheses.

| Sections | Verified content | Declarations |
|---|---|---|
| 3 | Entropy identity, estimate and exact-input simultaneous insertion for any finite list of disjoint pieces | `Split.recoveryCost_eq`, `Split.recoveryCost_le`, `Split.exists_preparation` |
| 3 | Quantitative cyclic overlap from a product input | `cycleOverlap_eq`, `cycleOverlap_of_preparation` |
| 5 | Amplitude under a split evolution, suppression of transitions, quantitative lift obstruction via supported Uhlmann | `SplitEvolution.ground_detected`, `small_transition`, `AgreesOn.lift_bound`, `sector_transfer` |
| 6 | Positive partial evolution, commuting layer energy, common stopping time and the three-factor estimate (10) given the localization error | `partial_evolution`, `IsLayer.output_energy`, `exists_filtered_pair`, `Filtered.three_evolutions` |
| 6 | Periodic strip geometry at every circumference, Lieb–Robinson error for all partial Hamiltonians and the prescribed-precision bound | `torusCover`, `StripCover.factorize`, `exists_stable_torus_pair`, `torus_pair_at_precision` |
| 8 | Transfer of local norm estimates across a contraction, Gaussian filtering and full trace duality | `AgreesOn.local_action`, `witness_of_filtered_terms`, `Witness.filtered_test`, `Witness.marginal_comparison` |
| 8 | Integrating complementary estimates, spectral location, isolation by two variances, reverse estimate and comparison | `amplitude_evolution_le`, `Witness.spectrum_near`, `Witness.energy_bound`, `Witness.no_drop`, `Witness.comparison` |
| 9 | Common limit from doubling and each fixed multiple, and consequences of a one-sided comparison | `common_limit`, `CoverBounds.of_doubling` |

The translation from a given Hamiltonian to these hypotheses remains
a written argument. In particular, the variable collars, the geometric
joins and their information control, the local comparison of different
tori, and the single-tensor assembly are not claimed as Lean
results here. The cited cell and open-square theorems are independent
inputs. To run the finite checks use
`python3 docs/new-results/check-square-comparison.py`.
