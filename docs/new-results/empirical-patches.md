# Can one use a very large sample at polynomial bond cost?

**Yes for the extraction step, with a proposed application to arbitrary
local accumulation points.** The patch theorem in §2 is proved in Lean.
The uniform compression argument in §3 is a mathematical argument for
review. It adapts the open-square construction to an interior output
patch. The application in §4 uses this additional argument.

## 1. The two length scales

Fix a finite labelled set $W$ in a square of side $r\ge1$. In
[Question 9 of Cirac, Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15)
the trial state must be the pure periodic contraction of **one**
translation-invariant tensor. At fixed $W$ and accuracy the tensor
cannot depend on the output side $L$. We use the full trace norm.

There is another size, the side $N$ of the ground state used as a sample.
Let $\tau_N$ be its marginal on $W$. [Titov, Sections 2–4](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md)
gives an exponential bond at any chosen accumulation point. For nearest
neighbors his polynomial bound compares to an even sample of side $2m$
at cost polynomial in $m$. To infer polynomial accuracy at the limit that
way one needs a sufficiently fast approach to the limit.

**Proposed uniform comparison.** Fix the site dimension $q\ge2$, support
diameter, interaction strength per site, and a lower bound $\Delta>0$
on the spectral gap. Let $N$ range over square tori with a unique gapped
ground line and translation-invariant ground density. Finite-range
translated interactions with a unique ground line have this invariance.
For every sufficiently large integer $t$ and **every** $N\ge C t^4$ there
is a single tensor $a$ of physical dimension $q$ and bond $\le C t^c$
such that its normalized pure contraction is defined for all sufficiently
large $L$ and
$$
  \rho_{a,L}(W)\ \longrightarrow\ \eta,\qquad
  \|\eta-\tau_N\|_1\le C/t .                                      \tag{1}
$$
The constants may depend on the fixed data and $W$. The tensor may
depend on the chosen sample. The same cost works for all sample sizes
above the threshold, including odd sizes.

Thus if $\tau_*$ is **any one** accumulation point, take $t$ of order
$1/\epsilon$ and then take a sample as far out on its subsequence as
necessary to achieve $\|\tau_N-\tau_*\|_1\le\epsilon/2$. Equation (1)
gives a polynomial bond for $\tau_*$. If the full sequence converges,
the limit of the actual errors $\|\rho_{a,L}(W)-\tau_L\|_1$ is at most
$\epsilon$. No rate of convergence enters this implication. The argument
makes no assertion that a specified unperturbed interaction has convergent
marginals. If two distinct limit points exist, targeting one of them does
not in itself track both with a single tensor.

**Why the sample size can disappear.** Keep just an $m\times m$ patch,
with $t^4\le m<2t^4$. Suppose a matrix $\sigma$ approximates its reduced
state $\rho$ to trace norm $1/8$ and has low-bond columns. A column need
not be a typical pure sample. Even the squared column weights of $\rho$
see $\rho^2$, which can put enormous relative weight on a rare event.
Before selecting a column we suppress atypical **empirical counts**.
An entropy bound pays for the size of the remaining signal, locality
limits the disturbance caused by later filters, and interpolation makes
these sharp filters cheap as tensors.

### A small example

A count $K=P+Q$ of two disjoint orthogonal projectors has outcomes
$0,1,2$. Write $G(z)=(I+(z-1)P)(I+(z-1)Q)$. On count $j$ this acts by
$z^j$, with $0^0=1$. The projector onto exactly one success is
$(G(1)-G(-1))/2$. On the three counts this gives $0,1,0$. More
generally three values of $z$ suffice even for a polynomial of degree a
million.

For the selection issue, take the diagonal distribution with mass $1/8$
on one bad word and total mass $7/8$ spread uniformly over 64 good words.
Its bad fraction under **squared** column weights is
$64/(64+49)>1/2$. A trace estimate on the input alone would miss that
bias. The proof compares residuals to the surviving squared weight after
filtering.

There is also an [exact rational check](check-empirical-patches.py).
Take the singlet $v=(|01\rangle-|10\rangle)/\sqrt2$ and two choices of
a one-site probe, the projectors onto $|1\rangle$ and
$(3|0\rangle+4|1\rangle)/5$. For each choice count both sites and set
$Y=(K-I)/4$. The filters $(I-Y^2)^{64}$ do not commute. Both fix $v$,
and the first multiplies $|00\rangle$ by $(15/16)^{64}$. Start with
$vv^*+|00\rangle(\langle01|-\langle10|)/16$ and apply both filters on
the left. For the normalized column labelled $01$, the average of the
two one-site states is within $1/250$ of $I/2$ in full trace norm.
Run `python3 -S docs/new-results/check-empirical-patches.py` to check
the interpolation, the estimate and the disjoint coloring below.

## 2. A pure patch from a coarse operator approximation

Here is the finite result. An ambient system has local dimension $d$,
a unique normalized ground state $\Omega$, gap $\delta>0$, interaction
terms of arity at most $k$, and
$\sum_{Z\ni x}\|h_Z\|\le J$. Take a labelled $m\times m$ set of its
sites and write $\rho$ for the reduced state there. The ambient space
can be arbitrarily large. Suppose

* $S(\rho)\le Hm$ for a fixed $H>0$ in natural units,
* $\|\sigma-\rho\|_1\le1/8$ and every computational column of $\sigma$
  has an exact open-square PEPS representation with bond at most $D$,
* a bijection identifies the $d$ letters at each site with pairs from a
  $q$-letter alphabet and an auxiliary alphabet. Observing only the first
  letter gives the same state $\tau$ on every interior placement of $W$.

For all large enough $t$ and $m\ge\max(2r,t^4)$ there exists one
normalized ket $v$ on the $q$-letter open square whose mean interior
marginal satisfies
$$
    \left\|\frac1{(m-r+1)^2}
      \sum_{a\in\{0,\ldots,m-r\}^2}\rho_v(a+W)-\tau\right\|_1
     \le \frac{C_W}{t},\qquad
    D_v\le D\left[(m^2+1)(d^2)^{\lfloor r^2/2\rfloor}\right]^p.    \tag{2}
$$
The integer $p$ depends only on $W,q,r$. The threshold on $t$ depends
on $p,r,k,J,\delta$. The numerator $C_W$ also uses $H$. All placements
are identified by their labels. The mean is **inside** the norm.
The matrix $\sigma$ may be non-Hermitian. A paired-letter operator
tensor network of bond $D$ suffices, by fixing one letter at each site.

### Counts and their variance

Take spectral projectors of the two Hermitian parts of every matrix unit
on the labelled test. They are a finite collection of probes. If
$|\operatorname{Tr} PM|\le u$ for each probe, then $\|M\|_1\le C u$.
Indeed the spectral expansions bound every entry of $M$, and expanding
$M$ in matrix units gives the trace-norm bound.

Group all anchors by their two residues modulo $r$. The full $r\times r$
squares within a color are disjoint. Fix one probe and one color.
Place the probe at every anchor in the color, tensored with the identity
on extra letters and other sites. For the sum $K$ of these commuting
projections let
$$
    Y=\frac{K-\operatorname{Tr}(\rho K)I}{2m^2}.
$$
The same denominator for every color allows incomplete colors at the
edge. We have $\|Y\|\le1$. There are $p$ such observables in total.

Use the same $Y$ on the ambient system by tensoring with the identity.
The centered vector $Y\Omega$ is orthogonal to the ground space, so
$$
  2\delta\operatorname{Tr}(\rho Y^2)
    \le \langle\Omega,[Y,[H_{\rm amb},Y]]\Omega\rangle .
$$
For each term $h_Z$ keep in $Y$ only the summands meeting $Z$, dropping
the scalar. The near part $Y_Z$ commutes with $Y$ and has norm at most
$k/(2m^2)$. The far part commutes with $h_Z$, hence both copies of $Y$
in the double commutator may be replaced by $Y_Z$. The term costs
at most $4\|Y_Z\|^2\|h_Z\|$. Only terms touching the patch enter, of
total norm at most $Jm^2$. In particular
$$
   \operatorname{Tr}(\rho Y^2)\le V/m^2,\qquad V=2k^2J/\delta       \tag{3}
$$
with room to spare. This calculation needs only the gap of the full
Hamiltonian. No assumption on correlations of disconnected regions is
used.

### Why incompatible tests can be filtered in succession

Say $X$ has shift at most $b$ for $Y$ if $P_x X P_y=0$ whenever the
spectral levels of $Y$ satisfy $|x-y|>b$. Sums keep a common bound,
and products add bounds by inserting the identity between factors.

A summand $X$ of another count meets at most $r^2$ blocks of the first
color. Write $Y=N+F$ with $N$ their scaled sum. Then $[N,Y]=0$,
$[F,X]=0$ and $\|N\|\le r^2/(2m^2)$. For $B=P_x X P_y$ we obtain
$(x-y)B=NB-BN$. Thus $X$ has shift at most $r^2/m^2$. The whole other
centered observable has the same bound.

Put $b=r^2/m^2$, $n=mt^2$, $u=(2H+1)/t$ and apply the $p$ contractions
$F_i=(I-Y_i^2)^n$ in any fixed order. Write $T$ for their product.
After the $i$th test is filtered, every subsequent filter can shift it
by at most $2nb$. Since $2pnb\le u$, a component ending at $|Y_i|>2u$
must already have been at $|Y_i|>u$ immediately after $F_i$. There
the filter norm is at most $\exp(-nu^2)$. With $Q_i$ the spectral
projector for $|Y_i|>2u$,
$$
   \|Q_i T\|\le e^{-nu^2}.                                          \tag{4}
$$

### Why there is enough weight to select a column

By functional calculus $(I-F_i)^2\le nY_i^2$. Apply Hilbert–Schmidt
Cauchy–Schwarz to $(I-F_i)\sqrt\rho\,\sqrt\rho$ and telescope through
the contractions. Equation (3) gives
$$
  \|T\sigma-\rho\|_1\le1/8+p\sqrt{nV/m^2}\le1/4 .
$$
The spectral subspace of $\rho$ with eigenvalues at least $e^{-4Hm}$
has rank at most $e^{4Hm}$ and weight at least $3/4$, by the entropy
bound. Pairing its projection with $M=T\sigma$ gives absolute trace at
least $1/2$, so $\|M\|_{\rm HS}^2\ge e^{-4Hm}/4$. Since
$\|\sigma\|_{\rm HS}\le2$, (4) gives
$$
  \sum_i\|Q_i M\|_{\rm HS}^2\le 4p e^{-2nu^2}
                                 \le u^2\|M\|_{\rm HS}^2.           \tag{5}
$$
For the scalar estimates above it suffices to take
$t\ge\max(1,2pr^2,8p\sqrt V,4\sqrt p)$.
Indeed $4Hm-2nu^2\le-m$ and $e^{-m}\le1/m$.

Sum (5) by columns. Some nonzero column $v'$ has
$\|Q_i v'\|\le u\|v'\|$ for all $i$, hence
$\|Y_i v'\|\le3u\|v'\|$. Resolve the extra letters of this column in the
product basis. The tests act as the identity there, so the squared norms
of the residuals add over outcomes. Select a single nonzero outcome and
normalize. For the resulting first-letter ket $v$ the residuals are at
most $3\sqrt p\,u$ each. Cauchy–Schwarz bounds the errors on the raw
counts by $6m^2\sqrt p\,u$. Sum over colors and divide by $(m-r+1)^2$.
Since $m^2/(m-r+1)^2\le4$, tomography gives (2).

### Exact cost of the filters

For a color with $h$ blocks, every function of $K=\sum_j P_j$ is an
exact linear combination of $h+1$ products
$$
          \prod_{j=1}^h (I+(z-1)P_j),\qquad z=0,\ldots,h .
$$
On the integer counts each product gives $z^k$. The coefficients are
found by Vandermonde inversion. The formalization proves this by
conditioning on the two outcomes of the next projector. There is no
conditioning-number or precision assertion.

Vectorize each product with the input and output letters at the same
vertex. Order each block on its nearest-neighbor snake, with singleton
identity gates on uncovered sites. One block needs bond at most
$(d^2)^{\lfloor r^2/2\rfloor}$, and blocks share no path edges. Direct
sum on the connected graph adds their interpolation channels, at most
$m^2+1$ including singleton paths with zero projector. Applying the
resulting operator tensor to a PEPS pairs the two virtual indices.
The $p$ filters multiply these costs. Fixing all unwanted letters and
normalizing at one vertex preserve the bound. This proves (2).

## 3. Uniform local compression, a proposed proof

The ordinary global approximation at side $N$ gives a bond polynomial
in $N$. Here one needs a bound polynomial in the **output** side $m$,
even for $N$ arbitrarily large. We explain the changes in the proof of
the [polynomial PEPS preprint, Sections 3–8](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026),
denoted by P below. We use its finite-dimensional compression and
local repainting lemmas, and the uniform finite-domain inputs of the
[area law preprint](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026).
Numbered results prefixed by P refer to the former.

**Claim.** In a finite open square with a unique ground line, uniform
positive gap, fixed site dimension, fixed finite range and bounded
sitewise interaction strength, let $B$ be a dyadic square of side $m$
with distance at least $C_0m$ from the boundary. Only the side has to be
a power of two. For all sufficiently large $m$ the reduced density
$\rho_B$ admits a paired-letter operator tensor on $B$ of bond
$m^{O(1)}$ with trace-norm error at most $1/8$, uniformly in the
ambient square. All sites of $B$ keep their actual output locations.

The only required accuracies in this construction are fixed powers
of $m$. The two places to check are uniformity of the information
bounds and the total number of gates involving each party.

### 3.1 The local inputs at precision set by the patch

First combine interactions on identical supports. The number of
possible bounded-diameter supports through a site is bounded, and
their norms are bounded. Take Hermitian parts if necessary.

* **Coarse collars and conditional information.** P Proposition 3.1
  uses the finite-domain collar and amplification results with the
  cut equal to the whole domain. Their constants are uniform in that
  domain and allow fixed finite range, as detailed in P Appendix A.
  Its proof gives the coarse estimate at the local geometric scale.
  P Lemma 3.2 then bounds conditional information of a cell of side
  $s$ by $C(1+\log s)^K$. The conditioning can be any union of other
  whole cells. The exterior only needs a fixed positive fractional
  clearance from the cell.
* **Angular separation.** In P Proposition 3.4 replace $L$ by $m$ in
  the length and accuracy parameters. For the pairs needed here the
  first set $X$ has diameter $O(n)$ at a scale $n\le C_1m$. Enlarge
  the exterior $E$ at the outset by every physical site outside a
  square of side $C_2m$ about any point of $X$. Take $C_2$ large
  enough that the new points satisfy the same separation (P 3.18),
  whose right side is at most a fixed multiple of $n$. An empty
  first set is immediate. At the end discard the added sites by data
  processing.
* In the annulus induction (P 3.19–3.23) retain this same enlarged
  exterior throughout. The cell additions have the same conditional
  bound. At each reset the region $R$ and the intervening buffer
  $Q=(R\cup C)^c$ are now of size $O(m^2)$, even though $C$ may
  contain most of the ambient domain. Indeed $R$ is built from cells
  meeting an $O(n)$ enlargement of $X$, and $C$ includes the added
  exterior. The endpoints $Z_R$ of terms crossing $R$ also have
  cardinality $O(m^2)$, and the sum of the norms of these terms is
  $O(m^2)$.
* **Localizing the reset.** In P Lemma 3.3 the initial two-copy
  overlap controls the inverse normalization by $\exp(2b)$ when the
  mutual information is at most $b$. Put
  $B_*=1+b+\log m$. The Gaussian energy filter and time truncation
  use times $O(B_*)$ and error $\le C e^{-10b}m^{-s_*}$ for any
  required fixed $s_*$. They use only the full gap. In the locality
  step one must avoid counting all sites of $C$. In P 3.11 the
  commutator with a one-site operator at $y$ costs
  $C|S|\|A\|\exp(v|t|-\mu\,\mathrm{dist}(S,y))$ for an initial
  operator on $S$. The estimate is unchanged up to constants for
  bounded range, by the same interaction-chain expansion. Telescope
  the single-site averages outside the $\ell$-neighborhood. Summing
  the exponential first around each site of $S$ costs at most
  $C|S|e^{-\mu\ell/2}$ by square-lattice volume growth. Thus the
  localization error for the buffer contraction is at most
  $C m^4 e^{v|t|-\mu\ell/2}$. For the generator of the difference
  evolution sum the same estimate term by term over the crossing
  terms, then integrate over time. This costs at most
  $C m^4(1+|t|)e^{v|t|-\mu\ell/2}$. Taking $\ell$ a sufficiently
  large multiple of $B_*$ proves P 3.13 with $m$ in the accuracy.
  The support test for the retained cores loses at most the fixed
  interaction diameter in place of one lattice step. The polar
  unitary estimate is dimension free. Conditional entropy continuity
  uses the dimension of the **first** core only, with logarithm
  $O(m^2)$. This proves the required reset with $m^{-p'}$ error.
  The inequality $C(1+\log s)^K+C'\log m<c_*s$ holds throughout
  $s\ge D_0\log m$ for $D_0$ large and then $m$ large. This closes
  the induction with a logarithmic minimum separation.
* **Adaptive small-patch constraints.** In P Proposition 4.1 use
  radii up to $B_0\log m$ and regulator exponent $R_0\log m$.
  In its energy estimate, space the selected radii by a fixed integer
  greater than the interaction diameter. There are still
  $\Theta(u)$ radii in $[u,2u]$ when $u$ is larger than a fixed
  constant. Smaller squares can use the whole local space. Each term
  crosses at most one selected radius. For a crossing term expand on
  its inside support in at most $d^{2k}$ matrix units, with coefficient
  operators of norm bounded by the term norm. The crossing terms at
  a given radius have total norm $O(1+u)$ by the sitewise bound in
  the fixed-width boundary strip. Hence the estimate replacing
  P 4.15 is $C(1+u)\sum_j a_j^2=O(\kappa^2)$ for equal weights of
  sum $\kappa$, just as needed. Choose $\kappa$ small depending on the
  fixed data. The area law gives the rank of the fixed-weight
  subspaces used in P 4.19. The rest of the variational and nesting
  argument uses no ambient dimension bound. This gives P 6.2 at
  error $m^{-60}$ and polynomial total inside rank. In particular
  it allows a superposition of different inner radii.

### 3.2 Only refine where a physical output will be kept

Use the encoded frames of P Definition 6.1. A frame assigns every
physical register to a party. At each true junction of at least three
owners it may also encode a small square, with a tag at an incident
party. The encoding $K$ is a contraction with $K^\dagger K$ the
adaptive projection. Outer footprints are disjoint. The reference is
the encoded full ground vector. A private party can hold a very large
space. The cost comes from changes linking *different* parties.

Use the individual square repainting in P Sections 7.2–7.5. We recall the
properties of that local step to specify exactly where the schedule
can be truncated.

1. At scale $n$ the starting label on the square is constant.
   Neighboring $n$-squares have their old parent or their new child
   labels. Equalities between labels are allowed. A small square
   ($n\le K_0D_0\log m$) uses the patch covers of P §7.5. A large
   square uses the central birth, four edge constructions and point
   treatments. The frame before and after changes only this square
   and the incident junctions. A junction hole has inner radius
   $h_n=\epsilon_0\min(n,D_0\log m)$ and outer radius $2h_n$.
   The same rule picks a tag owner from the actual incident labels
   whenever the guide is unchanged.
2. There is an absolute fixed $B_1>2$ so that the local geometry
   used in a repainting lies in a $B_1 n$ neighborhood. This includes
   all changed registers, point treatments, footprints for P Lemma 6.3
   and the inside of each exchange lens. The separation tests of
   P Lemmas 6.5 and 6.6 concern a first region of diameter $O(n)$
   in this neighborhood and an arbitrary exterior. Enlarge $B_1$
   so that all points farther out automatically meet the required
   clearance, which is at most a constant times $n$. In these
   lemmas a private contraction may also use distant registers of
   the same party. Only the participating owner labels matter.
   Outside holes enter the exterior in the separation test, never
   an extra gate just because they exist. These facts follow from
   the supports in P 6.9–6.16 and the scaled bands and covers of
   P Sections 7.2–7.5.
3. There are boundedly many linked gates in a repainting, with the
   product and bipartite-resource expansions of P §6. Its reference
   error is $O(m^{-20})$ with the inputs of §3.1. The same facts hold
   for resizing a junction hole while keeping its guide fixed.

Put $B=[0,m)^2$ in cell coordinates and use cell centers. Fix an
integer $C>10 B_1$ and let
$$
    A_n=[-Cn,m+Cn)^2,\qquad n=m,m/2,\ldots,1 .
$$
Choose the initial physical margin larger than $(C+4 B_1)m$.
Start one private root holding the whole main sample, with a uniform
guide and no holes. At the first level repaint the $m$-squares of
$A_m$ one at a time. This is a bounded number of squares. The old
labels are all the root label. This coalescence causes no difficulty
in the templates. There is no exterior placeholder with physical
data to transfer.

On going from $2n$ to $n$, resize the holes whose centers lie within
$3B_1 n$ of $A_n$, one at a time, to the new radius. Repaint just
the $n$-squares of $A_n$. Leave the other regions and their tags at
their current parties. Retire auxiliary sheets as in P §7.6.

Here is the local invariant. At the end of level $2n$ the guide in
$A_{2n}$ consists of the $2n$-squares with their own labels, with
the level-$2n$ hole rule at all interior junctions. Every working
neighborhood at the next level is inside this region with a margin,
since $A_n$ has clearance $Cn$ there. During the resizes the old and
new radii differ by a factor of at most two. They differ only on the
small scales covered by the resizing argument in P §7.5. Distinct
old junctions in the working region have spacing at least $2n$.
Where resizing stops, unchanged holes are outside the subsequent
repainting neighborhoods. A hole first left behind at a transition
to scale $s$ has center farther than $3B_1s$ from $A_s$ and outer
radius at most $4\epsilon_0s$. Since the active boxes are nested,
it cannot intersect a later working neighborhood, including the next
resize zone. The same check applies to auxiliary footprints, which
stay on their own sheets. Thus a current repainting sees exactly
the local input of the uniform step. At the end every interior
junction in $A_n$ has had all its incident labels updated. This proves
the invariant by induction. It also proves disjointness of the
untouched footprints needed in P Lemma 6.3.

A genuine party of side $n$ can participate on creation and during
the next refinement. Portions of its memory may remain forever, but
all subsequent operations are confined to the interior just verified.
There are boundedly many relevant squares and junctions within
$O(n)$ of its address at these two scales. The initial root is used
only at the first level. It can be given one address of scale $2m$.
Each temporary party is used at one square. Thus every party has
bounded **total** linked participation. The number of squares,
junctions and auxiliary sheets is
$O(\sum_n(m/n+2C)^2)=O(m^2)$. Every link connects comparable adjacent
or equal scales at distance $O(n)$.

### 3.3 Read out only the patch

At scale one, $2\epsilon_0<1/2$ keeps every remaining local hole
off cell centers. All sites of $B$ are raw unit-party outputs.
Frozen main holes can persist outside $B$. Their effect on the main
reference is a contraction $K$ on the discarded registers only.
The reference reduced matrix is dominated by $\rho_B$ in positive
order, since $K^\dagger K\le I$. Thus its trace-norm error is its
trace loss, $O(m^2 m^{-60})$ by the product estimate for the holes.
The frozen auxiliary norms have the same total-loss bound.
Telescoping the reference errors through the contractive steps adds
$O(m^2 m^{-20})$ to the vector error and at most twice that to the
density error, also after discarding all unused outputs.

Apply P Theorem 5.2 at scale parameter $m$, keeping only the patch
outputs. Its hypotheses are polynomially many parties and changes,
bounded participants per change and bounded lifetime participation,
the resource expansions above, product initialization across parties,
and polynomial physical output dimension per party. The theorem
permits unrestricted private dimensions and source Schmidt ranks.
It gives trace error at most $m^{-2}$, polynomial link dimensions
and bounded degree. In particular we have total error at most $1/8$
for large $m$. This use of the density conclusion precedes the final
pure-column argument of the global preprint.

Route each link horizontally and then vertically at the dyadic
addresses of P 7.11. Translating the origin by $Cm$ preserves the
two-adic row and column argument of P Lemma 8.2 for scales at most
$m$. Alternatively, use signed coordinates with the origin at the
patch corner. At scale $2^j>1$ the midpoint coordinate has two-adic
valuation $j-1$, and a given edge sees boundedly many possible anchors
at that scale. Unit links add bounded congestion and the root adds
only boundedly many links. All paths fit in a square of side $O(m)$.
Reflect each coordinate into $[0,m-1]$ by the triangular wave of
period $2(m-1)$ fixing those $m$ coordinates. This preserves adjacency
and multiplies congestion by a fixed factor because the starting
domain has side $O(m)$. The physical outputs do not move. Pair the
input and output letters locally. Grouping the indices traversing
each edge proves the claimed polynomial bond.

## 4. From a sample to every sufficiently large output torus

Here are the remaining two changes of geometry in (1). They also
explain why the patch in §2 keeps its extra letters until selection.

### Folding, including an odd sample side

For even $N$ put $M=N$. For odd $N$ add a row and a column to make
$M=N+1$, retaining all original terms on their original coordinates
and giving each new site a decoupled one-dimensional ground line
with excitation energy $\Delta$. The joint ground line is unique
with gap at least $\Delta$. On the $M$-torus an original periodic
step can now cost two steps, so the diameter bound changes by at most
a constant factor.

Fold each coordinate by $x\mapsto\min(x,M-1-x)$. Every resulting
site in the open square of side $M/2$ has four original letters,
so $d=q^4$. Adjacent sites become adjacent or coincide. Arity and
range stay bounded and the local strength is bounded by the sum of
the four initial site budgets. This is a unitary regrouping. For
$N\ge C t^4$ with $C$ sufficiently large, choose an interior patch
of side the least dyadic $m\ge t^4$ with the required margin.
Its first sheet has both original coordinates in $[0,M/2)$ and
contains no pinned sites. Translation invariance gives its exact
marginal $\tau_N$ at every interior placement.

Apply the finite-domain area law to the patch of **all four sheets**
in the folded square. Its boundary has length $O(m)$, as required.
Use §3 to supply the approximate operator there. Section 2 now yields
a pure patch with one original $q$-letter spin per site, of bond
polynomial in $m$ and with error $O_W(1/t)$ in its mean interior
marginal. One need not estimate the entropy of a single sheet by
that of the four together.

### Repeating a single tensor

We give the clock construction for completeness. It uses the
two-coordinate idea in [Titov, §4](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md)
with disjoint physical witnesses and a guard. A Lean proof of this
step is in [the periodic patch development](https://github.com/LionSR/TNLean/pull/11735).

Put $b=m+r+2$. On each axis use a cyclic word with readings
$0,\ldots,b-1$ in order, returning to zero either directly or after
one extra reading $b$. Phases below $r$ are guards. Phase $r$ marks
a line, phase $r+1$ is blank, and the next $m$ phases are the patch.
Use the tensor of the normalized open patch on every pair of patch
intervals. Outside patches output $1$ on a marked row except where
the column is marked, and $0$ elsewhere.

Carry a pair of readings and a data index on every edge. At each
vertex the two outgoing pairs agree. The horizontal reading copies
from below and advances from the left. The vertical reading copies
from the left and advances from below. Require unused outgoing data
indices to be a fixed default, ignore absent predecessors at patch
starts and pad smaller patch bonds by zero. This gives one
translation-invariant tensor with bond at most $(b+1)^2D_v$.
Multiply it locally by $(b+1)^{-1}$ for each extra reading there.
The contraction sums unit patch-product kets with coefficients
$(b+1)^{-L(e_x+e_y)}$, where $e_x,e_y$ count the extra lines.

Every $L\ge b^2$ admits a clock. Indeed $L=ab+s$ with $s<b$,
and $s$ of the $a$ intervals can be extended. Marked positions
determine a word. If horizontal words differ, choose a column
marked only in one branch, and in the other branch a marked row.
The two physical letters at their intersection are $0$ and $1$.
If only the vertical words differ, use a row marked in just one
branch and a common blank column. There are at least $L/(b+1)$
choices of the second line. For fixed $W$ and large $L$ one
witness lies outside the test. This includes the empty test.
Consequently the coherent contraction is nonzero, and every cross
term vanishes in the reduced state.

In the resulting diagonal average the two words have independent
weights proportional to $(b+1)^{-2Le}$. The least possible $e$ is
$s=L\bmod b$. The total weight of all nonminimal words relative to
one minimal word is at most $(b+1)^L(b+1)^{-2L}$. By rotation
invariance the probability of an extra reading at one anchor is
at most $b/L+(b+1)^{-L}$, and all regular phases are equiprobable
conditional on being regular. A reset cannot reach a marked or
patch phase in fewer than $r$ steps. Thus the local data depend on
the two starting phases only. As $L$ tends to infinity the marginal
converges to the uniform regular phase average. There are
$(m-r+1)^2$ guaranteed interior phases among the $b^2$ phase pairs.
Their conditional mean is exactly that of (2). The remaining
phases add at most
$$
       2\left(1-\frac{(m-r+1)^2}{b^2}\right)\le\frac{8r+4}{m}
$$
to the trace-norm error. This proves (1) given the compression
argument. Neither singular-value truncation of the final tensor
nor efficient computation of its entries is asserted.

## 5. Formal proof map and remaining scope

All the declarations below are in
[`TNLean.PEPS.Approximation.Empirical`](../../TNLean/PEPS/Approximation/Empirical).
The last row is the public theorem of this development.

| Mathematical step | Lean declarations |
| --- | --- |
| Shift of a local operator and composition | `shift_of_local`, `Shift.mul`, `Measurement.shift` |
| Gap, locality and variance on the actual reduction | `Measurement.double_bound`, `Measurement.patch_variance` |
| Filter tail, loss, entropy and column | `Tests.tail_bound`, `Tests.loss`, `Tests.weight`, `Tests.scaled` |
| Exact costs | `moments`, `attenuate_products`, `stateCoeff_act`, `layer_bond`, `filter_bond` |
| Pure ket on the original alphabet | `ground_column`, `Sheet.select`, `ground_counts` |
| Tomography and mean with arbitrary colored routes | `Tomography.trace_bound`, `Coloring.sum_layers`, `ground_mean` |
| All anchor positions on the actual open square | `Square.coloring`, `Square.pure_patch` |

The Lean hypotheses `IsGroundReduction` and `HasMarginals` spell out
the sample and its exact local expectations. `filterScale_eventually`
verifies that the numerical conditions hold for all sufficiently large
$t$ and every $m\ge t^4$. The trace and bond assumptions on $\sigma$
are explicit. Their uniform supply in §3, the application of the area
law to the folded patch, odd padding and the composition with the
periodic tensor are outside this formal theorem. In particular,
`Square.pure_patch` by itself does not assert (1).
