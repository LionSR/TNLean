# An area law for column records under a global gap

A column of height $R$ can remember an ordered string of $R$ colours.
There may be a separate regional zero vector for every such string in every
column. Counting those vectors gives a volume bound. We instead estimate
how many edits separate a measured string from a typical one. A global
spectral gap charges this distance to the matrix elements that change the
string. A contact at either end of a column can pay only a bounded amount.

**Result.** For a cube of side $R$, suppose the occupied regional basis
vectors are distinguished by a reduced word in each retained column and
$O(R^2)$ further letters. Suppose the noncontact terms annihilate each
component separately, the words can be read from site configurations, and
bounded contacts meet the retained columns only at their ends. With a unique
uniformly gapped ground state, the entropy is $O(R^2)$. There are normalized
Schmidt witnesses of rank $\exp(O(R^2))$ and squared overlap at least
$1-2^{-R-1}$. Sections 1–5 give exact finite hypotheses and bounds.
Section 6 constructs a noncommuting frustration-free family with arbitrary
six-face contacts subject to frustration freeness, uniqueness and the full
gap. The regional kernel has dimension at least $2^{R^3-R^2}$ and contains
no site-product state. Section 7 gives explicit uniformly gapped contacts,
including a variant with a closing regional gap.

**Scope and sources.** This addresses the von Neumann area-law conjecture
for a restricted family of cubic cuts. The general three-dimensional
frustration-free conjecture remains open here. The formulation in
[Wilming and Eisert, arXiv:1809.10156v2, Eq. (1)](https://arxiv.org/pdf/1809.10156v2)
concerns regions in pure ground states of gapped local systems. Their
Theorem 1 assumes an entropy area law and gives unitary compression with
boundary size scaling inversely with the allowed error. Our small-error
rank estimate uses the additional bounded changes of the records.
[Anshu, Arad and Gosset, arXiv:2103.02492v3, Eq. (41) and Theorem 4.4](https://arxiv.org/pdf/2103.02492v3)
consider a vertical cut in two dimensions, fixed site dimension, a unique
frustration-free ground state of plaquette projectors and a uniform local
gap. Their estimate is $n^{1+O((\log n)^{-1/5})}$ for cut length $n$.
Our argument uses a different structural hypothesis. It requires no sign
condition, correlation inequality, or gap of a subsystem.

The mathematical contribution developed here is the weighted word bound,
its conversion to an entropy and rank estimate, and its application to
ordered particles. The spectral variational principle, concavity of
$-p\log p$, Gibbs' inequality and counting weak compositions are standard.
The word mechanism comes from a December 2026 proof outline. The marked
domino, tags and parity contacts below specify a reconstruction. The
microscopic specification of the earlier example was unavailable.
The final section distinguishes the formal results from the analytic
application. No priority claim is intended.

## 1. The gap bounds first moments

All spaces are finite-dimensional and logarithms are natural. Suppose
$H=H^*$ has a unit ground vector $\Omega$ of energy $E$ spanning the
ground space, and the rest of the spectrum lies in $[E+\Delta,\infty)$,
$\Delta>0$. Write $\Omega=\sum_u\psi_u$ as a sum of mutually orthogonal
vectors, possibly zero. Put $p_u=\|\psi_u\|^2$ and
$K_{uv}=\operatorname{Re}\langle\psi_u,H\psi_v\rangle$.

For any real $f$, the variational principle applied to
$\sum_u f(u)\psi_u$ gives

$$
 \Delta\sum_{u,v}p_up_v(f(u)-f(v))^2
 \le -\sum_{u,v}K_{uv}(f(u)-f(v))^2 .
$$

Indeed $K$ is symmetric with row sums $Ep_u$. Expanding both sides gives
twice the variance times $\Delta$ and twice the expectation of $H-E$.
For a nonnegative integer $g$, apply this inequality to each
$\mathbf 1_{g>j}$ and sum over levels. The squared differences sum to
$|g(u)-g(v)|$. Thus, with $q_{uv}=|K_{uv}|/\Delta$,

$$
 \sum_{u,v}p_up_v |g(u)-g(v)|
 \le \sum_{u,v} q_{uv}|g(u)-g(v)|. \tag{1}
$$

The first-moment argument also works for any nonnegative $q$ satisfying
(1). In particular one may take absolute values separately for each term
of $H$, by the triangle inequality.

## 2. A centre for a random word

**Lemma.** Let $w_u$ be finite words, $d$ the minimum number of insertions
or deletions of one letter at either end, and
$L=\tfrac12\sum_{u,v} q_{uv} d(w_u,w_v)$. Under (1) there is a word $c$
with $\sum_u p_ud(c,w_u)\le 9L$.

**Proof.** Choose $k=\lfloor3L\rfloor+1$. Trim $i$ letters on the left and
$j$ on the right, independently for $0\le i,j<k$, returning the empty word
when necessary. Let $a_t(u)$ count the pairs giving word $t$. Then

$$
 \sum_t a_t(u)=k^2,\qquad
 \sum_t|a_t(u)-a_t(v)|\le 2k\,d(w_u,w_v).
$$

For one insertion on the left, match trimmings by increasing $i$ by one.
Only a row of $k$ counts on either side is unmatched. The right end uses
$j$, and the triangle inequality handles a sequence of edits. Words
sharing one trimming are at distance at most $4(k-1)$.

For independent samples $U,V$ and $A_t=\Pr(a_t(U)>0)$,
$\mathbb E|a_t(U)-a_t(V)|\ge 2(1-A_t)\mathbb E a_t(U)$ by keeping
the pairs with exactly one nonzero entry. Apply (1) to $a_t$ and sum over
$t$. The upper bound is $4kL$, so some support has mass
$A\ge1-2L/k>1/3$. Use the common trimmed word itself as the centre $c$.
On this support $D(u)=d(c,w_u)$ is at most $B=2(k-1)\le6L$.
The centre need not occur among the original words. If $m$ is the
support indicator, then

$$
 m(u)(D(v)-B)+m(v)(D(u)-B)\le |D(u)-D(v)|.
$$

Average over both samples and use (1) for $D$. The triangle inequality
gives $2A(\mathbb E D-B)\le2L$, proving the lemma, including $L=0$.
If one insists on an original word as centre, take any one admitting
the same trimming. This gives $B=4(k-1)\le12L$ and a bound of $15L$.
The earlier choice $k=\max(1,\lceil8L\rceil)$ with an original word gives
$A\ge3/4$ and $B\le32L$, hence $32L+4L/3=100L/3$.

The proof bounds distance to a centre. A deterministic word of arbitrary
length has zero cost. The estimate would be false with length in place
of distance.

## 3. Entanglement and contacts

Choose orthonormal bases for the region and its complement. For each
regional basis label $x$, put $\phi_x=(|x\rangle\langle x|\otimes I)\Omega$
and $p_x=\|\phi_x\|^2$. Measure $n$ words $w_i(x)$ over an alphabet of
size $s$. Suppose at most $F\ge1$ labels with $p_x>0$ give any one tuple.
Equivalently one can choose adapted bases in mutually orthogonal record
subspaces of dimension at most $F$ and extend to a basis of the region.

For word $i$ use the decomposition $\psi_{i,u}=\sum_{x:w_i(x)=u}\phi_x$.
Define

$$
 L_i=\frac{1}{2\Delta}\sum_{u,v}
      |\operatorname{Re}\langle\psi_{i,u},H\psi_{i,v}\rangle|\,d(u,v),
 \qquad D=2(s+1).
$$

**Theorem.** For $\rho_A=\operatorname{tr}_{A^c}|\Omega\rangle\langle\Omega|$,

$$
 S(\rho_A)\le\log F+n\log 2 +9\log(2D)\sum_i L_i. \tag{2}
$$

To see this, choose centres $c_i$ by §2 and set
$m(x)=\sum_i d(c_i,w_i(x))$. Then $\mathbb E m\le9\sum_i L_i$.
A script of length $k$ has at most $D^k$ choices (end, then a letter or
deletion). Summing separately over all distances, the weights
$(2D)^{-m(x)}/(F2^n)$ sum to at most one on the support. Gibbs' inequality
bounds $H(p)$ by $\log F+n\log 2+\mathbb E m\log(2D)$. The diagonal
of $\rho_A$ is $p$. It is a doubly stochastic average of the eigenvalues,
so concavity gives $S(\rho_A)\le H(p)$.

Now write $H=H_0+\sum_j A_j$, with $H_0\phi_x=0$ for every $x$.
If $\operatorname{Re}\langle\phi_x,A_j\phi_y\rangle\ne0$, assume
$d(w_i(x),w_i(y))\le r_{ij}$. Then

$$
 \sum_i L_i \le
 \frac1{2\Delta}\sum_j\|A_j\|\sum_i r_{ij} D^{r_{ij}}. \tag{3}
$$

For a fixed $i,j$ the same transition bound holds between grouped
components $\psi_{i,u},\psi_{i,v}$. Each word has at most $D$ neighbours,
and a radius-$r$ ball excluding its centre has at most $D^r$ words for
$r>0$. Indeed a shortest path never immediately backtracks, so the count
is at most $\sum_{\ell=1}^r D(D-1)^{\ell-1}\le D^r$ by induction.
The contribution is zero for $r=0$. Otherwise sum
$|\langle\psi_{i,u},A_j\psi_{i,v}\rangle|\le
\|A_j\|(\|\psi_{i,u}\|^2+\|\psi_{i,v}\|^2)/2$
over the allowed ordered pairs and use the degree bound in both directions.
This proves (3) even with absolute values inside the sum over contacts.
Grouping **before** taking absolute values keeps the dimensions of all
other registers out of the estimate.

## 4. Schmidt rank at exponentially small error

For any integer $M\ge0$ with $\Pr(m\le M)>0$, normalize the projection
onto occupied basis labels with $m\le M$. Its overlap squared with $\Omega$
is $\Pr(m\le M)$ and its Schmidt rank is at most

$$
 F\binom{M+n}{n}D^M. \tag{4}
$$

The binomial coefficient counts distance vectors with sum at most $M$
by adding a slack coordinate. For each vector there are at most $D^M$
scripts and at most $F$ outcomes per tuple. The coefficient matrix of the
projection has no more nonzero rows than this count.

Suppose $\sum_i r_{ij}\le W$ for every contact. Take integers $a\ge0$,
$\ell\ge1$ such that

$$
 a+1\ge18\sum_i L_i,\qquad
 \Delta\ell^2\ge 4(2W+1)W^2\sum_j\|A_j\|.
$$

**Theorem.** At cutoff $M=a+k(W+\ell)$, for every integer $k\ge0$ the
discarded probability is at most $2^{-k-1}$.

Group the state by total cost $m$. A contact changes $m$ by at most $W$,
by the triangle inequality for $d$. For $t\ge a$ write $P_t=\Pr(m>t)$.
Markov's inequality at $t+1$ gives $P_t\le1/2$. Apply the squared
inequality of §1 to the function
$f(m)=\min\{\ell,(m-t-W)_+\}$. Keeping only ordered pairs with first
cost at most $t$ and second cost greater than $t+W+\ell$ gives

$$
 \Delta\ell^2(1-P_t)P_{t+W+\ell}
 \le (2W+1)W^2\sum_j\|A_j\|\,P_t .
$$

Indeed the squared difference is at most $W^2$ on allowed transitions
and vanishes if either cost is at most $t$. Apply the row and column
estimate from §3 to the remaining components, whose total mass is $P_t$,
with at most $2W+1$ neighbours. Thus $P_{t+W+\ell}\le P_t/2$.
This proves the claim without estimating an exponential moment.

## 5. The cubic criterion

Let $A=[R]^3$. Retain the columns outside the four lateral strips of
thickness $r\ge1$. There are $n=(R-2r)_+^2\le R^2$ retained columns.
At most $4rR$ columns are omitted, so their words of length at most $R$
can be stored using $4rR^2$ letters or blanks, padding each word. Assume
these data together distinguish the occupied basis outcomes. Thus
$F=(s+1)^{4rR^2}$ suffices.

In a site basis each configuration in the support of $\phi_x$ must give
the same $w_i(x)$ on retained column $i$. Read one letter or a blank
per site, discard blanks and freely reduce adjacent inverse pairs.
For example, the word $a b b^{-1} c$ reduces to $a c$. Inserting a
letter at either end of a word adds one letter at that end of its reduced form
or cancels one boundary letter. Thus reduction does not increase $d$.
A perturbation supported in the first and last $r$ sites changes the
reduced word by at most $4r$ edits. Discard the old ends, then insert
the new ends, reducing along the way.

Assume $H_0\phi_x=0$ and each contact meets at most $b$ retained columns,
only within these end strips. Its support elsewhere is unrestricted.
An operator supported on a set has zero entries between configurations
differing off that set. Expanding the components in the site basis now
gives (3) with $r_{ij}=4r$ on touched retained columns and zero elsewhere.
If $\sum_j\|A_j\|\le KR^2$, then

$$
 S(\rho_A)\le R^2\left[
 4r\log(s+1)+\log 2+
 9\log(2D)\frac{Kb(4r)D^{4r}}{2\Delta}\right]. \tag{5}
$$

In particular a six-face strip and total incident norm at most $J$ at each
site give $K=6rJ$, provided each contact meets the region. Terms wholly
outside it belong to $H_0$. With fixed parameters and a uniform full gap,
take $W=4rb$, $a=O(R^2)$ and $\ell=O(R)$ satisfying §4, and $k=R$.
Then $M=O(R^2)$, so (4) gives $\exp(O(R^2))$ by
$\binom{M+n}{n}\le2^{M+n}$. The error here is one minus squared overlap.

This argument distinguishes the top and bottom from the sides. An interior
operation removing a separator in $c^m\,|\,\bar c^m$ can cause unbounded
cancellation. A model allowing such changes throughout retained columns
needs a different estimate. We claim no strict area bound for that extension.

## 6. Ordered colours and mobile Bell dominoes

### Local terms

Take an even $R\ge2$ and the cube $A=[R]^3$. Call a vertical line a column.
Take a fixed alphabet of $a\ge4$ colours, with a fixed-point-free involution
$c\mapsto\bar c$. A site carries one of the following orthogonal labels.

* A hole or a monomer of colour $c$, tagged lower or upper.
* An ordinary domino endpoint, tagged lower or upper, pointing to one of the
  four horizontal neighbours.
* A marked domino endpoint pointing to one of those neighbours.

Every endpoint carries an additional qubit. Thus the local Hilbert space is
$\mathbb C^{2a+2}\oplus(\mathbb C^{12}\otimes\mathbb C^2)$.
Hard local projections enforce three conditions.

1. In each column the tags read $\mathrm{lower}^*\,\mathrm{marked}\,\mathrm{upper}^*$
   from bottom to top. Allow adjacent pairs lower/lower, lower/marked,
   marked/upper and upper/upper, disallow upper at the bottom and lower at
   the top.
2. Each arrow points within the cube to a reciprocal arrow of the same kind.
   For ordinary dominoes require equal tags on the two ends.
3. On each matched pair the two qubits are in
   $\Phi=(|00\rangle+|11\rangle)/\sqrt2$.

Use diagonal penalties for forbidden labels and project onto $\Phi^\perp$
conditional on matching labels. These commute, since two different incident
bonds require incompatible arrows. Their common kernel has an orthonormal
basis of legal placements with Bell pairs inserted. The marked dominoes
match the columns in pairs, and their heights may vary independently before
other particles are inserted.

Give every allowed monomer or whole domino at each position strictly positive
weight and holes weight one. Write $w(C)$ for the product over particles in
placement $C$. Use the following reversible moves.

* Exchange a monomer vertically with a hole of its tag. Translate an ordinary
  domino one level vertically into two holes of its tag, preserving its bond.
* Lower a marked domino by one level into two lower holes, leaving two upper
  holes, or reverse this move.
* Replace vertically adjacent $c,\bar c$ of the same tag by two holes of that
  tag, or reverse the replacement. Both orders are included.

For local alternatives $u,v$ add the orthogonal projection onto the line
spanned by $w(v)|u\rangle-w(u)|v\rangle$, using the local particle weights
and the Bell vectors. Every moved endpoint has its partner in the move
support, so the untouched Bell pairs factor out of the equations for
the coefficients. Each move and its reverse preserve legality whenever
the indicated local pattern occurs. All terms have bounded strength and
support on at most a vertical edge or a vertical plaquette, apart from the
horizontal matching and Bell checks. They need not commute. With three
consecutive lower sites, one monomer and two holes, the two neighbouring
swap projections have defining lines with overlap strictly between zero and
one in absolute value. This occurs in the legal subspace for $R\ge4$.

### Why a record determines one regional zero-energy vector

Read each column upwards, omit holes, and keep the tagged monomers and the
kind, tag if present and direction of each endpoint. Between endpoints cancel
adjacent inverse monomers until reduced. This operation is unambiguous. Each
cancellation shortens the word, disjoint cancellations commute, and the two
reductions of $c\bar c c$ agree. Equivalently, append letters one at a time,
popping the last letter when it is inverse to the new one. The resulting
words over $2a+12$ symbols are invariant under all three moves.
For a signed alphabet as in §5, take one generator per inverse pair per
tag and one per arrow label, always using the positive sign for arrows.
Then $s=2a+24$ including unused negative arrow signs, a harmless
overestimate. No cancellation removes an endpoint.

First fix the unreduced words. On a given horizontal bond the $j$th arrow
across it at one end pairs with the $j$th reciprocal arrow at the other,
since the heights agree. Identify each such pair as one particle. The
successive particles in each column impose strict precedence relations.
For realizable words this graph is acyclic, witnessed by the heights. A
placement assigns heights in $[R]$ increasing along each relation. The tags
of holes are then forced. Two height assignments have a legal
pointwise minimum. To reach it, lower a particle of least current height
among those above their target. Its predecessors are already at their
targets, strictly below its own target, and its successors are higher.
Both landing sites for a domino are therefore free. Repeating decreases
the total height until the target is reached. This connects any two
placements of the same words.

Next take two adjacent inverse monomers in an unreduced word. Only holes
separate them physically, so slide them together and delete them. Repeat to
reach the reduced words. The preceding argument now connects the reduced
placements. This proves that connected components coincide with records.
The projection equations force the ratio of coefficients across each move
to be the ratio of the two weights. Hence each realized record $x$ supports
exactly one normalized regional zero-energy vector up to phase, proportional to
$\sum_{C:\,\mathrm{record}(C)=x} w(C)|C\rangle$.

The regional kernel has dimension at least $2^{R^3-R^2}$. Put one fixed
horizontal perfect matching of marked pairs at the top, and fill every
other site independently with one of two noninverse colours. These records
are distinct. Yet the kernel contains no nonzero product over sites. In a
nonzero vector, some marked pair of labels occurs with positive probability.
Projecting onto these two local labels preserves a product if the vector was
a product, whereas the two surviving qubits must form a Bell pair.

### Application of the criterion

Add any finite exterior, positive exterior terms and positive contacts on
the six-face strip as in §5. Assume a unique normalized common zero vector
up to phase, with full gap $\Delta>0$. Frustration freeness puts this
vector in the tensor product of the regional and exterior kernels.
Choose the regional basis of normalized record vectors, extended arbitrarily
on the orthogonal complement. Each occupied slice $\phi_x$ is a regional
zero vector tensored with an exterior zero vector. This gives
$H_0\phi_x=0$. Every site configuration in its support gives the same
reduced words, as Bell qubits do not change the labels. The full tuple is
injective on the occupied basis. Equations (4) and (5) now apply for all
these contacts, including noncommuting ones. No hypothesis on their
matrix signs entered.

There is also a direct proof in the placement basis. Label a move
component by $u=f(x)$, with $x$ a placement, and let $y$ label the exterior.
On each component the equations give $\Omega(x,y)=w(x)c(u,y)$.
Replace all its rows by one row
$(\sum_{x:f(x)=u}|w(x)|^2)^{1/2}c(u,\cdot)$. This preserves the exterior
reduced state, so the two pure states have the same entanglement entropy.
Now dephasing charges exactly the probabilities of the components.
In applying the gap inequality to the original state one may include
all terms, assigning radius zero to those preserving the words. Extend
the placement basis arbitrarily to the full space and give the extra
basis labels their own isolated vertices. Their rows are zero.
This route is formalized by `entropy_le_of_moves`.

## 7. A uniformly gapped example with entropy of order $R^2$

Here the exterior itself contains only $O(R^2)$ qubits. Its dimension
already gives the entropy upper bound for this example. The example
establishes saturation, a uniform full gap and the possibility of a
closing regional gap. The criterion in §5 allows arbitrary exterior size.

Take a fixed horizontal perfect matching $P$ of the columns. For a parameter
$0<q<1$, give every lower particle at height $z$ weight $q^z$, every upper
particle weight $q^{R+1-z}$, and every marked domino weight $q^z$, once per
domino. Put one exterior qubit under each column. At the bottom allow the
removal of a lower monomer or whole lower ordinary domino to holes, and at
the top the removal of an upper monomer or whole upper ordinary domino.
Include the reverse moves. Removing or inserting a bottom monomer flips the
corresponding exterior bit. The other moves leave the bits alone. For an
occupied pattern $D$ and the resulting holes $V$, project onto the span of

$$
 |D\rangle\otimes v-q|V\rangle\otimes Uv,
$$

where $U$ is this flip or the identity and $v$ ranges over the affected
exterior space. At each bottom site use one diagonal penalty. It fires
exactly when a marked endpoint is present and either its direction differs
from $P$ or its exterior bit is one.

For each removal projection $T$ with $U=I$, use an additional exterior
qubit just across the face. Put $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$.
Use the actual contact $4T\otimes |+\rangle\langle+|$ and the exterior
penalty $4I\otimes |1\rangle\langle1|$. Their sum dominates
$T\otimes I+I\otimes |1\rangle\langle1|$. On the range of $T$ the
difference on the qubit is $\begin{pmatrix}1&2\\2&4\end{pmatrix}\succeq0$,
and on its kernel it is $3|1\rangle\langle1|$. The gap estimate below
uses the smaller operator, with the same zero vector. All added face
terms now meet the exterior. There are boundedly many qubits per exterior
site at fixed alphabet. The sum of terms supported entirely in the cube
is precisely the Hamiltonian of §6.

There is an exact common zero-energy vector. Sum the legal placements with marked
matching $P$ and amplitudes $w(C)$, attaching to each the exterior string of
parities of the numbers of lower monomers per column. Put the additional
qubits in their zero states. Inverse-pair deletion
preserves these parities. The state is unique even if we drop all inverse-pair
terms. Indeed, move a globally lowest lower particle to the bottom and remove
it. Both columns of a domino are clear below it by the equal-tag rule.
Repeat, then clear the upper particles in reverse height order and lower every
marked pair to the bottom. The resulting placement has only marked pairs,
and its coefficient must vanish unless the matching is $P$ and all exterior
bits are zero. All move ratios are nonzero, proving uniqueness.

For the comparison operator set aside the additional qubits, which have
gap one. Retain the slides, removals and bottom penalties, omitting
inverse-pair terms, and write their sum as $K_0=\sum_i P_i(q)$. The legality
projections will be added separately. Orient lower particles and marked pairs
downwards, upper particles upwards, and boundary removals towards the holes.
Each move projection tends at $q=0$ to its source projection and differs from
it by $q/\sqrt{1+q^2}\le q$ in norm. The bottom penalties are constant.
Distinct projections with overlapping supports have orthogonal source ranges.
A shared occupied site fixes the entire moving particle and its direction of
travel. A shared target hole fixes which neighbouring level supplies the
particle by its tag, so both sources must also agree at that occupied site.
A hole and an occupied label are incompatible. A marked bottom penalty can
only meet a moving source there on an incompatible label. Terms sharing an
exterior bit also share the associated bottom site. Count each undirected
bond move only once and group both values of the bit in one projection.

Let $D_0$ bound the number of other supports meeting any one support. One may
take $D_0=4(4a+25)$ by counting at a site at most $4a$ monomer moves, $16$
ordinary and $8$ marked domino moves, and one bottom penalty. Therefore
$\|P_i(q)P_j(q)\|\le 2q$ on distinct overlapping supports. For projections
$P_i,P_j$ this implies

$$
 2\operatorname{Re}\langle P_i v,P_j v\rangle
 \ge -2q(\|P_i v\|^2+\|P_j v\|^2).
$$

Disjoint terms commute and give nonnegative cross terms. Summation gives
$K_0^2\ge(1-2qD_0)K_0$. The legal subspace is invariant under every move and
penalty. On its orthogonal complement the commuting legality terms cost at
least one. Restoring the positive inverse-pair terms preserves the common
zero-energy vector. Thus $0<q\le1/(4D_0)$ gives a full gap at least $1/2$ uniformly
in $R$.

### An entropy lower bound

The exterior state is diagonal with the distribution of these parity strings.
Condition on the marked and ordinary dominoes and all symbols above the
bottom layer. On each bottom site free of dominoes, independently, there is
a monomer with probability $p=a q^2/(1+a q^2)$. Thus the entropy is at least
$h(p)$ times the expected number of free bottom sites, where $h$ is binary
entropy in the same units. Every column has probability at least
$q^2/(2a+14)^{16}$ to be free there. To see this, take its matched pair in
$P$. If its marked domino is at the bottom, erase the particles touching the
two sites just above it, including both ends of any ordinary domino, and
raise the marked domino one step. Otherwise clear particles touching the
bottom two sites of the pair. Fill vacated sites with the appropriate holes
and recompute the exterior bits. The new weight squared is at least $q^2$
times the old one. Only the two columns and their horizontal neighbours in
the first two layers can change, at most $16$ sites with $2a+14$ labels each.
This bounds the number of preimages and proves the probability estimate.
Hence even this fixed-bias example has entropy $\Theta(R^2)$.

### The regional gap can vanish

Make one change on a lateral face. Select a horizontal bond between two
columns in the matching $P$ along that face. Give lower ordinary dominoes
on this bond unit weight at every height. Omit their bottom removal and
insertion, together with the corresponding ancillary qubit. At each height
let $Q$ test for the corresponding lower arrow
at one end, and place a fresh exterior qubit beside it. Add
$2Q\otimes |+\rangle\langle+|$ across the cut and $2|1\rangle\langle1|$
on that qubit. All terms
still have bounded strength and range.

On the legal subspace the number of these dominoes is conserved. Sectors
containing one or more cost at least $2-\sqrt2>1/2$, the lowest eigenvalue
of the sum of the two qubit terms at an occupied height. This bound holds
as an operator inequality on the whole sector by decomposing the penalties
according to occupied heights before adding the positive slides. In the
sector with none, the corresponding slides vanish and the remaining gap proof applies
unchanged. Restrict the weighted vector to this sector and put the new qubits
in $|0\rangle$. The clearing argument still proves uniqueness, and the entropy
lower bound holds because the modification of the bottom two layers never
creates the forbidden species.

For the regional terms alone, put marked pairs at the top and fill all
other columns outside the selected pair with a single colour below them.
Place $R-2$ lower ordinary dominoes on the selected bond, leaving one
pair of holes at height $j\in[1,R-1]$. The holes move by unbiased slides
along this path. At $j=R-1$ the marked pair may also descend, creating
one extra state with two upper holes at the top. There are no further
moves. In particular no column has two holes, so inverse pairs cannot
be created. This is a whole regional component.

For $R\ge4$, give vertex $j$ coefficient $\sin(2\pi j/(R-1))$ and the
extra state coefficient zero. This vector is orthogonal to the regional
kernel since the zero-energy vector on the component has equal amplitudes at
all $R-1$ original vertices. The extra edge contributes zero. The energy
on the path is half the sum of squared consecutive differences. Closing
the path into a cycle can only increase that form, so the Rayleigh quotient
is at most $1-\cos(2\pi/(R-1))$. This tends to zero while the full gap
remains at least $1/2$.

## 8. Exact checks and formal scope

### Two columns, three levels

Restrict to two adjacent columns of height three and four colours. There
are $3\cdot26^2=2028$ legal placements. Choose the marked height, then
in each other layer use either a pair of holes or colours ($5^2$ choices)
or one ordinary domino. The counts of distinct reduced records for one
side of the marked pair with minimum required heights $0,1,2$ are
$1,25,313$. At height two, the contributions from zero, one and two
ordinary dominoes are $17^2-5^2$, $2(5^2-1)$ and $1$. Thus the number of
regional components predicted by the words is $1+2\cdot25+25^2+2\cdot313=1302$.

This also gives a short independent test. Generate the 2028 vertices as
above, join all pairs related by one local move, and compute connected
components. Each component has one reduced record and all 1302 records
are distinct across components. Repeat on four copies indexed by the two
exterior bits, omitting inverse-pair edges and including face removals with
the specified bit flips. The four components are indexed by the bit string
XOR the two lower monomer parities. Exactly one avoids all penalized vertices.
These counts are from a fresh enumeration on this strip.

A second check enumerates the supports and source labels for all slides,
removals and bottom penalties in a four-colour cube of side four. It finds
20,156 overlapping pairs. All have incompatible labels on a shared site,
even allowing the marked bottom penalty for every direction and bit.
These are finite consistency checks. Neither enumeration proves a uniform
gap or replaces the argument for arbitrary placements.

### Reproducing the formal results

The [Lean modules](../../TNLean/PEPS/AreaLaw/WordRecord/) use
`leanprover/lean4:v4.38.0-rc1` and the pins in `lake-manifest.json`.
From the repository root, run

```bash
scripts/lake_build_locked.sh TNLean.PEPS.AreaLaw.WordRecord.Cube \
  TNLean.PEPS.AreaLaw.WordRecord.Tail TNLean.PEPS.AreaLaw.WordRecord.Orbits \
  TNLean.PEPS.AreaLaw.WordRecord.ProjectorGap
python3 scripts/check_word_records.py
python3 scripts/blueprint_decls.py
scripts/check_policies.sh
```

All names below are in the namespace `WordRecord`.

| Claim | Lean declarations |
| --- | --- |
| Signed quadratic inequality and (1) | `gap_mul_variation_sq_le`, `variation_le` |
| Trimming, heavy support and mean distance | `exists_trim`, `exists_center`, `exists_center_of_gap` |
| Entropy of the measurement and (2) | `entropy_le_mass`, `probabilityEntropy_le_of_dist`, `entropy_le` |
| Contact estimate (3) | `contact_le`, `editCost_le`, `sum_editCost_le`, `entropy_le_of_contacts` |
| Rank (4) and tail | `card_cost_le`, `exists_witness`, `ramp_le`, `exists_witness_of_contacts` |
| Reduction and local support | `filter_reduce_eq`, `dist_reduce_le`, `columnWord_dist_le`, `column_inner_eq_zero` |
| Conditional cubic bound (5) | `column_contact`, `cube_entropy_le` |
| Placements with fixed unreduced order | `Placement.preconnected_moves`, `Placement.move_equations_iff` |
| Components under cancellations | `reachable_of_raw_eq_of_placements`, `reachable_iff_reduced_eq`, `move_equations_iff_factorization` |
| Entropy from the weighted move equations | `entropy_le_of_factorization`, `entropy_le_of_moves` |
| Gap of the sum of move and penalty projections | `projector_sum_gap`, `isGapped_of_orthogonal_sources` |

The targeted builds passed. The main declarations, including
`cube_entropy_le`, `exists_witness_of_contacts` and
`Placement.move_equations_iff`, use only `propext`, `Classical.choice`
and `Quot.sound`. To inspect them, pipe the following into
`lake env lean --stdin`.

```lean
import TNLean.PEPS.AreaLaw.WordRecord.Cube
import TNLean.PEPS.AreaLaw.WordRecord.Tail
import TNLean.PEPS.AreaLaw.WordRecord.Orbits
import TNLean.PEPS.AreaLaw.WordRecord.ProjectorGap
#print axioms WordRecord.entropy_le
#print axioms WordRecord.cube_entropy_le
#print axioms WordRecord.exists_witness_of_contacts
#print axioms WordRecord.Placement.move_equations_iff
#print axioms WordRecord.reachable_iff_reduced_eq
#print axioms WordRecord.entropy_le_of_moves
#print axioms WordRecord.isGapped_of_orthogonal_sources
```

**Formal boundary.** The cube theorem takes an adapted regional basis,
its isometry to site coordinates, the reading and injectivity conditions,
support and norm bounds, annihilation by the noncontact terms and the
unique full gap as hypotheses. It concludes (5) for the regional tensor
factor in those adapted coordinates. For the physical cut choose the
isometry induced by the two basis changes and the identification of sites.
Lean proves connectivity at fixed particle order and the component
classification when each single cancellation is realizable and moves
preserve reduced words. It also proves the passage from move equations
to entropy and the operator estimate for nearly orthogonal projections.
The identification of the Bell-labelled spin kernel with the placement
graph, the verification of the cancellation and projection hypotheses
for the model, and the assembly of the full gap in §§6–7 are analytic.
The entropy lower bound and vanishing regional gap are also analytic.
The exponential estimate in Lean is the discrete ramp theorem in §4,
with explicit finite choices of the parameters.
