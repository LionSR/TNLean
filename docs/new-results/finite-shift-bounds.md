# Recovering the lattice and controlling measurement errors

This appendix to the [inverse theorem](finite-shift-spectra.md)
explains how to invert the table using exact arithmetic, what goes
wrong if either spin hypothesis is dropped, and what one can conclude
when the costs have small errors. The final section gives economical
tests when high twist orders are expensive.

## Reconstructing the labelled energy form

There is no need to search sublattices of increasing radius. Sort the
nonzero labels by $f$, breaking ties arbitrarily. Start with no vectors.

1. For a new label $a$, test each retained label $b$ for
   $f(a+b)+f(a-b)=2f(a)+2f(b)$.
   Skip $a$ if one test fails.
2. Otherwise extend the Gram matrix of retained lifts by a row and column
   with diagonal $f(a)$ and entries $(f(a+b)-f(a)-f(b))/2$.
   Keep the extension exactly when the new vector lies outside the
   **integer** span of the old ones. An integer relation can be tested on
   Gram columns, since zero squared norm detects the zero vector.

Why is it safe to skip a label? Suppose all shorter vectors are in the
old subgroup. A minimizing lift outside it would itself be a shortest
outside vector, so the pair argument forces all the tests to pass.
When they pass, the two inequalities for any minimizing lift are exact
by the parallelogram identity. Thus the new Gram column tests actual
membership for every such lift. If there were a shortest vector still
missing after all labels of a given energy, it would be uniquely minimal
in its class and would have been kept. This proves the induction.
At the end the retained vectors generate. Taking the free integer span
modulo the nullspace of the Gram matrix recovers the labelled lattice.

For a rational input this procedure requires only sorting, addition,
comparison and integer linear algebra. A typical pitfall is testing
linear independence over the reals. In
$\mathbb Z^5+\mathbb Z(\frac12,\ldots,\frac12)$ with Euclidean energy,
the five unit vectors come first. One more vector of energy $5/4$
doubles their subgroup at unchanged rank.

## Recovering the integral spin

Use the recovered basis and let $p_i$ be its additive labels. For a
retained vector $u$ with label $a$, the $i$th entry of $Bu$ modulo $n$
is the phase exponent of $t(a+p_i)/(t(a)t(p_i))$, in units of $2\pi/n$.
Now minimize the **dual** energy $z^TH^{-1}z$ on this residue class in
the integral dual basis. The answer is unique. Indeed $B$ is an integral
energy isometry to the dual lattice, so it carries the unique sector
minimum $u$ to the unique minimum there. It suffices to do this for
$r=\operatorname{rank}L$ independent retained vectors. Their images
determine the linear map $B$.

The [exact checks](check-finite-shift-spectra.py) use Hermite and Smith
normal forms to keep the integer span and to transport the labels, even
at composite orders. To enumerate a minimum inside a known energy bound
$C$ use $z_i^2\le (H^{-1})_{ii}C$. Any representative supplies an initial
bound. This is a finite procedure with no claim of polynomial complexity.
For a putative table one can verify the output from scratch. Check
positivity, integrality and evenness of the spin lattice, unimodularity,
signature, compatibility, the label isomorphism and the complete
recomputed table.

### Two failure cases

Let $U$ be the plane pairing with zero diagonal and off-diagonal entries
one. Work at $n=4$.

* With $H=I$, the two pairings $U$ and
  $\left(\begin{smallmatrix}0&1\\1&8\end{smallmatrix}\right)$
  give identical labelled tables and are even unimodular. The second
  violates $BH^{-1}B=H$.
* With $H=2I$, take $B=2U$ or $-2U$. Both are compatible, and the
  two spins agree modulo four. The pairings have determinant $-4$.

In each case the only energy isometry over the identity marking is
the identity, so the ambiguity is real. These comparisons test the
hypotheses of the inverse theorem. Neither pair consists of two
ordinary self-dual torus CFTs.

## Stability under errors in the sector energies

Suppose the two marked energy tables on $A=L/nL$, $n\ge3$, are within
$\epsilon$ in the maximum norm. Let $r>0$ be their common rank, $m>0$
the smaller positive minimum, and $M$ the larger maximum, over both tables.
Write

$$
 C_r=\tfrac32(r+1)^2 r^r,\qquad \eta=C_r\epsilon/m.
$$

If $\eta M<m$, there is a unique label-preserving integral isomorphism
$e$ satisfying $|Q'(ex)-Q(x)|\le\eta Q(x)$ for all real $x$.
If the spin residues also agree, $e$ preserves the spins **exactly**.
This uniform bound is deliberately conservative.

**A small frame.** Scan greedily in the first lattice and take the
first $r$ real-independent choices $u_i$ among the retained vectors.
Set $\lambda_i=\sqrt{Q(u_i)}$. Any lattice vector outside the span of
the first $i-1$ has length at least $\lambda_i$. In the orthonormal
frame from Gram–Schmidt divide the $i$th coordinate by $\lambda_i$.
For a nonzero vector with last nonzero coordinate $i$ this produces
length at least one. Hence a cube of side $1/\sqrt r$ with its faces
removed embeds in the scaled torus. Consequently
$\prod\lambda_i/\operatorname{covol}(L)\le K=r^{r/2}$.
The index $I$ of the independent frame is at most $K$. Each additional
retained generator at least doubles the subgroup modulo that frame.
Indeed it lies in the real span of the preceding independent choices
and adding the later independent choices cannot change membership
inside that span. Hence there are at most $r+\frac r2\log_2r$ choices.

**Bound the errors.** Lift each retained label to a minimizer for the
other table. For each pair the changes in squared energies of sum and
difference are at least $-\epsilon$, and their sum is at most
$4\epsilon$. The changes in Gram entries are therefore at most
$3\epsilon/2$, by subtracting these two energies and dividing by four.
The same bound holds on the diagonal. Write $v=\sum a_i u_i$.
Cramer's rule and Hadamard's inequality give

$$
 |I a_i|\le K\sqrt{Q(v)}/\lambda_i.
$$

Let $e$ send the independent choices linearly to their lifts.
The Gram bound gives the stated distortion using
$\sum |a_i|\le rK\sqrt{Q(v)/m}$. For each remaining choice $v$,
the relation $Iv-\sum(Ia_i)u_i=0$ has integer coefficients of total
absolute value at most $(r+1)K\sqrt{M/m}$. After lifting, its squared
norm is at most $\eta M<m$. A nonzero lattice vector cannot be this
short. Thus every relation holds and $e$ acts integrally over the labels.

**Force the exact identifications.** Construct the reverse map $d$
the same way. For each choice $v$ we have $dev=v+nz$ and
$Q(dev)-Q(v)\le(2\eta+\eta^2)M<3m$. The earlier bound on the polar
form gives $Q(v+nz)-Q(v)\ge n(n-2)Q(z)$, forcing $z=0$.
This proves $de=1$ and likewise $ed=1$. The argument with the same $d$
proves uniqueness. To compare spins, transport $H',B'$ back by $e$.
For $R=B^{-1}B'$ we have $R=1\bmod n$ and

$$
 R^T H R = B' H^{-1} B'\le (1+\eta)B'(H')^{-1}B'
  =(1+\eta)H'\le(1+\eta)^2H.
$$

The identical estimate on the generators gives $R=1$.
Thus the metric varies continuously in this neighbourhood while the
integral identification of the spin stays fixed.

## Exact tests at moderate orders

The [sharp tests](finite-shift-probes.md) allow the order to depend
on the proposed metric. Here we bound the order using only the charge
rank $r=2d>0$. At $n=r+1$ we can check a proposed matching with
**$r(r+1)/2$ fluxes**. Read the costs and iterated twist phases on a
basis $b_i$ and on just one of $b_i\pm b_j$ for each pair. In this
version the single costs must agree exactly. A lower bound by the
reference cost suffices on the pairs.

### Making the basis

Take the independent greedy choices $u_i$ from the proof above.
For each fixed $z$, at most one $u_i$ has $|[u_i,z]|>Q(z)$.
Indeed, for any pair the subgroup argument bounds one of the two by
$Q(z)$, simultaneously for both signs. All are bounded by $2Q(z)$.
Hence

$$
 |[\textstyle\sum c_i u_i,z]|\le (\|c\|_1+\|c\|_\infty)Q(z).
$$

Write $L_i=L\cap\operatorname{span}_{\mathbb R}(u_1,\ldots,u_i)$.
Let $k_i$ be the index of $u_i$ in $L_i/L_{i-1}\cong\mathbb Z$.
If $k_i=1$, take $b_i=u_i$. Otherwise choose a generator of this
quotient, lifted to $b_i=u_i/k_i+\sum_{j<i}c_j u_j$ with
$|c_j|\le 1/2$, by subtracting multiples of the earlier $u_j$.
This gives an integral basis of $L$. The first two indices are one.
Indeed a divided second choice would give a strictly shorter independent
vector by the strict triangle inequality.

The displayed coefficient bound for a pair is at most $3$ for two
unchanged choices, $r-\frac12+1$ for two divided choices, and
$1+r/2+3/2\le r+1$ in the mixed case ($r\ge3$).
Hence every probe minimizes in its class.

### Choosing the sign

Let $G$ be the reference energy Gram matrix on this basis. For $i<j$
choose $\sigma_{ij}\in\{1,-1\}$ with
$\sigma_{ij}(G^{-1})_{ij}\le0$ and measure $b_i+\sigma_{ij}b_j$.

Lift the matched single labels to minimizers in the candidate. Their
coordinate matrix is invertible modulo $n$, so its determinant is a
nonzero integer. Their energy Gram matrix $G'$ therefore has
$\det G'\ge1=\det G$. It has the same diagonal as $G$. Since the
candidate combinations are lifts of the measured pair labels,

$$
 \sigma_{ij}(G'_{ij}-G_{ij})\ge0,\qquad
 \operatorname{tr}(G^{-1}G')\le r .
$$

The positive eigenvalues of $G^{-1/2}G'G^{-1/2}$ have product at least
one and mean at most one. Thus all are one, $G'=G$, and the candidate
lifts form an integral basis. The phases on the singles and the chosen
pairs determine the spin pairing modulo $n$ by polarization. Spin
rigidity finishes the test.

### Staying at order three

Use the retained generators of the proposal. Test each cost and the
costs of its sums and differences with the $r$ independent choices.
The parallelogram identity recovers the Gram matrix of these independent
lifts and the pairings of every other generator against them. Since
they form a real basis, these pairings determine the remaining
vectors. The resulting lattice embedding is onto by equal covolume.
This uses $O(r^2\log r)$ costs by the count above. Read the phases
on an integral basis and its pair sums to recover spin.
