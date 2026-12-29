# A degree-independent gap for well-conditioned PEPS

Let $A_v$ be the map from the incident virtual legs at a site to its physical
space. Suppose every bond dimension is positive and the graph is finite and
simple, with no isolated vertices. Normalize the largest singular value at
each site to one. Write $q_v>0$ for a lower bound on the square of its
smallest singular value. Equivalently, $q_v I\le A_v^\dagger A_v\le I$ on
the **whole** virtual domain. Thus the maps are injective. A nonzero site
rescaling changes neither the local image nor the ground-state line.

Take $h_e$ to be the orthogonal projection with kernel the open PEPS space
of the two endpoints of $e$. The ground space of $H=\sum_e h_e$ is the line
spanned by the PEPS. For $n_v=\deg(v)$ set

$$
g_v=\frac{n_vq_v}{n_v-1+q_v}.
$$

**Every positive eigenvalue of $H$ is at least $g_u+g_v-1$ minimized over
edges $uv$.** More generally, if each $h_e$ is positive with the prescribed
kernel and $h_e^2\ge c h_e$ for a common $c>0$, multiply this lower bound by
$c$. A leaf contributes $g_v=1$ regardless of its conditioning. If one
bipartite class is isometric, the other needs only a uniform positive $q_v$.

For $q_v\ge q$ and maximum degree $\Delta\ge1$ the two useful bounds are

$$
\operatorname{gap}(H)\ \ge\ \frac{2\Delta q}{\Delta-1+q}-1\ \ge\ 2q-1
$$

for projection terms. The second bound makes no restriction on the degree
as the number of sites increases. Both estimates are independent of the
bond and physical dimensions. A system with no positive eigenvalues satisfies
the spectral assertion vacuously.

## What changes numerically

The first two rows compare identical hypotheses and conventions for the
two-site projections. Write $\delta=\sqrt q$ for the guaranteed ratio of
smallest to largest singular value.

| Question | Previous sufficient bound | Bound here |
|---|---|---|
| Lower bound at degree $\Delta$ | $q^2-(\Delta-1)(1-q)$ | $2\Delta q/(\Delta-1+q)-1$ |
| Positive gap at degree four | $\delta>\sqrt{(\sqrt{21}-3)/2}\simeq0.890$ | $\delta>\sqrt{3/7}\simeq0.655$ |
| Gap above $1/2$ on the square lattice, terms of norm at most one | $\delta>0.982$ in Harley, Witteveen and Malz, Lemma 5 | $\delta>3/\sqrt{13}\simeq0.832$ for the edge projections |

At degree four and $q=1/2$ the first row goes from $-5/4$ to $1/7$.
At general degree the new positivity criterion is
$q>(\Delta-1)/(2\Delta-1)$. These are sufficient conditions. They do
not locate a phase transition.

The first comparison uses the
[earlier TNLean proof](https://github.com/LionSR/TNLean/blob/3c6aa89adaec69ff0549bd1fa4daa6927cb50576/TNLean/PEPS/ParentHamiltonian/Gap/IsometricNeighborhoodGap.lean#L249-L272).
[Schuch, Pérez-García and Cirac, Appendix E](https://arxiv.org/abs/1010.3732)
([local source](../../Papers/1010.3732/paper_v3.tex#L2920-L3033)) compare
pairs of deformed terms. Their ratio near $0.967$ concerns plaquette
interactions. Adjacent plaquettes can share two sites, outside the
hypotheses of the star argument. See also
[Cirac et al., Section IV.C.3](../../Papers/2011.12127/TN-Review-main.tex#L2190-L2194).

[Harley, Witteveen and Malz, Definition 2, Lemma 5 and Corollary 6](https://arxiv.org/abs/2509.19963)
use the gap along a sequence of substitutions of isometric tensors.
Replacing any subset by isometries still satisfies the same lower Gram
bound. Hence the estimate also supplies the gap hypothesis along that
sequence. Their algorithm and its complexity are separate results.

[Baruah, Styliaris, Cirac and Trivedi, supplementary Lemma 4](https://arxiv.org/abs/2605.25089)
study inverse-conjugated terms. For a bound
$\|A_v^\dagger A_v-I\|\le\eta<1$ **at every site**, take
$q=(1-\eta)/(1+\eta)$ after division by $\sqrt{1+\eta}$.
The positivity criterion becomes $\eta<\Delta/(3\Delta-2)$,
compared with $\eta<1/(4\Delta-3)$ in that lemma. For square invertible
maps the inverse-conjugated terms in the original normalization have a
factor $(1+\eta)^{-2}$ relative to those for the rescaled tensors. Thus
one must include this factor in the gap. The dissipative mixing theorem
has other hypotheses and is outside this comparison. We impose the bound
at all sites, as used in the estimates, even though Eq. (5) of the first
version prints a minimum over sites.

## The estimate for one star

Suppose a linear map $U$ satisfying $q\|x\|^2\le\|Ux\|^2\le\|x\|^2$
maps the ranges of $n$ orthogonal projections $P_i$ onto the ranges
of commuting orthogonal projections $Q_i$. Put $z=\sum_i P_i x$.
Orthogonally split $Uz$ into $Uy_i$ in the new ranges by taking $Q_1Uz$,
applying $1-Q_1$ to the remaining summands, and iterating. Commutation
keeps each remaining summand in its range. Then $y_i\in\operatorname{ran} P_i$
and $\sum_i y_i=z$. The original decomposition minimizes the sum of
squared norms, since $\sum_i\langle y_i-P_i x,P_i x\rangle=0$. Finally

$$
\begin{aligned}
q\left(n\sum_i\|y_i\|^2-\|z\|^2\right)
&=\frac{q}{2}\sum_{ij}\|y_i-y_j\|^2\\
&\le\frac12\sum_{ij}\|Uy_i-Uy_j\|^2
=(n-1)\|Uz\|^2\le(n-1)\|z\|^2.
\end{aligned}
$$

It follows that $\|z\|^2\ge nq/(n-1+q)\sum_i\|P_i x\|^2$.
The variance identity keeps the finite-degree improvement over $q$.

## From stars to the many-body gap

Write $A_v=R_vW_v$ with $W_v$ an isometry and
$\sqrt{q_v}I\le R_v\le I$, extending $R_v$ by the identity off the image.
Set $T_v=R_v^{-1}$. The edge parents $K_{uv}$ of $W$ commute.
The kernel of $(T_u T_v)K_{uv}(T_u T_v)$ is the required two-site
ground space. For fixed $v$, the operators $T_u K_{uv} T_u$ commute
as $u$ varies. Their range projections commute as well. The map
$U=T_v^{-1}$ takes the excited subspaces of the physical edge terms
onto those ranges. Thus $H_v=\sum_{e\ni v}h_e$ satisfies
$H_v^2\ge g_v H_v$ for projection terms.

Different edges meet at most once. Products on disjoint edges are
positive, so

$$
\sum_{uv}(g_u+g_v)h_{uv}\le\sum_v H_v^2\le H^2+H.
$$

For general positive terms replace each by its range projection. The
common kernel is unchanged and the original sum dominates $c$ times
the sum of projections. For inverse-conjugated projections one can take
$c=1$, since $K_{uv}T_u^2 T_v^2K_{uv}\ge K_{uv}$.

The same proof works for commuting Hermitian constraints $K_i$ supported
on sets $D_i$ meeting pairwise in at most one site. Use $n_v=\#\{i:v\in D_i\}$
and require the positive terms to have the same kernels as
$T_{D_i}K_iT_{D_i}$ with $T_D=\bigotimes_{v\in D}T_v$. The diagonal
correction is $\sum_i (|D_i|-1)P_i$ for their range projections $P_i$.
The gap above the kernel is at least $c\min_i(1-\sum_{v\in D_i}(1-g_v))$.
This statement allows degenerate or trivial common kernels.

## How close can a PEPS star come?

For the following upper bound the proof is analytic. Fix $n\ge2$
and $0<q\le1$. Use qubit bonds on a star with $n$ leaves. In the
central virtual basis let $e_i$ be the string with its only one at $i$,
and set

$$
u=\frac{1}{\sqrt n}\sum_i e_i,\qquad
A_0=\sqrt q I+(1-\sqrt q)|u\rangle\langle u|,\qquad
A_i=\operatorname{diag}(1,t),\quad 0<t\le1 .
$$

The leaf maps can be padded by zero rows to the central physical
dimension. All maps are injective. The lower bound is $nq/(n-1+q)$,
independent of $t$. Test the Hamiltonian on $u$ with the leaves all
zero. This vector is orthogonal to the PEPS because the coefficient
at all leaves zero has the central vector $A_0|0\cdots0\rangle$.

On edge $i$ an allowed vector is

$$
w_i=\sum_{j\ne i} A_0e_j\otimes|0\rangle
       + t\sum_{j\ne i}A_0|1_i1_j\rangle\otimes|1\rangle .
$$

Its squared norm is $(n-1)(n-1+q+nqt^2)/n$ and its overlap with the
test vector on this edge is $(n-1)/\sqrt n$. The squared distance to
the local kernel is at most the squared distance to this line. Therefore

$$
\frac{nq}{n-1+q}\le\operatorname{gap}(H)
\le \frac{nq(1+nt^2)}{n-1+q+nqt^2}.
$$

As $t\downarrow0$ the bounds agree. This proves sharpness of the
single-star estimate even for PEPS when the center is fixed and the
leaves can be arbitrarily ill-conditioned. It leaves open the optimal
uniform threshold on regular lattices.

## Verification

The Lean proofs cover the lower bounds and the ground-state statements.

* [Change of metric and counting](../../TNLean/PEPS/ParentHamiltonian/Gap/StarGap.lean)
  contains `star_gap_of_commuting_ranges` and `gap_of_star_gaps`.
* [Local filters](../../TNLean/PEPS/ParentHamiltonian/Gap/StarDeformation.lean)
  gives `forall_hasEigenvalue_sum_of_local_filters` for arbitrary supports
  meeting pairwise in at most one site.
* [PEPS application](../../TNLean/PEPS/ParentHamiltonian/Gap/IsometricNeighborhoodGap.lean)
  contains `edgeTerms_gap_deform_of_commute`, `isGapped_edgeParent_of_local_gram`
  and `isGapped_edgeParent_of_gram_near_one`.

The [NumPy check](check-peps-star-gap.py) contracts independent two-site
open maps, compares the resulting projections with inverse-conjugated terms
on graphs with cycles, and diagonalizes the sharpness examples. For $n=4$
and $q=0.37$ the gaps are approximately $0.818328$ at $t=1$ and $0.439170$
at $t=10^{-3}$, approaching the lower bound $0.439169$.

```bash
scripts/lake_build_locked.sh TNLean.PEPS.ParentHamiltonian.Gap.IsometricNeighborhoodGap
OPENBLAS_NUM_THREADS=1 python3 docs/new-results/check-peps-star-gap.py
```
