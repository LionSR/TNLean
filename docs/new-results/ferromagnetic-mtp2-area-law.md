# An entanglement area law for ordered transverse ferromagnets

## 1. Statement and scope

Consider finite boxes in $\mathbb Z^d$ with open boundaries, or rectangular
discrete tori, with nearest-neighbour graph distance. The dimension is fixed
and may in particular be **three**. Write $\partial A$ for the set of
undirected nearest-neighbour edges crossing an arbitrary cut $A,B$ of the
sites. Each site has a linearly ordered computational basis $X_i$ of at most
$q$ levels. Take

$$
 H = D + \sum_i K_i,\qquad
 D(x)=\sum_i U_i(x_i)-\sum_{\{i,j\}} J_{ij} f_i(x_i)f_j(x_j).
$$

Here $D$ acts diagonally, $J_{ij}\ge 0$, and each $f_i$ is nondecreasing.
The $U_i$ are arbitrary real functions. Each $K_i$ acts on one site and
is real symmetric tridiagonal in the specified order with nonpositive
off-diagonal entries. Equivalently one can absorb its diagonal into $U_i$.
More generally $D$ can be any submodular diagonal energy, meaning
$D(x\wedge y)+D(x\vee y)\le D(x)+D(y)$.

**Theorem 1 (transverse ferromagnets).** Suppose the interactions have
uniformly bounded range and total interaction norm incident on a site, and
each finite-volume Hamiltonian has a unique ground state with spectral gap
at least $\Delta>0$ above it, uniformly in volume. Then the ground-state
entropy in bits satisfies

$$
 S(\rho_A)\le C_* |\partial A|
$$

with $C_*$ independent of volume and of the shape, size and connectivity of
$A$. It can depend on $d,q$, the interaction bounds and $\Delta$. The gap is
for the whole system. The argument requires neither gaps of restricted
Hamiltonians nor a gapped interpolation nor frustration freeness.

This includes the transverse Ising model with $K_i=-g_i X$, $g_i\ge 0$,
and longitudinal fields of either sign. It also includes spin $S$ with the
usual increasing $S^z$ levels and $K_i=-g_i S^x$. In the latter case the
matrix element between $m$ and $m+1$ is
$-g_i\sqrt{S(S+1)-m(m+1)}/2$. Uniqueness matters if some rates vanish.
The theorem concerns this class of ordered systems. The unrestricted
three-dimensional entropy area law is outside its scope.

**Relation to earlier work.** Aizenman and Warzel [1, Theorem 4.6 and
Corollary 4.7] control entropy by conditional decorrelation of amplitudes
and phases, with a cost depending on a decoupling distance. Their Theorem
6.4 relates conditional decorrelation to conditional binary spin correlations
using FKG. Theorem 1.1 and §7 apply this to the subcritical ferromagnetic
transverse Ising model with finite-range couplings $J_{u-v}$ and transverse
field $b>b_c(d)$. Equation (1.15) gives a logarithmically corrected bound
for rectangular domains. Their conclusions also include mutual information
estimates. Here the finite inequality below charges each binary observation
separately. Exponential decay of **unconditional** threshold covariances
then yields the strict edge bound, without a buffer of logarithmic width.
This distinction concerns the stated estimates. No claim of priority for
the general idea of exploiting positive association is intended.

## 2. A finite entanglement inequality

Write $X=\prod_i X_i$ and give it the product order. A mass function $p$
on $X$ is multivariate totally positive of order two (MTP₂) if

$$
 p(x)p(y)\le p(x\wedge y)p(x\vee y)
 \quad\text{for all }x,y.
$$

Zeros are allowed. For every threshold above the bottom level put
$n_{i,t}(x)=\mathbf 1\{x_i\ge t\}$. Define $h_2(s)=-s\log_2s-(1-s)\log_2(1-s)$
with $0\log 0=0$ and $g(u)=h_2(\min\{1/2,2u\})$ for $u\ge 0$.

**Theorem 2 (finite cut).** Suppose $p$ is an MTP₂ probability and

$$
 |\psi\rangle=\sum_x\sqrt{p(x)}\,|x\rangle .
$$

All threshold covariances are nonnegative, and for every bipartition,

$$
 \boxed{\displaystyle
 S(\rho_A)\le\sum_{i\in A,t}
 g\left(\sum_{j\in B,u}\operatorname{Cov}_p(n_{i,t},n_{j,u})\right).}
$$

For two levels this is one term per site in $A$. With spins
$\sigma_i\in\{-1,1\}$, the argument of $g$ is
$\tfrac14\sum_{j\in B}\operatorname{Cov}(\sigma_i,\sigma_j)$.
The proof also works on two arbitrary finite distributive lattices with
separating families of binary lattice homomorphisms on the two sides.

### Ordered conditioning with zeros

We recall the precise finite order facts used below. On a finite
distributive lattice the four-functions theorem [2] says that for
nonnegative functions with
$f(x)g(y)\le h(x\wedge y)k(x\vee y)$,
$(\sum f)(\sum g)\le(\sum h)(\sum k)$.
Applying it to two fibers gives closure of MTP₂ under marginalization.
Multiplying the mass by an indicator of a sublattice and renormalizing
when its mass is positive preserves the inequality. The threshold maps
preserve meets and joins, so fixing any subset of their values does this.
The FKG inequality follows by taking the four functions to be $pf,pg,p,pfg$
for nonnegative increasing $f,g$. Add constants for bounded signed functions.

We use the following form of Holley's comparison [3]. If probability masses
$\mu,\nu$ obey
$\mu(x)\nu(y)\le\mu(x\wedge y)\nu(x\vee y)$, there is a coupling
$X_-\le X_+$ with these marginals. For completeness, if $f(x)\le g(y)$
for comparable $x\le y$ in the respective positive supports, shift both
functions by the same constant to make them nonnegative. Apply four-functions
to $\mu f,\nu,\mu,\nu g$. In the nonzero case use $f(x)\le g(x\vee y)$,
since the cross inequality forces $\nu(x\vee y)>0$. Thus
$\mu(f)\le\nu(g)$. If $(\mu,\nu)$ were outside the convex hull of
$(\delta_x,\delta_y)$ over these ordered support pairs, strict separation
would give $F(x)+G(y)\le c$ on every such pair but
$\mu(F)+\nu(G)>c$. Take $f=F,g=c-G$ for a contradiction.
This proves the finite coupling assertion directly.

### One binary observation

Let $x$ denote a complete configuration of $A$ and $y$ one of $B$.
Put $m(x)=\sum_y p(x,y)$ and, on its positive support, put

$$
 q_x(y)=p(x,y)/m(x),\qquad
 v_x(y)=\sqrt{q_x(y)},\qquad
 R(y)=\sum_{j\in B,u}n_{j,u}(y),\qquad r(x)=q_x(R).
$$

The partial trace over $A$ equals $\sum_x m(x)|v_x\rangle\langle v_x|$
on this support. If $x\le x'$ then $q_x,q_{x'}$ satisfy the cross
inequality by MTP₂. In an ordered coupling of these rows the probability
of unequal configurations is at most $r(x')-r(x)$, since each strict
increase costs at least one unit of $R$. In particular $r$ is increasing
on the support, and

$$
 1-\langle v_x,v_{x'}\rangle
 \le 1-\sum_y\min\{q_x(y),q_{x'}(y)\}
 =\operatorname{TV}(q_x,q_{x'})\le r(x')-r(x).
 \tag{1}
$$

Equivalently apply the comparison directly to the increasing function
$R+\mathbf1_{\{q_x>q_{x'}\}}$. This proves the last inequality without
constructing a second coupling.

Reveal one threshold bit $T$ of $A$, with probabilities $a,b$ for $0,1$.
A deterministic bit costs zero and can be dropped. Otherwise $m_0,m_1$,
the two conditional laws on **complete** $A$ configurations, satisfy the
cross inequality. Indeed the meet has bit zero and the join has bit one.
Let $(x_k,x'_k)$ be ordered pairs in a coupling with masses $w_k$.
The conditional states $\rho_0,\rho_1$ of $B$ are the respective mixtures
of the pure vectors $u_k=v_{x_k}$ and $v_k=v_{x'_k}$ with these same weights.
Consequently

$$
 \sum_k w_k(1-\langle u_k,v_k\rangle)
 \le m_1(r)-m_0(r)=:\delta,\qquad
 ab\delta=\operatorname{Cov}_m(T,r).
 \tag{2}
$$

This pairing is essential. Total variation between the two classical
$B$ marginals alone does not determine the distance of the quantum states.

Here is a direct proof of the required binary Holevo estimate. Give an
observer the additional classical label $k$, independent of the bit.
Strong subadditivity [4] bounds the information about $T$ in $B$ by its
information in $(B,k)$, hence

$$
 \chi=S(a\rho_0+b\rho_1)-aS(\rho_0)-bS(\rho_1)
 \le\sum_k w_k S(a|u_k\rangle\langle u_k|+b|v_k\rangle\langle v_k|).
$$

For a pair of unit vectors $u,v$, the matrix inside the entropy is the
sum of the outer products of $au+bv$ and $\sqrt{ab}(u-v)$. Their squared
norms are $1-e,e$, with $e=2ab(1-\operatorname{Re}\langle u,v\rangle)$.
The entropy is at most $h_2(e)$ by the entropy bound for a pure ensemble
(or dephase its two-by-two Gram matrix). The function $h_2(\min\{s,1/2\})$
is concave and nondecreasing on $s\ge0$. Jensen and (2) give

$$
 \chi\le g(ab\delta)=g(\operatorname{Cov}_m(T,r)).
 \tag{3}
$$

The equivalent fidelity proof uses **root** fidelity
$F=\|\sqrt{\rho_0}\sqrt{\rho_1}\|_1$. Purifying the two mixtures with
the same label gives overlap $\sum_k w_k\langle u_k,v_k\rangle\ge1-\delta$.
Uhlmann's theorem [5] therefore gives $F\ge1-\delta$. For purifications
attaining $F$ the pure binary mixture has smaller eigenvalue
$(1-\sqrt{1-4ab(1-F^2)})/2\le2ab(1-F)$.
Indeed $1-4ab(1-F)\ge0$, and the difference of the radicand and the square
of this last expression is $4ab(1-F)^2(1-4ab)\ge0$. Discarding the
purifying register cannot increase the Holevo quantity. The previous
argument obtains the same estimate using the explicit coupling alone.

### Iterating the split

Under each branch the remaining bits still separate its positive support
and the vectors $v_x$ are unchanged. For another bit $U$, total covariance
gives

$$
 \operatorname{Cov}_m(U,r) -
 a\operatorname{Cov}_{m_0}(U,r)-b\operatorname{Cov}_{m_1}(U,r)
 = ab\,[m_1(U)-m_0(U)]\,[m_1(r)-m_0(r)]\ge0.
$$

Both brackets are nonnegative by the same ordered coupling. Applying
concavity and monotonicity of $g$ pays for the average of each remaining
term. Induction on the number of bits, starting with a pure state once
the record determines $x$, now bounds $S(\rho_B)$ by the sum of (3) at
the original law. This is the binary chain rule for a classical record
and a quantum system. It uses only one split at a time, so no regularity
of conditional expectations on impossible prefixes is needed. Finally
$\operatorname{Cov}_m(T,r)=\sum_{j,u}\operatorname{Cov}_p(T,n_{j,u})$
and $S(\rho_A)=S(\rho_B)$ by purity. This proves Theorem 2.

## 3. From correlations to edge area

Assume only that for some $C,c>0$ the cross covariances are at most
$C\exp(-c\,d(i,j))$. For $s\in[0,1/2]$ we have
$-s\ln s\le 2\sqrt s(1-\sqrt s)$ and $-(1-s)\ln(1-s)\le s$. Both follow from
$\ln t\le t-1$ with $t=1/\sqrt s$ and $t=1/(1-s)$ respectively,
using continuity at zero. Thus $g(u)\le (2\sqrt2/\ln 2)\sqrt u$.
Subadditivity of the square root and Theorem 2 give

$$
 S(\rho_A)\le \frac{2\sqrt{2C}}{\ln 2}(q-1)^2
 \sum_{i\in A,j\in B} e^{-c\,d(i,j)/2}.
$$

For each pair choose a shortest path and the first boundary edge it
crosses, with inside endpoint $z$. Then $d(i,j)=d(i,z)+d(z,j)$.
After grouping by that edge, allowing both endpoints to range over
the whole graph bounds the contribution per edge by $M(c/2)^2$,
where $M(\gamma)=\sup_z\sum_x e^{-\gamma d(z,x)}$.
In a box or a torus at most $(2r+1)^d$ points lie at distance $r$,
so $M(\gamma)\le\sum_{r\ge0}(2r+1)^d e^{-\gamma r}<\infty$.
One can also take any inside endpoint with $d(i,z)\le d(i,j)$ and
use $d(i,z)+d(j,z)\le3d(i,j)$, giving $M(c/6)^2$ instead.
This proof works for arbitrary shapes and includes the empty cut.

## 4. Why the ground-state law is MTP₂

An MTP₂ kernel is a matrix whose entries are real,
nonnegative and MTP₂ as a mass on the two copies of the configuration
lattice. On a chain the defining inequalities are exactly nonnegativity
of the ordered two-by-two minors, together with entrywise nonnegativity.
Products of such kernels are again of this kind. Indeed
$K(x,z)L(z,y)$ is MTP₂ in $(x,z,y)$ by multiplication of inequalities,
and summing out $z$ preserves MTP₂. Entrywise limits preserve the
inequalities. Restriction to $(x,x)$ does as well.

For the diagonal part $e^{-\tau D}$, the off-diagonal entries vanish
and the diagonal weights are log-supermodular by submodularity of $D$.
Unary terms satisfy the submodular identity with equality. For each
pair interaction this reduces, in the only nontrivial crossing case, to
$J_{ij}(f_i(x'_i)-f_i(x_i))(f_j(x'_j)-f_j(x_j))\ge0$ for ordered
endpoint values.

For a single site, split off the diagonal and write the remaining
$-K_i$ as a sum of symmetric adjacent transitions with rates $g\ge0$.
The exponential of each transition at time $\tau\ge0$ is identity
outside its adjacent block, which is

$$
 \begin{pmatrix}\cosh(\tau g)&\sinh(\tau g)\\
                 \sinh(\tau g)&\cosh(\tau g)\end{pmatrix}.
$$

Its determinant is one. Any ordered minor meeting several consecutive
blocks is either zero or a product of nonnegative entries. Adjacency
is essential here. Alternatively the Euler factor $I+sL$ for this
transition $L$ has block determinant $1-s^2g^2\ge0$ for all sufficiently
small $s\ge0$. Taking powers with $s=\tau/N$ and then the limit gives
the same conclusion. Tensoring with identities on the other sites
multiplies by equality indicators, which are MTP₂.

For generators $L_1,\ldots,L_m$ comprising the diagonal and the
transitions, the finite-dimensional product formula gives

$$
 e^{-\beta H}=\lim_{N\to\infty}
 \left(\prod_{\ell=1}^{m} e^{(\beta/N)L_\ell}\right)^N .
$$

Indeed the one-step product at time $s$ is
$I+s\sum_\ell L_\ell+O(s^2)$ in operator norm. Telescoping the
$N$ factors against $e^{s\sum L_\ell}$ at $s=\beta/N$ gives error
$O_\beta(N^{-1})$. Thus the entire kernel is MTP₂. On the diagonal this
is the usual periodic-time construction, where each matrix multiplication
sums over a time slice and the final endpoints agree.

Writing $E_0$ for the least energy, $e^{-\beta(H-E_0 I)}$ has the same
positivity properties and converges by spectral decomposition to the
ground projection. Under uniqueness this is $|\psi\rangle\langle\psi|$.
A nonzero column, normalized, is a nonnegative ground vector, and its
Born law is the diagonal of that projection, hence MTP₂. This argument
allows zeros, reducibility, and $g_i=0$. No continuity of a spectral gap
under a change of fields is used.

The diagonal projector for $n_{i,t}$ has operator norm at most one.
Its connected correlation with the analogous projector at $j$ is
exactly the classical covariance in Theorem 2. Exponential clustering
for uniformly local gapped interactions with unique ground state [6,7]
therefore gives the hypothesis of §3 with uniform constants. This proves
Theorem 1.

## 5. Examples and limits of the method

* **A sharp binary example.** Put masses $1/2,1/2$ at $00,11$.
  The support is a chain and the law is MTP₂. The bit covariance is $1/4$.
  The vector is maximally entangled, and both sides of Theorem 2 are one bit.
* **A strictly positive law without the lattice condition.** On three bits
  take $p(x)=(1+\epsilon(-1)^{x_1+x_2+x_3})/8$, $0<\epsilon<1$.
  All pairs are independent. At $110,101$ the meet and join have smaller
  mass than either original point. Across $1\,|\,23$ the square-root matrix
  has two nonproportional rows. Its squared singular values are
  $(1\pm\sqrt{1-\epsilon^2})/2$, so the entropy is positive although the
  proposed right side vanishes.
* **A phase obstruction.** The coefficients $(1,1,1,-1)/2$ on two bits
  give an MTP₂ product law but a maximally mixed one-bit reduction.
  Local changes of phase preserve entropy. An arbitrary joint phase can
  change it.
* **Ordered Potts weights.** On any three consecutive ordered colors
  $a<b<c$, the two points $(a,c),(b,b)$ have product of edge weights
  $e^{\tau J}$ for $e^{\tau J\mathbf1_{\{x=y\}}}$, whereas their meet
  $(a,b)$ and join $(b,c)$ give product one. For $\tau J>0$ this violates
  the required inequality in every linear order. This excludes the
  ordered-spin argument for the color-symmetric interaction with more
  than two colors. It says nothing against a Potts area law by other means.

## 6. Formal statements and finite checks

The proof of Theorem 2 is `ProbabilityTheory.IsMTP2.site_entropy_le`
in [QICLean](https://github.com/LionSR/QICLean), module
`QICLean.Probability.MTP2Entropy`. It uses the two-vector decomposition
in §2. The alternate fidelity derivation is included for comparison.
The proof of positivity uses the Euler version of §4 directly on the
full tridiagonal matrix. For ordered rows and columns, a nonzero
crossing product forces a single exchange of adjacent levels, so the
same determinant test applies to all minors simultaneously.

The physical results are in the namespace `ManyBody.Ferromagnet`.
The [box theorem](../../TNLean/PEPS/AreaLaw/Ferromagnet/Box.lean)
and the [periodic theorem](../../TNLean/PEPS/AreaLaw/Ferromagnet/Torus.lean)
are `box_area_law` and `torus_area_law`. They use the actual partial
trace in `ManyBody.regionEntropy`, divided by $\ln 2$. The set of
sites is nonempty. Each interaction term is Hermitian and has a named
nonempty support. A scalar shift on the empty support can be omitted
since it leaves the ground state and gap unchanged. The local bounds
are the support diameter and the sum of operator norms over the
supports incident on one site. The more general
[graph theorem](../../TNLean/PEPS/AreaLaw/Ferromagnet/Spin.lean)
also takes bounds on support size and sphere growth. On boxes and tori
these follow from the dimension and range. The formal bound allows
the constant threshold at the minimum level, so it uses $q$ thresholds
per site and the $M(c/6)$ estimate of §3.

For the pair model, `SpinModel.box_area_law` derives the requisite
order and Hermiticity properties from the [interaction
coefficients](../../TNLean/PEPS/AreaLaw/Ferromagnet/Interaction.lean).
The constructors `SpinModel.ising` and `SpinModel.spinS` respectively
use levels $-1,1$ and $-S,-S+1,\ldots,S$. The gap and uniqueness
remain assumptions about the finite-volume Hamiltonians.

The [scope examples](../../TNLean/PEPS/AreaLaw/Ferromagnet/Obstructions.lean)
include `potts_not_supermodular` for any chain containing three distinct
levels and `phase_violates_bound` for a normalized two-qubit state with
uniform Born law.

From the TNLean checkout, the two commands below build the entry points
and run a numerical check with Python 3 and NumPy.

```sh
scripts/lake_build_locked.sh TNLean.PEPS.AreaLaw.Ferromagnet.Box \
  TNLean.PEPS.AreaLaw.Ferromagnet.Torus TNLean.PEPS.AreaLaw.Ferromagnet.Obstructions
python3 scripts/check_ferromagnetic_mtp2.py --samples 332
```

The [checker](../../scripts/check_ferromagnetic_mtp2.py) includes the
examples of §5, direct diagonalization of binary and three-level chains
with fields of both signs, a vanishing transverse rate and finite
imaginary-time slices. With seed 20261125 the additional 332 positive
laws on 2–7 binary or 2–5 ternary sites give 1,026 nonempty proper prefix
cuts, 12,644 binary splits and 26,203 comparisons of averaged conditional
covariances to their parent values. The conditional entropies use the
singular values of the amplitude matrices. These are floating-point
checks on a reproducible sample. The general proofs are independent
of these calculations.

## References

1. M. Aizenman and S. Warzel, [Entanglement entropy bounds for pure states
   of rapid decorrelation](https://doi.org/10.1007/s00220-025-05324-3),
   *Commun. Math. Phys.* **406**, 171 (2025).
   [Preprint, v2](https://arxiv.org/abs/2406.10194v2).
2. R. Ahlswede and D. E. Daykin, An inequality for the weights of two
   families of sets, their unions and intersections, *Z. Wahrscheinlichkeitstheorie
   verw. Gebiete* **43**, 183–185 (1978). See also S. Fallat et al.,
   [Total positivity in Markov structures](https://arxiv.org/abs/1510.01290), §3.
3. R. Holley, Remarks on the FKG inequalities, *Commun. Math. Phys.*
   **36**, 227–231 (1974). V. Strassen, The existence of probability measures
   with given marginals, *Ann. Math. Statist.* **36**, 423–439 (1965).
4. E. H. Lieb and M. B. Ruskai, Proof of the strong subadditivity of
   quantum-mechanical entropy, *J. Math. Phys.* **14**, 1938–1941 (1973).
5. A. Uhlmann, The “transition probability” in the state space of a
   star-algebra, *Rep. Math. Phys.* **9**, 273–279 (1976).
6. B. Nachtergaele and R. Sims, [Lieb–Robinson bounds and the exponential
   clustering theorem](https://arxiv.org/abs/math-ph/0506030), Theorem 2.
7. M. B. Hastings and T. Koma, [Spectral gap and exponential decay of
   correlations](https://arxiv.org/abs/math-ph/0507008), Theorem 2.8.
