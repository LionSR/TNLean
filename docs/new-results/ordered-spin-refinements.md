# Ordered spins from unconditional correlations

A displacement estimate gives a strict edge area law for coherent MTP₂ states
in every fixed dimension. It covers power laws with exponent above $d+1$ and
a logarithmic endpoint. For the subcritical transverse Ising model in a free
box, comparison with a homogeneous reference gives the bound for every cut,
including with weaker disordered bonds, stronger transverse fields and arbitrary
signed longitudinal fields. No separate gap estimate is needed.

There are two more consequences. An averaged conditional entropy estimate
gives a Schmidt approximation across one specified cut. A converse identifies
exactly which finite generators have MTP₂ heat kernels in a fixed ordered
product basis. [Formal scope and checks](#6-formal-scope-and-checks) distinguishes
the proved implications from the external Ising inputs.

## 1. The finite input

On a finite product of chains $X=\prod_{i\in V}X_i$, let $p$ be a probability
mass function, possibly with zeros, satisfying multivariate total positivity
of order two (MTP₂),

$$
p(x)p(y)\le p(x\wedge y)p(x\vee y).
$$

Use the pure state $\psi=\sum_x\sqrt{p(x)}\,|x\rangle$, and let $S(A)$ be
the base-two von Neumann entropy on $A$, with $B=V\setminus A$. Write
$T_{ia}=\mathbf 1_{\{x_i\ge a\}}$ for each nonconstant threshold of the
alphabet, $c_{ia,jb}=\operatorname{Cov}_p(T_{ia},T_{jb})$, and
$g(u)=h_2(\min(2u,1/2))$ for $u\ge0$, with $h_2$ binary entropy in bits.
The [finite threshold inequality](ferromagnetic-mtp2-area-law.md#2-a-finite-entanglement-inequality)
is

$$
0\le c_{ia,jb},\qquad
S(A)\le\sum_{i\in A,a}g\left(\sum_{j\in B,b}c_{ia,jb}\right). \tag{1}
$$

For completeness, reveal the thresholds on $A$ one site at a time. Each
supported prefix restricts coordinates to intervals, preserving MTP₂.
Ordered prefix events induce stochastically ordered conditional laws by
Holley's inequality. Indeed the meet of a point in the lower event with
one in the upper event lies in the lower event and their join in the upper
event, so the two normalized restricted weights satisfy the cross inequality.
The same applies after the next binary split and for fixed ordered full
assignments on $A$. FKG gives nonnegative covariances.

At a split of weights $a,b=1-a$, couple the high and low completions of
$A$ monotonically. For each ordered pair of completions, couple the
conditional $B$ configurations monotonically. The probability of disagreement
bounds their total variation and is at most the sum of the differences in
threshold means. The square-root conditional vectors have overlap at least
one minus that variation. Joint concavity of root fidelity for the two
mixtures over **full completions** gives $1-F\le\delta$, where $\delta$ is
the sum of threshold mean differences on $B$ for the split. Comparing only
the classical $B$ marginals would miss their coherences.

By Uhlmann's theorem and data processing, the binary Holevo information
is at most the entropy of a mixture of two purifications of overlap $F$.
Its smaller eigenvalue satisfies

$$
\frac{1-\sqrt{1-4ab(1-F^2)}}2\le 2ab(1-F),
$$

by squaring, since $4ab\le1$. Thus the cost is at most $g(ab\delta)$,
with $ab\delta$ the sum of conditional covariances. Deterministic splits
cost zero. The conditional means of increasing observables are increasing
on supported prefixes, by the same meet and join argument. Total covariance
and FKG therefore bound the average conditional covariances by the original
ones. Jensen's inequality applies since $g$ is concave and increasing.
Summing the entropy drops gives (1) because the last conditional states are
pure. These steps require no division by a zero branch mass.

## 2. Directional edge bounds and long tails

Take a rectangular integer box with free edges, or a product of discrete
cycles. Count undirected nearest-neighbor edges once, including for a period
of two. Let $\partial_k A$ be the crossing edges in direction $k$. Write
$z(x,y)=y-x$, using a shortest signed representative along each periodic
axis with a positive sign at a tie. Let $D$ be the set of displacements
realized from $A$ to $B$. Assume $|X_i|\le q+1$ and $0\le c_{ia,jb}\le
f(z(i,j))$ across the cut, with $f\ge0$. Then

$$
S(A)\le q^2\sum_{k=1}^d |\partial_k A|
                 \sum_{z\in D}|z_k|g(f(z)). \tag{2}
$$

**Proof.** For nonnegative $u_i$ of positive sum $u$, concavity gives
$g(u_i)\ge (u_i/u)g(u)$ since $g(0)=0$. When $u=0$ every summand vanishes.
This gives subadditivity. Split (1) into pair costs and use at most $q^2$
threshold pairs per ordered site pair.

For fixed $z$, let $N_z$ count pairs leaving $A$ by that translation, with
the target inside the volume. Peel off a step $e$ along any nonzero
coordinate $k$ toward $z$. Every intermediate vertex lies in the box, and
on a torus translation is everywhere defined. Pairs leaving on this step
inject into $\partial_k A$ by their first edge, since the endpoint in $A$
determines the start. The others inject into the pairs for $z-e$ by moving
the starting point forward by $e$. Hence
$N_z\le|\partial_k A|+N_{z-e}$. Induction from $N_0=0$ gives
$N_z\le\sum_k|z_k|\,|\partial_k A|$. On the torus this argument can count
all pairs related by a given translation, which includes any with the
chosen representative. This proves (2).

For a check of the constant, in a chain cut after site $m$, a positive
displacement $r\le\min(m,|V|-m)$ carries exactly $r$ pairs across the one
boundary edge. Thus the geometric factor cannot in general be removed.

Put $r=|z|_1$. A volume-independent constant for $S(A)\le K|\partial A|$
is

$$
K=q^2\sum_{z\in\mathbb Z^d} r\,g(f(z)) \tag{3}
$$

whenever this sum converges. Equation (2) retains more information for an
anisotropic envelope. For all $t,u\ge0$,

$$
g(u)\ln 2\le 2ut+e^{-t}. \tag{4}
$$

Indeed, with $v=\min(2u,1/2)$, use
$-v\ln v\le vt+e^{-t}-v$ and $-(1-v)\ln(1-v)\le v$.
On $2^k\le 1+r<2^{k+1}$ there are at most $(5\cdot 2^k)^d$ displacements.
For $f(z)=C(1+r)^{-p}$ choose $t=kp\ln 2$. The contribution to (3)
is $O((1+k)2^{(d+1-p)k})$. Thus **$p>d+1$ suffices**, including $p>4$
in three dimensions. At the endpoint, take

$$
f(z)=\frac{C}{(1+r)^{d+1}[\ln(2+r)]^\gamma},\qquad \gamma>2 .
$$

Choosing $t=k(d+2)\ln2$ gives a summable bound
$O(k^{1-\gamma}+2^{-k})$ for $k\ge1$. For $f(z)=Ce^{-cr}$ with $c>0$,
$t=cr$ in (4) retains the full exponential rate up to a linear factor.
These are sufficient conditions. No optimal decay threshold is asserted.
None of (1)–(4) requires a Hamiltonian or a gap.

## 3. Inhomogeneous transverse Ising models in a free box

Use Pauli matrices with $Z$ values $-1,+1$ in that order, and $X$ the unit
flip. On a finite box let

$$
H=-\sum_{e=(i,j)}J_e Z_i Z_j-\sum_i g_i X_i-\sum_i h_i Z_i .
$$

Fix a translation-invariant nonnegative finite-range reference coupling
$\bar J$ and a constant rate $b>0$ so that the zero-longitudinal-field
reference in free boxes obeys, uniformly in volume,

$$
\langle Z_i Z_j\rangle_{\bar J,0,b}
\le C e^{-c|i-j|_1},\qquad i\ne j,\quad C\ge0,\ c>0. \tag{5}
$$

In particular take $b>b_c(\bar J)$ in the subcritical regime of
[Aizenman–Warzel, §1.4 and §7.1, (7.2)–(7.3)](https://arxiv.org/html/2406.10194v2#S7.SS1).
They compare the free finite-volume two-point function to the infinite-volume
one and use exponential decay there. Norm equivalence only changes $c$.
Use their normalization (1.10) for $b_c$. Their sum is over ordered pairs,
so a single unordered bond here carries the sum of both oriented coefficients.
The reference always uses the **same** convention as the target.
For background on sharpness see [Björnberg–Grimmett](https://arxiv.org/abs/0901.0328).
For zero reference bonds the models below are products of independent sites.

**Corollary.** If $0\le J_e\le\bar J_e$ and $g_i\ge b$ everywhere, the
unique ground vector for arbitrary finite signed $h_i$ satisfies (2) on
every cut with $q=1$ and $f(z)=Ce^{-c|z|_1}/4$. In particular (3) gives a
strict area bound depending only on $d,C,c$. There is no path or
finite-volume gap hypothesis.

**Proof.** Positive single-spin rates connect all configurations. One
elementary simplicity proof starts with the nonnegative ground projection.
Its trace is positive, so a nonzero column $w\ge0$ exists. The eigenvalue
equation at a zero of $w$ forces every neighbor to vanish, hence $w>0$.
For another real ground vector $v$, the vector
$v-(\min_x v_x/w_x)w$ is nonnegative with a zero and must vanish. Apply
this to the real and imaginary parts for complex vectors. The projection
is nonnegative because the model has MTP₂ kernels by §5. Its normalized
diagonal is MTP₂ by restriction and passage to the zero-temperature limit.
A global phase of the ground vector has no effect on entropy.

Fix a box and $\beta>0$. For $N\ge3$ and $\tau=\beta/N$, write
$D(x)=\sum_e J_e x_i x_j+\sum_i h_i x_i$ for spins $x_i=\pm1$.
The transfer matrix with arbitrary scalar shift $E$ is

$$
T_\tau(x,y)=e^{\tau(E+D(x))}
 \prod_i\begin{cases}
 \cosh(\tau g_i)&x_i=y_i,\\
 \sinh(\tau g_i)&x_i\ne y_i .
 \end{cases}
$$

Taking the normalized diagonal of $T_\tau^N$ gives the one-layer law.
Indeed, expand matrix multiplication with the two endpoints identified.
The vertical factors are proportional to $e^{k_i x_i y_i}$ with
$k_i=\tfrac12\ln\coth(\tau g_i)>0$. Their constants and the shift cancel
in the normalization. Thus the model is a finite classical ferromagnet on
the time circle with spatial bonds $\tau J_e$ and fields $\tau h_i$.
Repeated bonds add and loops contribute constants.

At distinct sites on this layer the following two inequalities apply.

1. [Ding–Song–Sun, Corollary 1.3, (1.4)](https://arxiv.org/pdf/2107.09243)
   bounds the connected correlation in arbitrary signed fields by the
   zero-field two-point function with the same couplings. No monotonicity
   under scaling a signed field is needed.
2. At zero field the derivative of a two-point function with respect to
   a bond is a covariance of spin products, nonnegative by
   [Kelly–Sherman](https://doi.org/10.1063/1.1664600).
   Replacing $J$ by $\bar J$ and each $g_i$ by $b$ increases the spatial
   and vertical couplings weakly, since $\coth$ decreases on $(0,\infty)$.
   The zero-field two-point function is therefore bounded by the reference.

Now $T_0=1$ and $T'_0=E\,1-H$. The diagonal derivative is $E+D(x)$,
a single difference contributes $g_i$, and two or more differences give
zero derivative. The product limit gives $T_{\beta/N}^N\to e^{-\beta(H-E1)}$.
Take $N\to\infty$ first, then $\beta\to\infty$, choosing each shift equal
to its own ground energy. The limiting projection has positive trace,
so both normalization and the finite spin moments pass to the limit.
This proves

$$
\langle Z_i;Z_j\rangle_{J,h,g}\le \langle Z_i Z_j\rangle_{\bar J,0,b}.
$$

Since $Z_i=2T_i-1$, the threshold covariance is exactly a quarter of
the left side. Equations (2) and (5) finish the proof.

**Scope relative to earlier work.** [Aizenman–Warzel, CMP 406, 171
(2025)](https://doi.org/10.1007/s00220-025-05324-3), Theorem 1.1(1),
(1.15), gives a logarithmic factor for rectangular regions of the homogeneous
subcritical model. Their Corollary 4.7 already gives a strict bound under
suitable conditional decoupling and bounded onset distance. Their §7.1
also uses a quantum conditional form of Ding–Song–Sun. Here (1) uses
unconditional correlations and gives a strict bound in that free-box
application for arbitrary regions and the stated inhomogeneous models.
No assertion is made about a periodic reference comparison or the ordered
phase.

**Local changes of basis.** If the signs of nonzero Ising bonds have
positive product around every cycle, assign vertex signs by multiplying
bond signs along paths from a root in each component. The cycle condition
makes the signs path-independent. Apply $X_i$ at the negative vertices.
This makes all bonds nonnegative and only changes the allowed signs of
longitudinal fields. The same bound holds if the absolute bonds obey the
comparison, including nearest-neighbor antiferromagnets on bipartite graphs
in the stated geometry. For spin $S$, reversing the ordered $S^z$ basis
negates $S^z$ and preserves $S^x$. Phases of independent Hermitian adjacent
hoppings can be removed recursively by a diagonal unitary along each local
chain. These product unitaries preserve every cut entropy. The spin-$S$
observations transfer applicable ordered-spin estimates and supply no
new Ising comparison for multilevel spins.

## 4. One-cut approximation by conditioning a shell

Write $A=S\sqcup I$, with shell $S$ and interior $I$. For a supported
shell label $s$, write $p_s=\Pr(S=s)$, let $\psi_s$ be the normalized
square-root vector of the conditional law on $I,B$ and let $S_s$ be its
entropy in bits. Then

$$
\sum_s p_s S_s\le L,\qquad
L=\sum_{i\in I,a} g\left(\sum_{j\in B,b}c_{ia,jb}\right). \tag{6}
$$

Each row is MTP₂. For increasing threshold bits $U,V$ on the two remaining
parts, the conditional mean $m(s)=\mathbb E[V\mid S=s]$ increases on the
support by ordered conditioning. The covariance difference is

$$
\operatorname{Cov}(U,V)-\mathbb E[\operatorname{Cov}(U,V\mid S)]
=\operatorname{Cov}(U,m(S))\ge0
$$

by FKG. Apply (1) in each row, average and use Jensen to obtain (6).
A pointwise comparison would fail even for the law supported on the chain
$000<011<111$ with masses $0.05,0.05,0.90$ in order $(S,I,B)$. The two
remaining bits have covariance $0.25$ at $S=0$, unconditional covariance
$0.0475$, and averaged conditional covariance $0.025$.

Let $\lambda_s$ be the largest squared Schmidt coefficient and choose a
unit product vector $\eta_s$ with overlap $\sqrt{\lambda_s}$ with $\psi_s$.
Restore the shell label coherently in

$$
w=\sum_{s:p_s>0}\sqrt{p_s\lambda_s}\,|s\rangle\eta_s,\qquad
\phi=w/\|w\|.
$$

Orthogonality of shell labels gives
$\langle\psi,w\rangle=\|w\|^2=\sum_s p_s\lambda_s>0$.
The Schmidt rank across $SI\mid B$ is at most $\prod_{i\in S}|X_i|$.
For trace distance $D$ equal to half the trace norm of the difference of
pure-state projectors,

$$
D(\psi,\phi)^2=1-|\langle\psi,\phi\rangle|^2
=\sum_s p_s(1-\lambda_s)
\le\sum_s p_s(-\ln\lambda_s)\le(\ln2)L. \tag{7}
$$

If $d(I,B)\ge\ell$, split (6) into pair costs. The interior pairs form a
subset of the crossing pairs of $A$, all with $r\ge\ell$. Thus (7) is at
most $(\ln2)q^2|\partial A|\sum_{|z|_1\ge\ell}|z|_1g(f(z))$.
For $f(z)=Ce^{-cr}$ this is bounded by
$K|\partial A|(1+\ell)^{d+1}e^{-c\ell}$ by (4). Indeed, for $d\ge1$
there are at most $2^d\binom{r+d-1}{d-1}$ choices per radius, and
$1+\ell+m\le(1+\ell)(1+m)$. The summable power and logarithmic tails
also tend to zero per unit boundary.

This is an existence statement for one cut. It gives no simultaneous
network or preparation algorithm. Compare [Aizenman–Warzel, Theorem 3.1
and §7.1](https://arxiv.org/html/2406.10194v2), where a buffer controls
fidelity via conditional decoupling. Here the input is the unconditional
threshold covariance of a finite MTP₂ law.

## 5. Which generators have MTP₂ heat kernels?

Fix the product order on $X$. For a matrix $L$ on $X$, the following are
equivalent.

* For every $t\ge0$, $K_t=\exp(tL)$ is real nonnegative and MTP₂ as a
  weight on **both** endpoints $(x,y)\in X\times X$.
* $L$ is real, $L_{xx}$ is supermodular as a function of $x$, and the
  off-diagonal entries are nonnegative rates for one-coordinate moves to
  adjacent levels, depending only on the site and ordered pair of levels.
  All other off-diagonal entries vanish.

The diagonal is independent of the rates. For a real symmetric Hamiltonian
put $L=-H$. Then $H_{xx}$ is submodular and the allowed rates are symmetric.

**Necessity.** Use $K_t=1+tL+O(t^2)$ entrywise at zero. Reality and
off-diagonal nonnegativity follow immediately. Compare $(x,x)$ and $(y,y)$
in the lattice inequality and read the linear terms to get supermodularity
of the diagonal. Next compare $(x,y)$ and $(z,z)$ with $x\ne y$. If both
resulting meet and join are off-diagonal, the inequality forces
$tL_{xy}+O(t^2)\le O(t^2)$, hence $L_{xy}=0$. For two changed coordinates,
choose $z$ at the upper endpoint of one and the lower endpoint of the
other. For a skipped level choose $z$ strictly between the two levels
there. This rules out both kinds of move.

For levels $a<b$ and ordered spectators $u\le v$, set
$x=(a,u), y=(b,u), X'=(a,v), Y'=(b,v)$. Comparing $(x,y)$ with $(X',X')$
gives $L_{xy}\le L_{X'Y'}$. Comparing $(X',Y')$ with $(y,y)$ gives the
reverse inequality. Arbitrary spectators compare through their meet.
Interchanging the two endpoint coordinates gives the reverse directed
rates as well.

**Sufficiency.** The diagonal exponential is supported on equal endpoints,
and its lattice inequality there follows from supermodularity. A single
directed adjacent jump exponentiates to an identity with one nonnegative
entry just above or below the diagonal. All ordered two-by-two minors
are nonnegative. Tensor with the identity on spectators. Products of
kernels preserve MTP₂ by multiplying the weights on successive endpoints
and marginalizing the shared coordinates by the four-functions theorem.
The Lie product formula and closure under limits give the asserted kernel.
Equivalently one can use $1+tK$ for a whole tridiagonal site rate $K$ at
small $t$, as in the [original proof](ferromagnetic-mtp2-area-law.md).

**Comparison and scope.** On a single chain, the infinitesimal restriction
to tridiagonal Metzler matrices already occurs in Schwarz's theory of
totally nonnegative systems, which controls minors of every size. See
[Margaliot–Sontag, Automatica 101 (2019), pp. 5–6](https://sontaglab.org/FTPDIR/margaliot_sontag_totally_positive_automatica2019.pdf).
For binary continuous-time single-flip Markov systems,
[Liggett, Theorem 1.6](https://arxiv.org/pdf/math/0507392) proves necessity
of independent flips for preservation of all FKG lattice laws on at least
four sites, with exceptions at two and three. Here one imposes the joint
lattice inequality on the kernel itself. The equivalence holds for every
number of sites, arbitrary finite chains, a free diagonal and possibly
directed moves. No general priority claim is intended.

For $\kappa>0$, $H=-X_1-X_2-\kappa X_1X_2$ has the unique ground vector
$|++\rangle$. Its eigenvalues in the $X$ basis are $-2-\kappa,\kappa,\kappa,
2-\kappa$. The uniform Born law is MTP₂, but the simultaneous flip
violates the kernel condition in the $Z$ basis. Thus the converse
characterizes this fixed-basis kernel argument only. It places no such
restriction on every ground law and gives no unrestricted area law or
color-symmetric Potts theorem.

## 6. Formal scope and checks

All names below are in `ManyBody.Ferromagnet`. The entropy of a reduced
state is in nats in the underlying library, so the area theorems divide
by $\ln 2$. The shell theorem already uses nats on the right of (7).

| Result | Lean entry point |
| --- | --- |
| Finite pair estimate from the QICLean threshold inequality | [`regionEntropy_le_pairs`](../../TNLean/PEPS/AreaLaw/Ferromagnet/PairCost.lean) |
| Crossing count, free and periodic translations | [`Translations.count`, `boxTranslations`, `torusTranslations`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Displacement.lean) |
| (2)–(4), power, endpoint and exponential convergence | [`anisotropic_area`, `moment_area`, `power_area`](../../TNLean/PEPS/AreaLaw/Ferromagnet/CovarianceArea.lean), [`summable_log_cost`, `summable_exp_cost`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Moment.lean) |
| Simple ground space for positive binary flip rates | [`SpinModel.simple_ground`](../../TNLean/PEPS/AreaLaw/Ferromagnet/SimpleGround.lean) |
| Transfer weights and the two limits | [`SpinModel.slice`, `SpinModel.compare_ground`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Cylinder.lean) |
| Ising comparison and area bound | [`ising_ground_comparison`, `ising_cylinder_area`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Subcritical.lean), [`ising_comparison_area`](../../TNLean/PEPS/AreaLaw/Ferromagnet/IsingComparison.lean) |
| (6) and existence with the rank and error in (7) | [`avg_shellEntropy_le`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Shell.lean), [`shell_approximation`](../../TNLean/PEPS/AreaLaw/Ferromagnet/ShellRank.lean) |
| Generator equivalence and the Hamiltonian version | [`generatesMTP2_iff_sites`, `isTransverseFerromagnet_iff_generatesMTP2`](../../TNLean/PEPS/AreaLaw/Ferromagnet/Generator.lean) |

The Ising implication in Lean takes three explicit inputs. They are the two
finite transfer-matrix inequalities (`IsCylinderFieldComparison` and
`IsCylinderCouplingComparison`) and the reference estimate (5).
The identification of the finite weights with classical Ising couplings
and the invocation of the cited results are paper arguments. No external
estimate is declared as a Lean axiom. The geometric tail after (7), local
changes of basis and the two-spin example are analytic corollaries.

From the repository root, with the pinned Lean dependencies and Python
3.10 or later with NumPy, run

```sh
scripts/lake_build_locked.sh TNLean.PEPS.AreaLaw.Ferromagnet.Subcritical \
  TNLean.PEPS.AreaLaw.Ferromagnet.ShellRank
python3 scripts/check_ordered_spin_refinements.py
python3 scripts/check_ferromagnetic_mtp2.py --samples 332
```

The first Python script checks 24,512 directional inequalities over every
subset and every nonzero realized displacement in the $3\times3$,
$2\times4$ and $1\times2\times3$ boxes and tori. It checks coherent shell
truncation with forbidden labels, all eight field sign patterns on a
three-site chain, elementary transfer weights, and failures of the kernel
test from a wrong diagonal, a skipped level, spectator dependence and a
double flip. The second script rechecks the finite input. Floating-point
examples serve as regression checks only.
