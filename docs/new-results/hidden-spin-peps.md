# Critical PEPS from hidden spins

A square-lattice PEPS can record the four edge letters at each vertex and still
hide the order parameter of a critical spin system. Its order parameter can be
read back by **independent local measurements**. This gives bounds for every
Hamiltonian with the specified ground space, even with complex matrix entries
and competing local terms.

Write $L\ge3$ for the side of the square torus. All local dimensions and model
parameters are fixed as $L$ grows. For a Hermitian $H=\sum_i h_i$ supported
termwise on $S_i$, write $J_i=\|h_i\|$ and $K=2\sum_i |S_i|^2J_i$.

| State | Conclusion | Status |
| --- | --- | --- |
| Critical Ising, $D=2,d=16$ | Unique ground line and $K=O(L^2)$ imply $\Delta=O(L^{-7/4})$ | Lean finite inequality given a separated two-point bound |
| Same state | Depth $\Omega(L)$ at sufficiently small **fixed** trace-norm error, for the local channel model below | Lean finite inequality given two block moments |
| Same state, bounded $\lvert S_i\rvert$ and $\sum_i J_i=O(L^2)$ | Every exact unique parent has $\Delta=O(L^{-2})$ | Lean finite inequality given a cross moment and two second moments |
| Critical integer Potts $q>4$, $D=q,d=q^4$ | Canonical gap $\exp[-\Theta(L)]$, arbitrary exact unique parent under the preceding bounds has gap at most $\exp[-\Omega(L)]$ | Lean tensor, canonical gap and exact-parent comparison. Analytic Potts dynamics input |
| Bare $\mathbb Z_9$ group projector, $D=12$, rank $2376$ | Exponential gap upper bound for the exact 81-dimensional space with bounded term diameters and $\sum_i J_i=O(L^2)$ | Separate analytic application |

**Scope and prior work.** The equilibrium-state construction and reversible-chain
correspondence are classical [Verstraete et al., quant-ph/0601075v2, pp. 1–3](https://arxiv.org/abs/quant-ph/0601075v2).
Critical injective PEPS were already exhibited on the hexagonal lattice
[Pérez-García et al., 0707.2260v1, Sec. VI.A](https://arxiv.org/abs/0707.2260v1).
For frustration-free systems see also [Masaoka, Soejima and Watanabe,
2406.06415v3, Theorems 1 and 2](https://arxiv.org/abs/2406.06415v3).
The contributions here are the finite hidden-spin and variational inequalities,
their combination at fixed error, and the comparisons below for these particular
tensors. No claim of priority for the general phenomena is intended.
[Ge, Molnár and Cirac, 1508.00570v2, Eqs. (3), (5) and the uniform-gap
condition on p. 4](https://arxiv.org/abs/1508.00570v2) require gap control
for rapid preparation. These are examples where even the endpoint fails that
test. They leave the conditional preparation results in [#11420](https://github.com/LionSR/TNLean/pull/11420)
and the polar construction in [#11414](https://github.com/LionSR/TNLean/pull/11414) intact.

## 1. A local reading of the classical spins

On a finite simple graph put one $q$-letter maximally entangled pair on each
edge. Denote the common edge variable by $t_e$, and the list at $v$ by $t_v$.
Take any strictly positive table $w_v(t_v,s_v)$, where $s_v$ is a hidden spin.
Use the diagonal site map
$$
W_v(t_v)=\sum_s w_v(t_v,s),\qquad
P_v|t_v\rangle=\sqrt{W_v(t_v)/W_{v,\max}}\,|t_v\rangle .
$$
It is invertible. In Lean we omit the scalar $W_{v,\max}^{-1/2}$ and use
unnormalized pairs. These choices multiply the vector by a single positive
scalar. Each matched configuration determines exactly one edge assignment,
and every mismatch has zero amplitude. The joint law is therefore
$$
\pi(s,t)=Z^{-1}\prod_v w_v(t_v,s_v),\qquad
\mu(t)=Z^{-1}\prod_v W_v(t_v)=|\psi_t|^2
$$
for the normalized vector. Let $\nu$ be the spin marginal. Given $t$, draw
each $s_v$ independently with probabilities $w_v/W_v$. This works site by
site even on arbitrary physical input letters. For any spin function $f$ the
diagonal operator $Df$ given by this average preserves its support bound and
supremum bound, and
$$
\langle Df\rangle_\psi=\mathbb E_\nu f,\qquad
D(fg)=Df\,Dg\quad\text{for disjoint supports}.
$$
In particular for $m_v=D x_v$, $x_v=x_v(s_v)$, all off-diagonal covariances
agree, and conditional independence gives
$$
\operatorname{Var}_\mu\sum_v m_v
=\operatorname{Var}_\nu\sum_v x_v
-\sum_v\mathbb E_\mu\big[D(x_v^2)-m_v^2\big].
$$
For spins $\pm1$ the lost variance is precisely $\sum_v\mathbb E(1-m_v^2)$.
This distinguishes measuring a spin from replacing it deterministically by
its conditional mean. For a nonlinear test on a block we average the **whole
test**.

For $w_v=\prod_{e\ni v} b(s_v,t_e)$, summing edge letters independently gives
$\nu(s)\propto\prod_{uv}(bb^{\mathsf T})_{s_u s_v}$. The Ising choice
$b(s,t)=1+rst$, $r=\sqrt{\sqrt2-1}$, gives
$2(1+r^2s_us_v)$ per edge, i.e. zero field and $\tanh K_{\rm Ising}=\sqrt2-1$.
At a vertex with $k$ plus letters the two weights are
$(1+r)^k(1-r)^{4-k}$ and its $k\leftrightarrow4-k$ partner. In particular
$W_{\min}=2(1-r^2)^2$ at $k=2$ and $W_{\max}=2(1+6r^2+r^4)$ at $k=0,4$.
The ratio of the smallest to largest singular value stays strictly positive
independently of volume.

## 2. A variational bound for arbitrary parents

If $\psi$ is a normalized ground vector of energy $E$ and $F=F^\dagger$
sends it perpendicular to the **whole** ground space, then
$$
2\Delta\|F\psi\|^2
\le 2\langle F\psi,(H-E)F\psi\rangle
=\langle\psi,[F,[H,F]]\psi\rangle .
$$
For $F=\sum_v a_v-c$ with diagonal one-site contractions, both commutators
with $h_i$ see only the sites in $S_i$. Thus $\Delta\|F\psi\|^2\le K$.
For a unique ground line and centered spin sum, take $a_v=m_v$ for
$|x_v|\le1$. Spin variance at least $|V|+R$ implies $\Delta R\le K$.

There is a shorter route with two disjoint regions $A,B$. For the centered
sum over their union, $(u+v)^2\ge4uv$ applied to the two sums of $m_v$ gives
$$
\Delta\,4|A||B|b\le K\quad\text{if}\quad
\mathbb E_\nu x_i x_j\ge b\quad(i\in A,\ j\in B).
$$
Hence for the critical Ising tensor, $|A|,|B|\ge\alpha L^2$,
$b=cL^{-1/4}$, $\alpha,c>0$ and $K\le CL^2$ give
$\Delta\le C/(4\alpha^2 c L^{7/4})$. There is no assumption on correlations
within a region.

The useful form for comparing dynamics takes any real diagonal $F=f$. The
double commutator has entries $-H_{xy}(f(x)-f(y))^2$. Thus
$$
2\Delta\mathbb E_{|\psi|^2} f^2
\le\sum_{x,y}|\psi_x\psi_y H_{xy}|(f(x)-f(y))^2
\le\sum_i J_i\sum_{x,y}|\psi_x|^2 R_i(x,y)(f(x)-f(y))^2 .
$$
Here $R_i\ge0$ need only be at least one for pairs on the support of $\psi$
agreeing outside $S_i$. Indeed, expand by terms, use
$2|\psi_x\psi_y|\le|\psi_x|^2+|\psi_y|^2$ and exchange $x,y$ in the second sum.
In applications $R_i$ is a block resampling kernel divided by a lower bound
on its positive conditional probabilities. This proof also covers phases,
zeros and degeneracies.

## 3. Two Ising estimates and a fixed-error depth bound

The following two inputs from critical Ising theory are external.

1. [Bayraktaroglu and Izyurov, 2506.11324v1, Theorem 13](https://arxiv.org/abs/2506.11324v1),
   last formula, gives uniform convergence of the rescaled untwisted two-point
   function on separated points of the flat torus. Use the square torus with
   mesh $1/L$, zero field, periodic spins and the critical nearest-neighbor
   coupling. Equations (2.18)–(2.19) give continuity away from coincidence
   and positive normalization near coincidence. Choose distinct nearby points
   and then small closed squares about them on whose product the limit is
   bounded below by a positive constant. Their lattice sets $A,B$ have at
   least $\alpha L^2$ sites each and distance greater than $\rho_0 L$ for
   fixed $\alpha,\rho_0>0$ and all large $L$. Uniform convergence gives
   $\mathbb E s_i s_j\ge c L^{-1/4}$ throughout $A\times B$.
2. [Chelkak, Hongler and Izyurov, 1202.2838v3, Theorem 1.2](https://arxiv.org/abs/1202.2838v3)
   for one spin gives a bound $C r^{-1/8}$ at the center of a square of
   radius $r$ with plus boundary at criticality. Rescale to a fixed bounded
   simply connected square and absorb the mesh convention and small radii
   into $C$. This bounds the absolute mean for **any** fixed boundary.
   Indeed the one-site conditional plus probability increases in each
   neighbor, so common uniform random numbers couple finite heat baths
   between the minus and plus boundary chains. They converge by strict
   positivity, and spin flip exchanges the extreme boundaries.

Put $X_A=L^{-15/8}\sum_{i\in A}s_i$ and similarly $X_B$. The first estimate
gives $\mathbb E X_A X_B\ge\kappa=\alpha^2 c$. For a four-tuple let $r$ be
its smallest pairwise torus sup distance. For $r\ge4$ condition on the
exterior of disjoint embedded squares of radius $\lfloor r/4\rfloor$ at
the four marked sites. There are no edges between squares, hence the four
center spins are conditionally independent. The second estimate gives
$$
|\mathbb E s_i s_j s_k s_l|\le C'(1+r)^{-1/2},
$$
including smaller $r$ and repeated indices by enlarging $C'$. Bound the
right side by the sum of the six pair bounds. A fixed pair contributes
$O(L^2\sum_{d\le L}(1+d)^{1/2})=O(L^{7/2})$, and the other two indices cost
$L^4$. Thus $\mathbb E(X_A^4+X_B^4)\le M$ uniformly. This argument avoids
assuming that a separated four-point asymptotic is valid at collisions.

For $t>0$ let $c_t(x)=x/\max(t,|x|)$. The inequality
$$
2t^2xy\le x^4+y^4+2t^4c_t(x)c_t(y)
$$
is immediate for $xy\le0$. Otherwise write $x=c_t(x)m(x)$ for
$m(x)=\max(t,|x|)$ and use $2m(x)m(y)\le m(x)^2+m(y)^2$ and
$t^2 m(x)^2\le t^4+x^4$. With $t^2=M/\kappa$, the physical contractions
$D c_t(X_A)$ and $D c_t(X_B)$ have zero means by spin flip, and correlation
at least $\eta=\kappa^2/(2M)>0$.

For a depth-$T$ circuit with product input, disjoint backward cones imply
factorization of the output on the two tests. The library's trace-norm
perturbation bound gives target correlation at most
$\varepsilon(3+\varepsilon)$ when their graph distance exceeds $2T$.
Here $\varepsilon$ bounds the full trace norm of the state difference.
Consequently any fixed $\varepsilon$ with $2M\varepsilon(3+\varepsilon)<\kappa^2$
forces $2T>\lfloor\rho_0 L\rfloor$. The model is
`QuantumCircuit.IsApproxConversion` in graph geometry, with unbranched
trace-preserving local gates, local ancillas and discarding. The argument
requires finite propagation speed and product input. It makes no claim
about instantaneous classical broadcast, postselection or preshared entanglement.

## 4. Canonical and arbitrary parents

All gaps here use **rate one per coordinate**. This section is formalized for
finite systems. The derivation of the classical Ising hypotheses in Section 3
and the marginal dynamics comparison in Section 5 remain analytic.

### Exact canonical gap

Write $p(t)=\prod_v W_v(t_v)$ and $Z=\sum_t p(t)$. For a complex test
$f$ let $E_e f$ be its conditional mean with the letters off $e$ fixed.
The rate-one heat-bath gap $\lambda_Y$ is the largest $\gamma$ satisfying
$$
\gamma\sum_t p(t)|f(t)|^2\le\sum_e D_e(f),\qquad
D_e(f)=\sum_t p(t)|f(t)-E_e f(t)|^2
$$
whenever $\sum_t p(t) f(t)=0$. Real and complex tests give the same
constant by splitting into real and imaginary parts. The graph is finite
and simple with no isolated vertices, at least one edge and $q\ge2$.
The incident letters at each vertex are identified bijectively with the
physical basis. Every local weight is positive.

Let $Q_e$ be the orthogonal projector onto the complement of the **actual
two-site PEPS image** at $e=uv$. Put $H_{\rm can}=\sum_e Q_e$.
It has the unique ground line $\mathbb C\psi$ by injectivity.
At fixed other legs the two-site image is the line
$$
\sum_{t_e}\sqrt{W_u(t_u)W_v(t_v)}\,|t_e,t_e\rangle .
$$
To see the restriction on global kernel vectors, fix the exterior letters.
The remaining slice lies in the span of columns of the cut coefficient
matrix by injectivity of the complementary region. All columns vanish
on a mismatch at $e$. On matched records differing only at $e$, the two
rows are proportional by the ratio of PEPS amplitudes. This follows from
the product formula, including when both entries in a column vanish.
Consequently every vector in $\ker Q_e$ vanishes on an $e$-mismatch, and
its ratio to $\psi$ on matched configurations is independent of $t_e$.

The isometry $U:L^2(p)\to\mathcal H$ sends $f$ to $\psi f$ on matched
records and zero elsewhere. The exterior determines all letters other
than $t_e$. Thus $U E_e f$ is a multiple of the PEPS slice at each fixed
exterior and belongs to $\ker Q_e$. The preceding ratio property gives
$U(f-E_e f)\perp\ker Q_e$, by summing each conditional residual. Hence
$$
Q_e U=U(I-E_e).
$$
Self-adjointness makes the orthogonal complement of the matched subspace
invariant as well. On configurations mismatched at $e$, $Q_e$ acts as
the identity. Every unmatched configuration pays at least once in
$\sum_e\|Q_e u\|^2$. A centered nonconstant one-coordinate function has
Rayleigh quotient at most one. This proves
$\Delta(H_{\rm can})=\lambda_Y$, including the possible endpoint one.

### All exact parents

Suppose $H=\sum_i h_i$ is Hermitian with exactly the same ground line,
$|S_i|\le k$, $k\ge1$, and $W_v(a)\le R W_v(b)$ for all local records
and some $R\ge1$. Write $I_i$ for the edges internal to $S_i$ and
$\ell_e=\sum_{i:e\in I_i}J_i$ for their incident strength. Define
$$
C(q,k,R)=q^{2k^2}(2k^2)^2 R^k .
$$
For every centered complex $f$ the checked comparison is
$$
2\Delta(H)\sum_t p(t)|f(t)|^2
\le C(q,k,R)\sum_e \ell_e D_e(f).
$$
In particular $\ell_e\le J$ implies $\Delta(H)\le C(q,k,R)J\lambda_Y/2$.
Only the sum of the interactions needs to be Hermitian. The individual
terms can have any signs and need not preserve the ground line.

Indeed, apply the resampling inequality of Section 2 to the real and
imaginary parts of $f$, extended by zero on mismatches. At fixed exterior
of $S_i$ only edges in $I_i$ can change. Use the indicator of this
relation for the resampling bound. In a fiber $F$ with the other edge
letters fixed, the ratios of any two weights are at most $R^k$ and
$|F|\le q^{k^2}$, since $|I_i|\le k^2$. Put
$$
D_F=\sum_{z\in F}\sum_{e\in I_i}p(z)|f(z)-E_e f(z)|^2.
$$
Join $x,y\in F$ by changing one letter at a time. Subtract the common
conditional mean at each step. Each of the at most $2k^2$ resulting
residuals times $\sqrt{p(x)}$ is bounded by $\sqrt{R^k D_F}$. Squaring
and summing over all ordered pairs in $F$ gives at most $C(q,k,R)D_F$.
Sum over fibers and terms. This proof trades a large explicit constant
for a short path comparison uniform in the system size.

On the square torus with homogeneous incidence factors
$w_v(t_v,s)=\prod_{e\ni v} b(s,t_e)$, even $\sum_i J_i\le JL^2$ suffices.
Sum the inequality over the $L^2$ translates of $f$. The weighted norm is
unchanged. For each fixed edge its translates contribute at most
$2\sum_j D_j(f)$, by counting both choices of the first endpoint.
Also $\sum_e\ell_e\le k^2\sum_i J_i$. Thus
$$
\Delta(H)\le C(q,k,R) k^2 J\lambda_Y .
$$
No translation symmetry of $H$ or bound on the diameters of the $S_i$
is used. The two comparisons are stated in Lean as implications between
gap lower bounds, so they do not require selecting a minimizing function.

### Inverse square from second moments

Here is the finite graph argument behind the stronger Ising result.
It follows the projection and light-cone method of
[Gosset and Huang, 1509.06360v3, Theorem 1 and Eqs. (3), (9), (15)](https://arxiv.org/abs/1509.06360v3)
for frustration-free systems, with a second-kind Chebyshev recurrence
in place of an exponential approximation. It works directly on a torus
and uses the norms of the perturbed vectors.

Consider orthogonal projectors annihilating $\psi$, with supports of graph
diameter at most $r$ and overlap degree at most $g$. Suppose their sum
is at least $\gamma\ge0$ on $\psi^\perp$. Color the supports in $g+1$
layers. Let $S$ apply each complementary projector once in layer order,
$D=S^\dagger S$, and $b=(g+1)^2$. For $x\perp\psi$,
$$
(b+\gamma)\|Dx\|^2\le (b+\gamma)\|Sx\|^2\le b\|x\|^2 .
$$
The second bound uses QICLean's
`ContinuousLinearMap.norm_sq_complementProd_le_of_gap`, a conservative
form of [Anshu, Arad and Vidick, 1602.01210v3, Lemma 2 and Corollary 3](https://arxiv.org/abs/1602.01210v3).
The number of noncommuting projectors is bounded by the overlap degree.

Let $v=A\psi$, $w=B\psi\perp\psi$ and suppose the supports of $A,B$ are
farther apart than $2r(g+1)m$. For $0\le j<m$ one has
$\langle v,D^j w\rangle=\langle v,w\rangle$. Starting at $B$, discard
every factor disjoint from the current support, since it commutes through
to $\psi$. Each disjoint layer grows the support by at most $r$. All
retained factors therefore commute past $A^\dagger$ and fix the bra.
This proves the moment identity even for macroscopic supports.

Set $u_0=0$, $u_1=w$, $u_{j+2}=2D u_{j+1}-u_j$. Each $u_j\perp\psi$.
Self-adjointness gives the conserved quantity
$$
\|u_j\|^2+\|u_{j+1}\|^2-2\operatorname{Re}\langle D u_j,u_{j+1}\rangle
=\|w\|^2 .
$$
Subtract $\|u_{j+1}-D u_j\|^2$ and use the contraction bound to obtain
$\gamma\|u_j\|^2\le(b+\gamma)\|w\|^2$. By induction the exact moments
give $\langle v,D^a u_j\rangle=j\langle v,w\rangle$ for $a+j\le m$.
Cauchy–Schwarz at $j=m$ yields the checked estimate
$$
\gamma m^2 |\langle v,w\rangle|^2
\le (b+\gamma)\|v\|^2\|w\|^2.
$$

For the canonical Ising parent take $r=1$, $g=8$ by counting all edges
at either endpoint. Decode the two rescaled magnetizations $X_A,X_B$
from Section 3. Spin reversal centers them, decoding preserves the cross
moment and conditional expectation contracts both second moments. Hence
for $\rho,\kappa>0$, $\rho L\le m$, distance $>18m$ and
$$
\mathbb E X_A X_B\ge\kappa,\qquad
\mathbb E X_A^2,\mathbb E X_B^2\le M_2 ,
$$
we have $\lambda_Y(\rho L\kappa)^2\le82 M_2^2$, using $\lambda_Y\le1$.
These three finite classical inequalities are explicit inputs. The
cross estimate and fourth moment of Section 3 imply them with $M_2=\sqrt M$
by Cauchy–Schwarz. Choose a smaller fixed $\rho$ than $\rho_0/18$ and
$m=\lceil\rho L\rceil$ for large $L$. The half-edge coupling is less
than $2/3$, so each incidence ratio is at most five and $R=5^4=625$
suffices. We conclude for every exact unique parent as above that
$$
\Delta(H)\le
\frac{82\,C(2,k,625)\,k^2J\,M_2^2}{(\rho\kappa)^2 L^2}.
$$
The earlier $L^{-7/4}$ inequality needs only control of $K$ and the
separated two-point input.

## 5. Comparing the two marginal dynamics

Consider a finite bipartite graph with vertex sets $X,Y$, maximum degrees
$d_X,d_Y$, finite alphabets, positive one-site weights and pair factors in
$[1,B]$. Assume both marginals are nontrivial. Let $\lambda_X,\lambda_Y$
be their single-coordinate heat-bath gaps. Then
$$
\frac{\lambda_X}{1+d_Y(B^{2d_X}-1)/2}
\ \le\ \lambda_Y\ \le\
(1+d_X(B^{2d_Y}-1)/2)\lambda_X .
$$
In particular either factor $1/2$ can be dropped for a weaker estimate.

**Proof.** Write $f=f(X)$, $g(y)=\mathbb E[f\mid Y=y]$, and
$\mathcal D_X=\sum_{i\in X}\mathcal D_{\{i\}}$ for the marginal form.
By product tensorization at fixed $y$,
$\mathbb E\operatorname{Var}(f\mid Y)\le\mathcal D_X(f)$. Indeed conditioning
on $Y$ as well as $X_{\ne i}$ can only reduce the mean squared prediction
error. Thus $\operatorname{Var} f\le\mathcal D_X(f)+\operatorname{Var} g$.

Resample one $Y$-site $j$, going from $y$ to $y'$. Under the product law
$p_y$ of $X$ conditional on $y$, the likelihood ratio $R=p_{y'}/p_y$
depends only on $N(j)$ and has mean one. The changed factors and their
normalizations give $R\le B^{2d_Y}$, so
$\mathbb E_{p_y}(R-1)^2\le B^{2d_Y}-1$. In
$g(y')-g(y)=\mathbb E_{p_y}[(R-1)f]$ subtract from $f$ its conditional mean
given $X$ outside $N(j)$. The discarded term vanishes by independence.
Cauchy–Schwarz bounds the squared difference by $B^{2d_Y}-1$ times the
block form on $N(j)$ under $p_y$. Tensorize the latter, average the
resampling pairs, and count each $X$-site at most $d_X$ times. This yields
$$
\mathcal D_Y(g)\le\tfrac12 d_X(B^{2d_Y}-1)\mathcal D_X(f).
$$
Use $\lambda_Y\operatorname{Var}g\le\mathcal D_Y(g)$ and $\lambda_Y\le1$
in the variance inequality and minimize over $f$. Exchange sides to finish.
For Ising divide $b$ by $1-r$ to put it in the required interval.

## 6. Exponential slowdown at a first-order transition

For integer $q>4$ choose
$$
b(i,t)=1+a\mathbf1_{i=t},\qquad a=\sqrt q+\sqrt{q+q\sqrt q}.
$$
Then $a^2=(q+2a)\sqrt q$ and the Gram weight is
$(q+2a)(1+\sqrt q\,\mathbf1_{i=j})$. This is precisely critical Potts on
the square torus with $e^\beta=1+\sqrt q$. At $q=9$ we have $a=9$, and
the two weights are $108$ and $27$. This **full-rank** example has
$D=9,d=6561$.

[Gheissari and Lubetzky, 1607.02182v3, Theorem 2, Remark 1.1 and Sec. 2.4](https://arxiv.org/abs/1607.02182v3)
give inverse gaps at least $c'\exp(cL)$ for the rate-one spin heat bath
and the discrete Swendsen–Wang chain at criticality with periodic boundary.
The coexistence hypothesis holds by [Duminil-Copin et al., 1611.09877v2,
Theorem 1.2(1)](https://arxiv.org/abs/1611.09877v2), which separates the
wired and free critical FK measures on the infinite square lattice for
$q>4$. These are external results.

For the other direction, order the $N=L^2$ sites row by row. Replace $x$
by $y$ one coordinate at a time. Just before step $i$ let $z$ contain the
$y$ prefix and $x$ suffix and $z'$ the complementary hybrid. At fixed $i$
the pair $(z,z')$ recovers $(x,y)$. Only $O(L)$ edges cross the cut, so
$\nu(x)\nu(y)\le e^{O(L)}\nu(z)\nu(z')$ by bounded edge ratios.
Telescope $f(x)-f(y)$ and apply Cauchy–Schwarz at cost $N$. In the variance
sum over pairs, for fixed $i,z$ and proposed color, sum $\nu(z')\le1$
over the compatible hybrids. Every proposed color has conditional
probability at least $[q(1+\sqrt q)^4]^{-1}$. This proves
$\operatorname{Var}_\nu f\le N e^{O(L)}\mathcal D_X(f)$.
Section 5 with $(d_X,d_Y)=(4,2)$ and $B=1+a$ now gives
$\lambda_Y=\exp[-\Theta(L)]$. Section 4 transfers the exponential upper
bound to all exact unique parents under its hypotheses.

## 7. A different nine-color example for the bare group projector

[Schuch, Pérez-García and Cirac, 1010.3732v3, Eq. (20) and Sec. III.C.2](https://arxiv.org/abs/1010.3732v3)
assert a common phase for the bare group averages with all irreducibles
present. [The existing note](../paper-gaps/spc11_critical_isometric_peps.tex)
from [#11655](https://github.com/LionSR/TNLean/pull/11655) treats an
anisotropic $\mathbb Z_2$ example of rank 74 and four winding sectors.
For its $(m,n)=(2,1)$, the observable $A=N_h+(4/3)N_v$ counts
outgoing odd legs. Divide by $7/3$ to obtain a sum of one-site contractions.
The sector supports are disjoint, so centering on the zero sector suffices
for orthogonality to the full span. Section 2 gives
$\Delta\operatorname{Var}_0 A\le(7/3)^2 K$, hence the claimed logarithmic
obstruction given the note's $\Omega(L^2\log L)$ variance estimate. The remaining sector and critical estimates in
[#11654](https://github.com/LionSR/TNLean/issues/11654) are separate work.

Here take the same $\mathbb Z_9$ representation in both directions, with
four copies of the trivial character and one of every other character.
Thus $D=12$. Divide the group sum by nine to obtain an orthogonal projector.
Opposite legs carry conjugate characters, so its image consists of currents
of zero divergence modulo nine with an extra label distinguishing copies.
The character at the identity is 12 and at every other element is 3.
The rank is $(12^4+8\cdot3^4)/9=2376$. This tensor is **rank deficient**.
The leg factors $(d_\alpha/m_\alpha)^{1/4}$ of
[Schwarz et al., 1211.4050v1, Eqs. (1)–(2)](https://arxiv.org/abs/1211.4050v1)
cancel the multiplicities in squared bond weights. That reweighted
definition is outside this counterexample.

For each winding, sum the matched, divergence-free **colored** configurations
with equal coefficients. The canonical parent uses all translated $2\times2$
block images. Each fixed boundary record gives either the zero space or one
uniform line in the internal fiber. Membership in every block image forces
matching on every edge and zero divergence at every site. It also forces
coefficients to be constant under recoloring one edge and adding a face
boundary with arbitrary allowed new colors. These moves connect each winding
class. Indeed rotate the current to a closed dual one-form and integrate
it on the square cover by summing along paths. Zero face sums give path
independence there. The two periods are arbitrary elements of $\mathbb Z_9$
(realized by two seam jumps), and equal periods give a periodic potential
for the difference. Changing one dual value adds one face boundary. This
uses no division modulo nine. Conversely an internal change in one block
has zero periods. The 81 disjoint uniform sums therefore span exactly the
kernel.

In the zero-period sector the uncolored currents are differences of periodic
dual spins, with nine global shifts giving the same currents. Summing over
colors weights each equal-spin edge by four and each other edge by one.
This is the critical nine-state Potts law. **A slow test has to descend to
the quotient.** An arbitrary spin heat-bath eigenfunction need not do so.
Instead take a real centered unit-variance eigenfunction $f$ of the
Swendsen–Wang kernel at its second eigenvalue. The kernel samples bonds
$\omega$ given spins and then independent uniform cluster colors given
$\omega$. It is a conditional expectation followed by its adjoint, hence
positive semidefinite. Its range is invariant pointwise under global color
permutations, since bond probabilities depend only on equality. The
eigenvalue is positive for large $L$ by Theorem 2 above. Thus $f$ descends,
and
$$
\mathbb E_\omega\operatorname{Var}(f\mid\omega)
=\mathcal D_{\rm SW}(f)\le e^{-\Omega(L)} .
$$

Lift $f$ to the colored zero-period sector and set it to zero elsewhere.
Multiplying the normalized uniform sector vector by this diagonal test
gives a unit vector orthogonal to all 81 sectors. If a local term has
bounded diameter, enclose it and all dual edges it can change in a fixed-size
dual square $U$ with connected exterior, for large $L$. Two supported
configurations agreeing off the term give dual spins agreeing off $U$ after
a global shift. For each initial configuration at most $12^{4|S_i|}$ final
records are possible. Given exterior spins, every assignment in $U$ has
conditional probability bounded below by a uniform positive constant.
Consequently the sum of squared changes over possible final records,
averaged over the initial colored vector's probabilities, is at most a
constant times $\mathcal D_U(f)$ by comparison with independent conditional
resampling. The lift may use any spin representative, or equivalently choose
its shift uniformly to obtain the Potts law.

Finally all vertices of $U$ are isolated in $\omega$ with conditional
probability at least $(1-p)^{4|U|}$ given **any** spins, where $p=3/4$.
On this event their colors, conditional also on exterior colors, are uniform
and independent. Their uniform variance dominates $9^{-|U|}$ times the
Potts conditional variance by least squared error. Conditioning on exterior
colors can only decrease mean variance, so
$$
\mathcal D_{\rm SW}(f)\ge(1-p)^{4|U|}9^{-|U|}\mathcal D_U(f).
$$
The entrywise bound of Section 2, summed over terms, now gives
$\Delta(H)\le C\sum_iJ_i\,e^{-\Omega(L)}=e^{-\Omega(L)}$ as an upper bound
for the **exact** sector space. A larger ground space could contain the
test vector. The argument does not address that case.

## 8. Reproduction and scope of the checks

From the repository root with its pinned toolchain and Mathlib cache, run

```sh
scripts/lake_build_locked.sh TNLean.PEPS.Examples.HiddenSpin.InverseSquare
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
```

The locked build and the changed-module build passed locally. The variational
and sweep results are in [the gap modules](../../TNLean/PEPS/ParentHamiltonian/Gap)
under `TNLean.PEPS`. The shared edge-pair lemma
[`eq_of_mem_edgePairRegion`](../../TNLean/PEPS/ParentHamiltonian/Injective/InjectiveNearestNeighborParent.lean)
is in the same namespace. The remaining names are in
[`TNLean.PEPS.HiddenSpin`](../../TNLean/PEPS/Examples/HiddenSpin).

| File | Main declarations |
| --- | --- |
| DiagonalFluctuations | `diagonal_mem_orthogonal_of_disjoint_sectors`, `gap_mul_norm_sq_le_doubleCommutator`, `gap_mul_diagonal_sq_le`, `gap_mul_diagonal_sq_le_resampling`, `gap_mul_diagonal_fluctuation_le` |
| Moments, Tensor | `tensor_isInjective`, `diagonal_moment`, `first_moment`, `pair_moment`, `second_moment` |
| Gap | `gap_mul_excess_le`, `gap_mul_cross_le` |
| Decoder, Preparation | `decode_dependsOn`, `decode_mul`, `trace_density_decode`, `correlation_le_of_preparation`, `cross_le_clip`, `fourth_moment_bound_of_preparation` |
| CriticalModels | `hiddenWeight_siteWeight`, `hiddenWeight_ising`, `criticalIsing_isInjective`, `criticalIsing_gap_le`, `pottsFactor_gram`, `pottsFactor_nine`, `criticalPotts_isInjective` |
| CriticalDepth | `lt_twice_depth_criticalIsing` |
| ConditionalSupport, EdgeResampling | `ratio_eq_of_edgePenalty_zero`, `inner_embed`, `edgePenalty_embed`, `edgePenalty_apply_of_mismatch` |
| HeatBath, CanonicalGap | `IsHeatBathGap`, `norm_sq_le_energy_of_mismatch`, `canonicalParent_groundSpace`, `canonicalParent_isGapped_iff` |
| BlockComparison, LocalMoves | `block_energy_le`, `gap_mul_le_moves` |
| ParentComparison, TranslationAverage | `gap_le_weighted_edge_energy`, `canonicalParent_isGapped_of_exact`, `canonicalParent_isGapped_of_total` |
| SweepMoments, GraphSweeps | `gap_mul_sq_inner_le_of_sweep`, `gap_mul_sq_inner_le_of_separated` |
| CanonicalCorrelation, InverseSquare | `decode_sq_le`, `canonicalParent_gap_mul_cross_sq_le`, `criticalIsing_gap_le_inverse_square` |

The finite Ising hypotheses are inequalities between explicit sums.
No classical asymptotic or external theorem was added as a Lean axiom.
The local `#print axioms` audit of the 108 lemmas and theorems below
reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.
To repeat it after building, run

```sh
python3 - <<'PY' | lake env lean --stdin
from pathlib import Path
import re
print("import TNLean.PEPS.Examples.HiddenSpin.InverseSquare")
print("#print axioms TNLean.PEPS.eq_of_mem_edgePairRegion")
p = Path("TNLean/PEPS")
files = [p/"ParentHamiltonian/Gap"/(name+".lean")
         for name in ("DiagonalFluctuations","SweepMoments","GraphSweeps")]
files += sorted((p/"Examples/HiddenSpin").glob("*.lean"))
for file in files:
    text = file.read_text()
    ns = re.search(r"^namespace (\S+)", text, re.M)[1]
    names = re.findall(r"^(?:@\[[^\]]+\] )?(?:theorem|lemma) (\w+)", text, re.M)
    for name in names:
        print("#print axioms " + ns + "." + name)
PY
```

**Exact finite checks.** Run the following with Python 3.8 or later. The
first check uses $r=1/2$ on a cycle to exercise the variance identity.
The second uses the actual critical torus with edge ratio $1+\sqrt2$.
It computes $Z(2\mathbb E s_0 s_4-1)>0$ with this normalization.
Sites 0 and 4 have graph distance two. The bounded-test inequality already
rules out depth zero at $\varepsilon=1/10$ since $0.31<1/2$.
The last check distinguishes the two nine-color constructions.

```python
from fractions import Fraction as Q
from itertools import product
from math import prod

# Four-cycle. Multiply each incidence by 2 so all joint weights are integers.
C = list(product((-1, 1), repeat=4))
def w(s, t):
    return prod((2 + s[i]*t[i-1])*(2 + s[i]*t[i]) for i in range(4))

mu = {s: sum(w(s,t) for t in C) for s in C}
nu = {t: sum(w(s,t) for s in C) for t in C}
assert mu == nu
assert all(mu[s] == prod(8 + 2*s[i-1]*s[i] for i in range(4)) for s in C)
def m(t):
    return [Q(4*(t[i-1]+t[i]), 8 + 2*t[i-1]*t[i]) for i in range(4)]

Z = sum(mu.values())
cross = sum(mu[s]*s[0]*s[2] for s in C)
assert cross == sum(nu[t]*m(t)[0]*m(t)[2] for t in C)
V = sum(mu[s]*sum(s)**2 for s in C)
U = sum(nu[t]*sum(m(t))**2 for t in C)
assert V-U == sum(nu[t]*sum(1-x*x for x in m(t)) for t in C)
print(Z, Q(cross,Z), Q(V,Z), Q(U,Z))

# Critical 3 by 3 torus. Pairs encode a + b sqrt(2).
edges = [(3*i+j,3*((i+u)%3)+(j+v)%3)
         for i in range(3) for j in range(3) for u,v in [(1,0),(0,1)]]
A = B = 0
for s in product((-1,1), repeat=9):
    a,b = 1,0
    for i,j in edges:
        if s[i] == s[j]:
            a,b = a+2*b,a+b
    A += (2*s[0]*s[4]-1)*a
    B += (2*s[0]*s[4]-1)*b
assert A > 0 and B > 0
print(A,B)

# Full rank bond weights and bare rank for nine colors.
for i,j in product(range(9), repeat=2):
    assert sum((1+9*(i==t))*(1+9*(j==t)) for t in range(9)) == (108 if i==j else 27)
letters = [0]*4 + list(range(1,9))
assert sum((i-j+k-l)%9 == 0 for i,j,k,l in product(letters,repeat=4)) == 2376
```

Expected output

```text
65792 32/257 1700/257 1088/257
6118272 4326272
```

**Canonical gap on the four-cycle.** The following independent calculation
needs SymPy. Each assignment of the four mismatch signs specifies 16 records.
Take the first endpoint letters as coordinates. In the basis rescaled by the
square roots of the record weights, the projector formula above becomes a
rational matrix with diagonal Gram matrix $G$. For an agreeing edge, form
its two-site projector from the two endpoint weights only and compare with
the heat-bath probability from the full weight. Every mismatched edge costs
the identity. Thus $k$ mismatches give energy at least $k$, attained by the
constant vector in the rescaled basis. This checks 64 projector restrictions
and returns the full gap $9/17$.

```python
from itertools import product
from math import prod
from sympy import Matrix, Rational, eye, zeros, diag

C = list(product((-1,1), repeat=4))
for signs in C:
    def local(t, i):
        return 8 + 2*t[i-1]*signs[i-1]*t[i]
    w = Matrix([prod(local(t,i) for i in range(4)) for t in C])
    G, H = diag(*w), zeros(16)
    for i, sign in enumerate(signs):
        Q = eye(16)
        if sign == 1:
            def pair(t):
                return local(t,i)*local(t,(i+1)%4)
            for x,t in enumerate(C):
                u = t[:i] + (-t[i],) + t[i+1:]
                y = C.index(u)
                p = Rational(pair(u), pair(t) + pair(u))
                assert p == w[y]/(w[x] + w[y])
                Q[x,x], Q[x,y] = p, -p
        assert Q*Q == Q and Q.T*G == G*Q
        H += Q
    k = signs.count(-1)
    assert H * Matrix.ones(16,1) == k * Matrix.ones(16,1)
    if k == 0:
        ev = H.eigenvals()
        assert ev[0] == 1 and min(e for e in ev if e != 0) == Rational(9,17)
        print("Canonical gap", min(e for e in ev if e != 0))
```
