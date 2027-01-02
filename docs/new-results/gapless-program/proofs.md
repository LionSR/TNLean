# Proof attempts and counterexamples

These are the arguments behind the screening in the [research note](README.md).
They are **paper arguments written for this note**. None is checked in Lean, and
none has been read by a second person. The labels T1–T18 and L1–L17 are those of the
[candidate list](candidates.md). The finite statements are tested by
[checks.py](checks.py).

## T1. The exchange of the two lattice directions

Take a square-lattice model with a finite on-site symmetry $G$, invariant under a
quarter turn. Let $T_g(L)$ be the row transfer matrix on a ring of $L$ sites with
a seam $g$, and suppose every $T_g(L)$ is positive semidefinite. For $gh=hg$ put
$Z_{g,h}(M,L)=\mathrm{Tr}\thinspace h\thinspace T_g(L)^M$. Let $\mu,\nu$ run over the sectors of
$D(G)$, with dimensions $d_\mu$ and $\mathcal D=|G|$, and let $Z_\mu(M,L)\ge0$ be
the trace of $T(L)^M$ over the multiplicity space of $\mu$. Write $\lambda_\mu(L)$
for the largest eigenvalue in $\mu$, and $\Delta_\mu=\log(\lambda_1/\lambda_\mu)$.

A quarter turn exchanges the twist and the insertion, so at every size

$$
 Z_\mu(M,L)=\sum_\nu S_{\mu\nu}Z_\nu(L,M).                      \tag{1}
$$

This exchange is known, see
[Aasen–Mong–Fendley](https://arxiv.org/abs/1601.07185) for the Ising model and
[Meng–Lan–Gu, Proposition III.6](https://arxiv.org/abs/2610.08787).
We combine it with positivity.

**(a) The trivial sector dominates at every size.** From
$|S_{\mu\nu}|\le d_\mu d_\nu/\mathcal D=d_\mu S_{1\nu}$ and $Z_\nu\ge0$,

$$
 Z_\mu(M,L)\le d_\mu Z_1(M,L),\qquad \lambda_\mu(L)\le\lambda_1(L).  \tag{2}
$$

The second statement follows as $M\to\infty$. No gap and no scaling limit is used.

**(b) Some charged or twisted level is low.** For $1\le m<L$,

$$
 \min_{\mu\ne1}\Delta_\mu(L)\enspace \le\
 \frac{1}{L-m}\log\left[(\mathcal D+1)\thinspace \frac{Z_1(m,L)}{\lambda_1(L)^m}\right]. \tag{3}
$$

*Proof.* At $M=L$ the trivial row of (1) gives
$\sum_{\nu\ne1}d_\nu Z_\nu(L,L)=(\mathcal D-1)Z_1(L,L)\ge(\mathcal D-1)\lambda_1^L$.
Positivity of $T$ and (2) give, with $\lambda_\ast =\max_{\nu\ne1}\lambda_\nu$,
$Z_\nu(L,L)\le\lambda_\ast^{L-m}Z_\nu(m,L)\le\lambda_\ast^{L-m}d_\nu Z_1(m,L)$.
Sum with $\sum_{\nu\ne1}d_\nu^2=\mathcal D^2-1$. ∎

In a gapped phase (3) is satisfied by a condensed charge with an exponentially
small gap. The right-hand side is $O(1/L)$ only if the trivial sector has few low
levels at scale $m\sim L/2$. We did not remove this condition.

## T2. Nontrivial spin excludes a finite band

Say that the model has a **finite band** if there is a finite $G$-set $V$, the set
of pure phases, with

$$
 Z_{g,h}(L,L)/\lambda_1(L)^L\longrightarrow\vert\lbrace v\in V: gv=hv=v\rbrace\vert.      \tag{4}
$$

This is the form of the partition function in a first-order or ordered regime of
a model with nonnegative weights, where no phase can carry a charge.

**Claim.** In a finite band $Z_\mu(L,L)/\lambda_1(L)^L\to0$ for every sector with
topological spin $\theta_\mu\ne1$.

*Proof.* Let $\mu=(g,\chi)$. By (4) the limit is the multiplicity of $\chi$ in the
permutation representation of the centralizer of $g$ on the fixed points $V^g$.
The element $g$ acts there as the identity, hence only characters with
$\chi(g)=\chi(1)$ occur, and $\theta_\mu=\chi(g)/\chi(1)$. ∎

Thus one sector with $\theta\ne1$ whose weight on the $L\times L$ torus stays
bounded below along a sequence excludes a finite band.

**The same test with a long torus.** By (4) a finite band gives $Z_{g,e}$ and $Z_{e,g}$ the same limit on every torus of fixed
aspect ratio. So it is excluded as soon as the two limits differ at one aspect ratio. For the critical Potts model with $q=2,3,4$
this can be proved. Use the cluster representation on an $L\times\rho L$ torus. The crossing estimates of
[Duminil-Copin, Sidoravicius and Tassion](https://arxiv.org/abs/1505.04159) hold for all boundary conditions. They give open and dual
circuits around the short direction, each with probability at least $1-e^{-c\rho}$, uniformly in $L$. Let $g$ be a cyclic shift of the colours. An open circuit forbids a twist across the short
direction. The two circuits together force all winding clusters along the short direction, so a twist across the long direction costs
nothing. The two normalized partition functions are therefore at most $e^{-c\rho}$ and at least $1-2e^{-c\rho}$. ∎

That these transitions are continuous is the theorem of the cited paper. The point here is that the criterion
can be verified rigorously in an interacting model, and only needs crossing estimates.

## T3. Self-dual models with $S_3$ symmetry

Keep the assumptions of T1 with $G=S_3$, nonnegative weights, and suppose the
model has the duality $a_2\leftrightarrow b$, so $Z_{a_2}(L,L)=Z_b(L,L)$. Put
$R(L)=Z_{a_2}(L,L)/Z_{e,e}(L,L)$.

**Claim.** For every $L$,

$$
 \tfrac16\le R(L)\le\tfrac14,\qquad
 \tfrac14-R(L)=\frac{Z_{b_1}(L,L)+Z_{b_2}(L,L)}{4\thinspace Z_{e,e}(L,L)} .       \tag{5}
$$

In particular $\Delta_{a_2}(L)=\Delta_b(L)\le
\frac{1}{L-m}\log[6\thinspace Z_{a_2}(m,L)/\lambda_1(L)^m]$. In a finite band $R(L)\to1/4$.

*Proof.* Let $r$ have order three and $E=Z_{e,e}$, $A=Z_{e,r}=Z_{r,e}$,
$2c=Z_{r,r}+Z_{r,r^{-1}}$, all at $M=L$. The characters give
$Z_{a_2}=(E-A)/3$, $Z_b=(A+2c)/3$ and $Z_{b_1}+Z_{b_2}=2(A-c)/3$. Self-duality
reads $E=2(A+c)$. Hence $R=(A+2c)/(6(A+c))$, and $\frac14-R=(A-c)/(6E)$, which
is (5). Nonnegative weights give $c\ge0$, and positivity of $T_r$ gives $c\le A$.
The last statement is T2, since $b_1,b_2$ have spins $e^{\pm2\pi i/3}$. ∎

For the three-state Potts model at its self-dual point the transfer matrix gives
$R=0.21773,\thinspace 0.22373,\thinspace 0.22676,\thinspace 0.22827,\thinspace 0.22909$ for $L=2,\dots,6$. The
characters of the $c=4/5$ theory give the limit $0.23167$.

In the cluster representation of the $q$-state Potts model the sectors with
nontrivial spin see only the event that all winding clusters run in one
direction. Its probability at the self-dual point, from [winding.c](winding.c):

| $q$ | $L=4$ | $L=8$ | $L=12$ | $L=24$ |
|---|---|---|---|---|
| 3 | 0.318 | 0.282 | 0.272 | 0.26 |
| 19 | 0.07 | 0.020 | 0.004–0.009 | not run |

The transition is continuous at $q=3$ and of first order at $q=19$. The runs with
$q=19$, $L=12$ started from order and disorder disagree, so they are not
equilibrated and give only the order of magnitude. For $q=3$ and $L=3,4,6$ the
same program agrees with the transfer matrix within its statistical error.

**What the torus does not see.** The $S$-invariant integer vectors with one trivial
state and multiplicities at most $d_\mu$ are eight. Four are the Lagrangian
algebras of $D(S_3)$. The vector $1+a_1+a_2+b$ is invariant under $S$ and $T$ and
under $a_2\leftrightarrow b$ and is not one of them. Torus data alone therefore
do not exclude a self-dual band with one trivial state. The sum
$(1+a_2+c)+(1+b+c)$, with four phases, is the smallest self-dual one of the form (4).

## T4. An exact fixed point with finite bond dimension is topological

Let a tensor with horizontal dimension $\chi$ and vertical dimension $\chi'$
have torus contractions $Z(M,L)$ with $Z(2M,2L)=Z(M,L)$ for all $M,L\ge1$, after
a fixed rescaling. Suppose all row and column transfer matrices are positive
semidefinite. Then $Z(M,L)=n$ for one integer $n$ and all $M,L$.

*Proof.* Let $T_L$ be the row transfer matrix at width $L$ and $T'_M$ the column
one at height $M$. For all $M$,
$\mathrm{Tr}(T_{2^k}^{2^k})^M=Z(2^kM,2^k)=Z(M,1)=\mathrm{Tr}\thinspace T_1^M$, so
$T_{2^k}^{2^k}$ and $T_1$ have the same nonzero eigenvalues. Let these be
$\lambda_1,\dots,\lambda_n$. Then

$$
 \mathrm{Tr}\thinspace(T'_1)^{2^k}=Z(1,2^k)=\mathrm{Tr}\thinspace T_{2^k}=\sum_{i=1}^n\lambda_i^{2^{-k}}\to n .
$$

Hence no eigenvalue of $T'_1$ exceeds one, and exactly $n$ of them are equal to
one. So $T'_1$ has $n'\ge n$ nonzero eigenvalues. Exchanging the two directions,
$n\ge n'$ and $T_1$ has $n'$ eigenvalues one. Thus $T_1$ and $T'_1$ are projections of
rank $n$. Apply this to the $L\times L$ block, which satisfies the same equation.
Its row transfer matrix at width one is $T_L^L$, so $T_L$ is a projection, and its
rank is $\mathrm{Tr}\thinspace T_L=Z(1,L)=\mathrm{Tr}\thinspace(T'_1)^L=n$. ∎

A critical fixed point therefore needs infinite bond dimension. This is usually
stated as an expectation. The proof uses only traces, so it also excludes schemes
whose gauge changes from step to step. We did not treat transfer matrices without
positivity.

## T5. How fast can a finite tensor approach a critical fixed point?

A law $\exp(-\mathrm{const}\cdot\log^2\chi)$ is old. [Levin and Nave](https://arxiv.org/abs/cond-mat/0611687) state it
away from criticality, and for a critical chain the constant follows from the entanglement spectrum of
[Calabrese and Lefevre](https://arxiv.org/abs/0806.3059). Here we record the version for the torus.

Keep the $\chi$ lowest levels of a unitary theory with $c_L=c_R=c$ and a discrete
spectrum. The number of levels up to dimension $x$ grows as
$\exp(2\pi\sqrt{cx/3})$ by Cardy's formula. The omitted part of the partition
function on the square torus is then

$$
 \epsilon(\chi)=\exp\Big[-\frac{3}{2\pi c}(\log\chi)^2\thinspace(1+o(1))\Big].   \tag{6}
$$

For the Ising levels a fit of $-\log\epsilon$ by
$\alpha\log^2\chi+\beta\log\chi+\gamma\log\log\chi+\delta$ gives $\alpha=1.05$ for
$5\cdot10^2<\chi<10^6$ and $0.97$ for $10^6<\chi<3\cdot10^{12}$. The prediction is
$0.955$. **Open:** that no other choice of $\chi$ eigenvalues does better, and the
same law for the tensor itself, where the cut legs see an open spectrum.

## T6. Approximate relations between MPOs

Let $X_L=O_a(L)O_b(L)-\sum_cN_{ab}^cO_c(L)$ with fixed tensors and ring closures,
and let $\psi_L$ be periodic matrix product states of norm tending to one.
The normalized trace may replace $\psi_L$.

**Claim.** Either $\Vert X_L\psi_L\Vert \le C\rho^L$ with $\rho<1$, or
$\limsup_L\Vert X_L\psi_L\Vert \ge1$.

*Proof.* The squared norm is a combination of traces of $L$-th powers with integer
coefficients. Collect equal eigenvalues, so it is $\sum_ic_i\lambda_i^L$ with distinct
$\lambda_i\ne0$ and nonzero integers $c_i$. Let $\rho=\max|\lambda_i|$. The mean
of $|\sum_ic_i\lambda_i^L|^2\rho^{-2L}$ over $L$ tends to
$\sum_{|\lambda_i|=\rho}c_i^2\ge1$. If $\rho\ge1$ the limsup is at least one. ∎

So no violation that decays as a power of $L$ can be seen with fixed tensors. A
power law needs bond dimensions growing with $L$. The coefficient
$1+(7/25)^L$ of the [length-dependent fixed point](../length-dependent-fusion.tex) is an instance of the
first alternative.

**The operator norm behaves differently.** The MPO
$X_L=\mathrm{diag}(1,\tfrac12)^{\otimes L}-\mathrm{diag}(1,0)^{\otimes L}$
has norm exactly $1/2$ at every $L$, from words with one letter $1$, and
normalized trace norm $((5/8)^L-2^{-L})^{1/2}$.

## T7. Unitary MPO symmetries are rigid

If $U_L,V_L$ are unitary MPOs from fixed tensors and
$\Vert U_L-V_L\Vert \le\epsilon<\sqrt3/2$ for all large $L$, then $U_L=V_L$ for all large $L$.

*Proof.* Put $W=V^\ast U$ and $\alpha(x)=WxW^\ast$, a cellular automaton whose range is
independent of $L$, with $\Vert \alpha(x)-x\Vert \le2\epsilon\Vert x\Vert $. If a one-site unitary $a$
has $w=a^\ast \alpha(a)\ne1$, take $N$ far translates of $a$. Then
$\Vert w_1\cdots w_N-1\Vert \le2\epsilon$ for every $N$. But $w$ has an eigenvalue
$e^{i\theta}\ne1$ and $|e^{iN\theta}-1|\ge\sqrt3$ for some $N$. So $\alpha$ is the
identity and $W_L=c_L$ is a scalar. By T6 with the normalized trace $c_L\to1$
exponentially. Both $c_L$ and $\bar c_L=c_L^{-1}$ are integer combinations of $L$-th
powers. Along an arithmetic progression that removes roots of unity among ratios, the units of this ring
are single powers. Hence $c_L=1$. ∎

## T8. Commuting MPOs satisfy a Yang–Baxter equation

Let $A_1,A_2,A_3$ be MPO tensors whose ring operators commute at all lengths.
Suppose the stacked tensors $A_iA_j$ are normal for $i\ne j$, in both orders. Then
there is an invertible $R_{ij}$, unique up to a scalar, with
$R_{ij}(A_iA_j)=(A_jA_i)R_{ij}$. If the triple stacks are normal as well,

$$
 (R_{23}\otimes1)(1\otimes R_{13})(R_{12}\otimes1)
   =\kappa\thinspace(1\otimes R_{12})(R_{13}\otimes1)(1\otimes R_{23}).
$$

*Proof.* The first statement is the fundamental theorem for two normal tensors with
the same states at all lengths. Both sides of the second are gauges between the normal tensors
$A_1A_2A_3$ and $A_3A_2A_1$, so they are proportional. ∎

For the six-vertex tensors with $\eta=0.7$ the word spans of two and three stacked
tensors have dimensions 16 and 64. At $v=u+\eta$ the span drops to 13, the stack
is not normal, and

$$
 T(u)T(u+\eta)=T_2(u)+s(u)^L\thinspace 1,\qquad s(u)=\sin u\thinspace \sin(u+2\eta).     \tag{7}
$$

This is the fusion hierarchy of the six-vertex model, in the form of a fusion rule
whose coefficient depends on the length. At the level of local Hamiltonians the
corresponding converse is settled. The Reshetikhin condition implies infinitely many charges
([2508.20713](https://arxiv.org/abs/2508.20713)) and a Yang–Baxter solution
([2607.29660](https://arxiv.org/abs/2607.29660)).

## T10. What an approximate duality costs

For two chains of states let $\kappa=-\lim_LL^{-1}\log|\langle\psi_L|\psi'_L\rangle|$.
Take the ground state of the transverse Ising chain at field $g>1$ and its
Kramers–Wannier image, the ground state at $1/g$. With $\xi^{-1}=\log g$,

$$
 \kappa=\log\frac{2g}{1+g},\qquad \kappa\thinspace \xi\to\tfrac12\quad(g\to1).
$$

The closed form was guessed from the integral
$\kappa=-\int\frac{dk}{2\pi}\log|\cos\frac{\vartheta_g-\vartheta_{1/g}}2|$ and agrees
with it numerically to $10^{-5}$. The limit follows from a Dirac mass $\pm m$, for which
$\kappa=\frac1{4\pi}\int\log(1+m^2/k^2)\thinspace dk=m/2$.

**The obvious inequality $\kappa\ge c/\xi$ is false.** A Gaussian state with the
Bogoliubov phase $\vartheta(k)=\pi(1+\mathrm{erf}((k-\pi)/s))$, made periodic, has the
winding that changes under the duality. This phase is entire in $k$, so correlations
decay faster than any exponential and the asymptotic $\xi$ vanishes. Yet
$\kappa=0.2112\thinspace s$, which tends to zero. The state needs a Hamiltonian of range
$1/s$. So the bound to aim for compares $\kappa$ with the gap over the
Lieb–Robinson speed, or with the length on which correlations are not small.

## T11. A plan for approximately self-dual chains

Let $B$ be the algebra of symmetric local operators of a $\mathbb Z_n$ or $S_3$ clock chain, $\delta$ the duality on $B$, and $H$ a
symmetric Hamiltonian of bounded range and strength that need not be self-dual. Let $\omega$ be a ground state on $B$ with gap $\Delta$, and

$$
 \epsilon(\ell)=\sup\lbrace|\omega(\delta(A))-\omega(A)|:\enspace \Vert A\Vert \le1,\enspace A\in B\enspace \text{on an interval of }\ell\text{ sites}\rbrace .
$$

The bound recorded in [#11727](https://github.com/LionSR/TNLean/issues/11727) treats $\epsilon=0$. It takes a charged operator of low
energy, forms a neutral pair $A$ from it and a distant conjugate, and uses that $A$ and a translate of $\delta(A)$
must act on the ground state nearly as scalars and yet exchange by a nontrivial phase.

For $\epsilon\ne0$ the energy of $\delta(A)$ under $H$ is the energy of $A$ under $H'=\delta^{-1}(H)$, up to
$C\epsilon(\ell)$, because

$$
 \omega(\delta(A)^\ast [H,\delta(A)])=\omega(\delta(A^\ast [H',A]))=\omega(A^\ast [H',A])+O(\epsilon(\ell)).
$$

So choose the charged operator to be slow for $H+H'$ instead of $H$. Both energies are then small, and the
argument suggests

$$
 \Delta\enspace \le\enspace C\Big[\frac{\log(32r)}{\ell}+\epsilon(\ell)\Big]\qquad\text{for every }\ell,           \tag{T11}
$$

with $r$ a Schmidt rank that keeps most of the weight on $O(\ell)$ sites. **This is a plan and not a proof.** The selection of a slow
operator for two Hamiltonians at once, with only approximate positivity of the second energy, has
not been carried out. The stronger statement, in which a small constant $\epsilon(\ell)\le\frac1{10}$ is
enough, does not follow from this plan.

## T12. Which radicals cost energy?

The [Hopf gap theorem](https://github.com/LionSR/anyonx/blob/main/docs/src/algebras/hopf_chains.md)
of `anyonx` says the following. Let a finite-dimensional Hopf algebra act on a chain by the
iterated coproduct, with bounded dimension after adding adjoints and a nonzero radical in the quotient by the common kernel.
Then a Hermitian chain that commutes with the action on intervals has
gap at most $C\log(2d)/L$ above $d$ ground states. We tried to replace the Hopf
algebra by a general algebra of open MPOs.

**A radical can be free.** The Levin–Gu edge symmetry $U=\prod CZ\prod ZX$ has
$U^2=1$ on rings, but its square has an indecomposable open tensor of bond three, and the
dual algebra is not semisimple
([Liu, Molnár et al., 2509.03600](https://arxiv.org/abs/2509.03600)). The terms $Z_iZ_{i+1}$ commute with every
open insertion of this algebra on four sites, and so they do on all longer intervals, since $U$
flips both spins. The chain $-\sum Z_iZ_{i+1}$ has two ground states and a gap. So a
nonzero radical of the open algebra does not imply small gaps.

**Growth in operator norm is not enough either.** Let $|j\rangle$ be the word with a single
letter $1$ at site $j$. The open tensor of bond two with readings
$|0^L\rangle\langle0^L|$ and $W_L=\sum_j|j\rangle\langle0^L|$ generates, with
adjoints, an algebra of dimension four, and $\Vert W_L\Vert =\sqrt L$. The
chain $-\sum_j|11\rangle\langle11|_{j,j+1}$ commutes with it on intervals, has one
ground state, and is gapped.

**A large class of examples.** Let $c_j$ be fermions on an open chain and $c_0=\sum_jc_j$. The even operators that commute with $c_0$ and $c_0^\ast$ are
generated by the differences $c_j-c_{j+1}$ and their adjoints. They contain $4^{r-1}/2$ independent operators on $r$ sites, in contrast with T17. This is the Sweedler algebra of
[the `anyonx` chapter](https://github.com/LionSR/anyonx/blob/main/docs/src/algebras/sweedler_chains.md), and by the Hopf gap theorem every Hermitian chain of this kind has gaps $O(\log(2d)/L)$, with interactions of any strength. In
four interacting examples the gap decreases at $L=6,8,10,12$. In a fifth it oscillates with $L$, with $L^2\gamma$ between 2 and about 4 for $5\le L\le11$. So a symmetry that leaves a large interacting class
can forbid a gap, if its algebra is not semisimple.

**What survives.** In the first example the normalized trace norm of the radical stays bounded. In
the second it decays exponentially. In the Hopf case it grows as $\sqrt L$, and the
proof uses this growth. The candidate criterion is therefore that *some open
insertion in the finite algebra has normalized trace norm tending to infinity*. By
the argument of T6 with Jordan blocks this growth is then at least $c\sqrt L$. The Hopf proof also uses the
antipode, to cancel a prefix. A general open MPO algebra has none, and this step is open.

## T17. Two dual charges leave no gapped ground state

On a chain of $N$-level sites let $X_j,Z_j$ be the clock matrices, and let $q$ be the polynomial with $q(e^{2\pi ik/N})=k$ for
$0\le k<N$. Consider the formal sums

$$
 Q=\sum_jq(X_j),\qquad Q'=\sum_jq(Z_j^\ast Z_{j+1}),
$$

so $e^{2\pi iQ/N}=\prod_jX_j=U$, and $Q'$ is the Kramers–Wannier image of $Q$. Each is a sum of commuting terms. Together they
generate an Onsager algebra, see [Vernier, O'Brien and Fendley](https://arxiv.org/abs/1812.09091). A *gapped ground state* is a
state of the infinite chain whose Hamiltonian in the GNS representation has a simple eigenvalue zero and no other spectrum below
some $\gamma>0$. Such a state is pure. It may break any symmetry.

**Theorem.** Let $H$ have finite range and bounded terms, and let it commute with $Q$ and $Q'$. Translation invariance is not assumed. Then $H$ has no
gapped ground state.

*Proof.* Let $\phi$ be a gapped ground state with vector $\Omega$.

1. *Charges act at the ends.* Let $Q_I$ be the sum of the terms of $Q$ or $Q'$ in an interval $I=[a,b]$. Choose a real even function $f$ of fast decay
   with integral one and Fourier transform supported in $(-\gamma,\gamma)$. Then
   $\int f(t)\tau_t(Q_I)\thinspace dt\thickspace \Omega=\phi(Q_I)\Omega$. The difference $K=Q_I-\int f(t)\tau_t(Q_I)dt$ is an integral of $\tau_s([H,Q_I])$. This commutator is a sum of an operator near $a$ and one near $b$,
   bounded independently of $I$. Indeed it commutes with everything deep inside $I$, because the derivations of $H$ and of the charge commute. Cut $I$ at any interior $c$: the two parts give
   operators on neighbourhoods of $a,c$ and of $c,b$ whose sum acts trivially at $c$, so neither has a term that joins two cuts. By the Lieb–Robinson bound $K=k_a+k_b$ up to an error that vanishes as $|I|\to\infty$, with $k_a,k_b$
   bounded self-adjoint operators localized near the ends. So $(Q_I-K)\Omega=\phi(Q_I)\Omega$.
2. *No charge is broken.* For local $A$ we get $\phi([Q_I,A])=\phi([K,A])\to0$. So $\phi$ is invariant under $e^{i\theta Q}$, and in particular under $U$.
3. *Long-range order.* Take $Q'$. Put $w(\theta)=e^{i\theta Q'_I}e^{-i\theta(Q'_I-K)}$. It solves
   $w'=i\thinspace(e^{i\theta Q'_I}Ke^{-i\theta Q'_I})\thinspace w$, and $e^{i\theta Q'_I}$ spreads supports by one site. So $w=w_aw_b$ up to a vanishing error, with unitaries
   near the ends. Both commute with $U$, since $Q'_I$ does and the terms of $H$ may be averaged over the powers of $U$. At $\theta=2\pi/N$ one has $e^{i\theta Q'_I}=Z_a^\ast Z_b$, so $Z_a^\ast Z_b\Omega\approx e^{i\alpha}w_aw_b\Omega$ and
   $|\phi(w_a^\ast Z_a^\ast \cdot w_b^\ast Z_b)|\to1$.
4. *Contradiction.* A gapped ground state clusters, uniformly in the two bounded operators near the ends. So the last expression differs by a
   vanishing amount from $|\phi(w_a^\ast Z_a^\ast)|\thinspace|\phi(w_b^\ast Z_b)|$. Both factors vanish, because $w_a^\ast Z_a^\ast$ and $w_b^\ast Z_b$ carry charge under $U$ and $\phi$ is invariant. ∎

The tools are those of Goldstone's theorem and of the Lieb–Schultz–Mattis theorem. The group $U(1)_{Q'}\times\langle U\rangle$ has a mixed anomaly, which by
[Kapustin and Sopenko](https://arxiv.org/abs/2401.02533) already forbids an invariant gapped ground state. What removes the broken ones is that $U$ also lies in
the connected group generated by $Q$.

*Earlier work.* For $N=2$ every such $H$ is quadratic in fermions, which gives gaplessness at once
([Chatterjee, Pace and Shao](https://arxiv.org/abs/2409.12220), and Section 4.4 of
[Pace, Chatterjee and Shao](https://arxiv.org/abs/2412.18606)). [Symmetry-enforced Fermi surfaces](https://arxiv.org/abs/2512.04150) extend this to fermions in
any dimension. We did not find a statement for $N\ge3$.

**The chain of Ando and Ohmori.** The chain of [2611.03164](https://arxiv.org/abs/2611.03164) has sites
$\mathbb C^3_A\otimes\mathbb C^3_B\otimes\mathbb C^2$ and is symmetric under two on-site charges $Q_A,Q_B$ and a unitary $U_s$. The paper excludes gapped phases described by a topological field theory, and
calls this strong support for gaplessness on the lattice. Put

$$
 T^{(1)}_j=X_{j,B},\enspace V^{(1)}_j=Z_{j-1,B}X_{j,A}Z_{j,B}^\ast,\qquad
 T^{(2)}_j=Z_{j,A}X_{j,B}^\ast Z_{j+1,A}^\ast,\enspace V^{(2)}_j=X_{j,A}.
$$

The two pairs generate commuting copies of the $\mathbb Z_3$-symmetric clock algebra, and $U_s$ exchanges them. (The paper notes the decoupling, after gauging, for its simplest Hamiltonian.) So a Hamiltonian with the symmetry commutes with
$\sum q(T^{(i)}_j)$ and $\sum q(V^{(i)}_j)$ for $i=1,2$. The proof above, with $Z_{a,B}^\ast Z_{b,B}$ obtained as the ratio of two truncated charges, shows that **no finite-range Hamiltonian with this symmetry has a gapped ground state**, whatever
the qubits do.

**How many such Hamiltonians are there?** Few.

*Lemma.* An operator on finitely many sites that commutes with $Q$ and $Q'$ is a scalar.

*Proof.* Let $x$ live on $[1,n]$. The coefficient of $Z_0^{-k}$ in $[x,Q']$ is a nonzero multiple of $[x,Z_1^k]$, so $x=\sum_mZ_1^mx_m$ with
$x_m$ on $[2,n]$. In $[x,Q]$ the terms with $X_1^k$, $k\ne0$, have coefficients proportional to $(e^{2\pi imk/N}-1)x_m$. So $x_m=0$ for $m\ne0$, and $x$ lives on $[2,n]$. Repeat. ∎

Hence an operator of finite range on the two copies and the qubits that commutes with all four charges is a sum of one on each factor: expand in a local basis of the other factors, and each coefficient beside a
nontrivial basis element is a local operator as in the lemma. **The chain of 2611.03164 is two decoupled clock chains, for every choice of couplings.** For one copy, a computation finds exactly $r-1$ independent
translation-invariant operators of range at most $r$ (for $N=2,3$ and $r\le4$, $N=4$ and $r\le3$, $N=5$ and $r=2$). This is the number of known commuting charges of the integrable chain. So the theorem seems to apply
only to an integrable family. We do not know a proof for all $r$.

## T18. Self-duality with an anomalous dihedral group

Let $s$ be an on-site $\mathbb Z_2$ symmetry with even algebra $B$, and $\delta$ an automorphism of $B$ of bounded spread that commutes with translations and exchanges charged pairs with strings of $s$.
Let $r$ be a cellular automaton of odd order $n$ that commutes with translations, with $srs=r^{-1}$, and suppose the anomaly of this group is nontrivial on every nontrivial subgroup of $\langle r\rangle$. Let $H$ be translation
invariant of finite range, invariant under $r$ and $s$, with $\delta(H)=H$.

**Theorem.** Suppose that for some $p$ the states of lowest energy density invariant under translation by $p$ sites form a simplex with finitely many extreme points, each
pure with the split property. Then $n=3$, or $n=1$.

*Proof.* Let $V$ be the set of extreme points. The group acts on it. The stabilizer of a point has trivial anomaly
([Kapustin–Sopenko, Theorem 2 and the remark after it](https://arxiv.org/abs/2401.02533)), so it is trivial or generated by one reflection. Thus $V$ is a union of $x$ orbits with $n$ points and $y$ orbits with $2n$ points. The
element $s$ fixes $x$ points and exchanges $x(n-1)/2+yn$ pairs.

Restriction to $B$ identifies the $s$-invariant states in the simplex with the states on $B$ of lowest energy density. So $\delta$ permutes the orbits of $s$ on $V$. It maps fixed points to
pairs and back. Suppose $\psi|_B=\phi|_B\circ\delta$ with both fixed. By the split property some dressed strings $W$ of $s$ have $|\psi(W)|\ge1-\epsilon$ at all lengths. But $\delta(W)$
is a sum of products of charged operators near the two ends, and $\phi$ clusters, so $\phi(\delta(W))\to0$. Suppose both are pairs. Then $\phi$ has nonzero correlations of distant charged operators $O_aO_b^\ast$, so $\psi$ has a nonzero limit on the strings $W=\delta^{-1}(O_aO_b^\ast)$. A charged average $M$ over sites inside
the string satisfies $WM=-MW$ and $M\Omega_\psi\approx c\thinspace \Omega_\psi$ with $c\ne0$, so $\psi(W)\to0$. Both are contradictions.

Hence the numbers of fixed points and pairs agree, $x=x(n-1)/2+yn$. For $n\ge5$ this forces $x=y=0$. ∎

This is the lattice form of the count that [2611.03164](https://arxiv.org/abs/2611.03164) makes for $n=5$ with topological field theories. **Warning.** We have no Hamiltonian that satisfies the hypotheses, apart from constants. The intersection of two
symmetric algebras can be trivial, as in the lemma of T17. Whether the theorem is empty is a finite linear problem for each range.

## T13. Symmetric refinement

A normal matrix product state is *refined* by $p$ if it arises from a
translation-invariant state on a chain $p$ times finer by one isometry on each block. Let
$E$ be its channel on $M_D$. By the fundamental theorem a refinement with the same bond
dimension is, in a suitable gauge, a channel $F$ with $F^p=E$, and an on-site symmetry $G$ of the finer state acts by
the same projective representation. So $F$ commutes with $\mathrm{Ad}(u_g)$.

Decompose the real space of Hermitian matrices under $G$. Let $\sigma$ be an
irreducible real representation of real type with multiplicity $m$, and
$E_\sigma\in M_m(\mathbb R)$ the action of $E$ on its multiplicity space.

**Claim.** For even $p$ a $G$-symmetric refinement requires every $E_\sigma$ to have a
real square root. In particular $\det E_\sigma\ge0$, and every negative eigenvalue
has even multiplicity in each $E_\sigma$.

*Proof.* $F$ preserves Hermitian matrices and commutes with $G$, so it acts on the multiplicity
space by a real matrix $F_\sigma$, and $E_\sigma=(F_\sigma^{p/2})^2$. ∎

* The AKLT state has $E=-\frac13$ on the spin-one representation, with
  multiplicity one. That it has no refinement at all was shown by
  [De las Cuevas, Schuch, Pérez-García and Cirac](https://arxiv.org/abs/1708.00880).
* The qubit channel with Bloch matrix $\mathrm{diag}(-\frac14,-\frac14,\frac14)$ has
  the square root given by a rotation by $\pi/2$ with contraction factors $\frac12$. This
  root is completely positive. It does not commute with the reflection in $O(2)$, and no root does, because
  $\alpha^2=-\frac14$ has no real solution. Its cube root
  $\mathrm{diag}(-4^{-1/3},-4^{-1/3},4^{-1/3})$ is completely positive and $O(2)$-symmetric.
  So the symmetry, and not positivity, forbids the even refinement.

**Gapless states.** Let a chain flow to a theory in which translation by one site acts as
an internal symmetry $\eta$ times a continuum translation ([Cheng–Seiberg](https://arxiv.org/abs/2211.12543)).
If a finer chain with translation $t$ flows to the same theory, $t$ acts as an internal
symmetry $\zeta$ that commutes with $G$, and $t^p$ is the original translation. So

$$
 \eta=\zeta^p,\qquad \zeta\in C(G).                                 \tag{8}
$$

For a spin chain at the $SU(2)_k$ point with $G=SO(3)$ and $\eta$ the centre element $-1$, the
centralizer is $\lbrace 1,\eta\rbrace $ and (8) fails for every even $p$. For spin one this is an obstruction beyond
the projective class of a site, which is trivial. This argument assumes the
identification of the infrared theory and of its symmetry group. It is not a theorem about the lattice state.

## T14. Certifying a symmetry found numerically

By the [open rectangle theorem](../open-rectangle-reconstruction.md) the statement that $k$ coefficient
tensors reproduce all one-layer readings and split every two-layer word is a finite
list of polynomial equations in the tensor entries. Restrict to a closed ball.
The Łojasiewicz inequality gives $C,\alpha>0$ with

$$
 \mathrm{dist}(A,\text{exact solutions})\le C\thinspace(\text{largest violation})^\alpha .
$$

So a sufficiently accurate numerical solution has an exact one nearby. The constants are not
effective, which makes the statement useless in practice as it stands. For a semisimple
solution one expects $\alpha=1$ and an explicit $C$ from the vanishing of the deformation cohomology.

## T16. Gaps of charged operators under duality of open systems

Let $\mathcal L$ have jump operators $X_j$ and $\mathcal L'$ the dual jumps $Z_jZ_{j+1}$.
Both preserve the algebra of parity-even operators, and the duality identifies the two
restrictions. Under $\mathcal L$ the operator $Z_j$ decays at a fixed rate. Under $\mathcal L'$ it
does not decay. So equality of the symmetric dynamics does not transfer the
relaxation rate of charged local operators. As for closed chains, one must add the strings.
</content>
</invoke>
<invoke name="Bash">
<parameter name="command">find /tmp/claude-0/s/579111613538/scratchpad/lit-* -name 'report*' -newermt '2027-01-01'; date -u; ls /home/user/TNLean/docs/new-results/length-dependent-fusion.tex; cd /home/user/TNLean && git status --short
## Commensurate to incommensurate transitions

[Chatterjee–Aksoy–Wen](https://arxiv.org/abs/2405.05331), in the section on the incommensurate phase of
the self-dual Ising chain, conjecture that a transition between a
commensurate and an incommensurate phase must have $z>1$.

**Generic free fermions.** Let $h(k,\lambda)$ be the Hermitian symbol of a translation-invariant free-fermion chain of
finite range, analytic in $\lambda$. Suppose the real zeros of $D=\det h$ do not move for
$\lambda<0$ and some of them move for $\lambda>0$. Then $D(\cdot,0)$ has a real zero of order at least two.
If only one band vanishes there, its velocity is zero and $z\ge2$.

*Proof.* Near a simple zero of $D(\cdot,0)$ there is exactly one zero for small $\lambda$, it is real because $D$ is
real on real $k$, and it is analytic in $\lambda$. If it is constant for $\lambda<0$ it is constant. By
compactness every zero for small $\lambda$ is near one at $\lambda=0$. So a moving zero comes from a
multiple one. If one band $\epsilon$ vanishes at $k_0$ then $D=\epsilon\cdot(\text{nonzero})$ and
$\epsilon$ has a zero of order at least two. ∎

**A fine-tuned exception.** The remaining case is a crossing of two bands. Take

$$
 h(k,\lambda)=\sin k\thinspace \sigma^z+(\lambda+1-\cos k)\thinspace \sigma^x+(\lambda+\lambda^2).
$$

Near $k=0$ one has $D=(\lambda+\lambda^2)^2-\lambda^2-k^2+\dots=2\lambda^3-k^2+\dots$. For $\lambda<0$
the chain is gapped. For $\lambda>0$ it has Fermi points at $\pm\sqrt2\thinspace \lambda^{3/2}$, which move. At
$\lambda=0$ the dispersion is linear, so $z=1$. This path crosses the tip of a cone, where the mass and the chemical
potential vanish together, and a small change of the path restores $z=2$. The conjecture therefore needs
the words *generic* or *in codimension one*. We have no argument for interacting chains.
