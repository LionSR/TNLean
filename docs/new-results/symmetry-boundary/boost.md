# A position-weighted energy that preserves the ground state

Use the [periodic limit](torus.md), with $K$ in current units.
The density $h_j$ has the sign for which $K$ acts by the commutator
with $-\sum_j h_j$. The formal boost is $B=\sum_j j h_j$.
We will only use commutators on local observables, then a unitary
group on their state representation. The unbounded sum itself is
not assumed to converge on the vacuum.

## First prove stationarity

We claim

$$
                   \omega([B,A])=0\qquad(A\text{ local}).        \tag{1}
$$

Three facts are important. Interval energies have uniformly bounded
variance. The total current is conserved. A low-energy mode with
small nonzero momentum $p$ costs at least a constant times $|p|$.
Here momenta are for a single strand.

**Variance.** Write $e$ for the limiting ground energy per term of
$-\sum h_j$ before subtraction. The periodic ground energies are
$Le+O(1)$ by [the row argument](rows.md). Indeed $m_L=r^L e^{h_L}$
there, with $h_L$ the analytic scalar of [row normalization](row_scale.md).
Its derivative at zero is bounded by integrating $B_L(t)$ against
the two inward derivative kernels of [the current proof](current.md).
The bound is uniform by the order of vanishing at zero and bounded
tails. Thus the slope identity gives the stated extensive part and
bounded remainder.

For a string of $n$ consecutive terms the minimum is at least
$ne-C$. Take a minimizing path state at fixed outer heights. It is
a state of $n+1$ steps. Repeat it alternately with its reflection
to form an arbitrarily long cyclic walk. There is one omitted term
of bounded norm per copy. The energy density of this trial state
cannot beat $e$ in the limit. This proves the bound uniformly
over heights.

Cut a large ring into two arcs, omitting one term at each join.
After subtracting their extensive contributions and adding $C$ to
each, the arc Hamiltonians are commuting nonnegative operators.
Their sum applied to the periodic ground vector has bounded norm,
by the two omitted terms and the bounded energy remainder. Each
summand therefore has bounded norm on that vector by simultaneous
diagonalization. Passing to the plane and subtracting the expectation
gives, with $\eta=(h_0-\omega(h_0))\Omega$,

$$
                \sup_n\left\|\sum_{j=0}^{n-1}U^j\eta\right\|<\infty .
$$

**Two sum rules.** Let $\mu(dE,dp)$ be the joint spectral measure
of $\eta$ for $K,U$ and $m_l(dp)=\int E^l\,d\mu(E,p)$.
The variance bound excludes an atom of $m_0$ at zero momentum
and gives $\int |1-e^{ip}|^{-2}dm_0<\infty$ by averaging the
squared geometric sum over $n$ and applying Fatou.

Both $m_1$ and $m_3$ have even trigonometric polynomial densities.
For an odd moment the coefficients are half the expectation of
the double commutator $[h_0,\mathrm{ad}_{-\sum h}^{\,l}(h_j)]$,
up to the convention for the translation index. Indeed commuting
the derivation across the state gives the sum of the coefficient
and its conjugate. They are real since all $h_j$ and the state
are real in the height basis. The commutator vanishes at large
separation. The same first-moment assertion holds for the current
density $j_i=i[h_i,h_{i+1}]$, since conjugation changes both
current factors by a sign.

The first-moment densities of $h$ and $j$ vanish at $p=0$.
Sum their double commutators on a large ring. For $h$ the total
commutes with the Hamiltonian by definition, and for $j$ use
[conservation](current.md). The sums are local and pass to the
limit. By evenness both densities are $O(p^2)$. Moreover
$K\eta$ is, up to a phase, the difference of two adjacent current
vectors, directly by commutation. Hence
$m_3=|1-e^{ip}|^2 m_1^{\,j}=O(p^4)\,dp$.

If the quadratic term of $m_1$ were nonzero, on each sufficiently
small interval $I=[r,2r]$ we would have

$$
       c r^9\le m_1(I)^3\le m_0(I)^2 m_3(I)\le C r^5 m_0(I)^2 .
$$

The middle inequality is Hölder. Thus $m_0(I)\ge c' r^2$ on every
dyadic scale, contradicting the variance integral. This proves
$m_1=O(p^4)\,dp$. By [the energy lower bound](torus.md),
$E\ge a_*|\sin p|$, so $m_0=O(|p|^3)\,dp$ near zero. The excluded
atom matters here.

**Remove the cutoff.** Choose a smooth compactly supported function
$\chi$ equal to one near zero. Put

$$
       B_R=\sum_j j\chi(j/R)(h_j-\omega(h_j)).
$$

The Fourier polynomial of the coefficients is bounded by
$C_l R^2(1+R|p|)^{-l}$ for $|p|\le\pi$, by repeated finite
differences. Thus $\|B_R\Omega\|$ stays bounded, by integration
against $m_0$. Outside every neighborhood of zero momentum the
norm tends to zero. The projection at zero kills these vectors.
They therefore converge weakly to zero. Testing on $A\Omega$ and
$A^*\Omega$ proves (1), since the commutator is eventually exact.

## Evolution by the weighted energy

We record why the formal manipulation with $B$ below is valid.
On local observables conjugate by $e^{-it\sum_{|j|\le N} j h_j}$
and take the norm limit. It suffices to do this first for small
$|t|$. Use the [commutator recursion](propagation.md) starting
at an observable supported in $[-R,R]$. The $m$-step paths of
intersecting terms have total weight bounded, including the time
simplex, by

$$
            C_R (C|t|)^m \binom{R'+m}{m}.
$$

Indeed the first step has boundedly many choices for fixed $R$.
Each later term meets the preceding bond, with at most a fixed
number of choices, and its coefficient is bounded by $C(R'+m)$
at step $m$ for fixed $R'$ depending on $R$. Multiply the stepwise
bounds before dividing by $m!$. Reaching a distant bond needs
linearly many steps. Thus for a uniform small time the error from
truncation is exponentially small in $N$ by Duhamel, even after
multiplication by a fixed power of $N$. The limit automorphisms
extend to all times by the group law and isometry.

The state is invariant. For small time differentiate its expectation
under the cutoff evolution. On the resulting local observable the
full commutator has expectation zero by (1), so only omitted terms
on the boundary remain. Their contribution tends to zero by the
same estimate. Hence there is a strongly continuous unitary group
$W(t)$ fixing $\Omega$. On local vectors its generator in the
convention $W(t)=e^{-itB}$ acts by $[B,A]\Omega$.

For clarity, over such a small time the differences of consecutive
cutoff evolutions of a fixed local observable are exponentially
small and supported on intervals of length $O(N)$. Applying any
fixed number of the commutator sums for $K,B,J$ costs only a fixed
power of $N$. The differentiated cutoff evolution also converges
in these norms, since one can start with the fixed local derivative.
This justifies differentiating the energy and shift expectations
and using the local identities on the evolved vectors. Arbitrarily
long times will only require iterating inequalities on the domain
of $K$.

## The two differential bounds

For a local vector write $\psi_t=W(t)\psi$,
$D(t)=\langle K\rangle_t$, $R(t)=\langle K^2\rangle_t$, where
the brackets denote the quadratic forms on $\psi_t$. Put
$P=(U^2-U^{-2})/(4i)$, the multiplier $\sin(2p)/2$.
On local vectors,

$$
             i[B,K]=J,\qquad [B,U]=K U .
$$

The first follows by pairing neighbors in the commutator of
derivations. The second uses $Uh_jU^{-1}=h_{j-1}$. Constants cancel
because all generators annihilate the vacuum. Consequently

$$
   |D'|\le a_* D,\qquad |R'|\le2a_* R,\qquad
   \frac{d}{dt}\langle P\rangle_t
        =\langle K\cos(2p)\rangle_t\ge D(t)-2R(t)/a_* .          \tag{2}
$$

Use both current bounds in [the periodic limit](torus.md), and
$\sin^2 p\le |\sin p|\le K/a_*$. Integrate the inequalities on
a small time interval. The estimate on $R$ extends $W(t)$ to a
bounded map in graph norm by closedness and density of the core.
The integrated inequalities therefore extend to the domain of $K$.
Iteration gives them for all finite times. This argument avoids
assuming self-adjointness on the algebraic domain of the formal
weighted sum.
