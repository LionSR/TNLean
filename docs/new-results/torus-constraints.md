# One local test on two periodic squares

To compare two ground states, we want to recognize the first
state by tests that also make sense on the second square. Simply
checking the original interaction terms can fail. Even when the
Hamiltonian has a unique ground state, that vector can fluctuate
strongly under every individual term.

Here is a construction on the original spins. It gives a **finite
comparison criterion**. To apply it one still needs two pairs of
trial vectors with specified local marginals and nonzero overlaps.

## A cancellation on four spins

Use qubits. Let $p=|1\rangle\langle1|$ and let $X$ exchange zero and
one. Take the translated term
$h_j=p_j+\lambda(X_j-X_{j+1})$ in each row. This fits in a
$2\times2$ window. Summing around each periodic row cancels every
$X$. Hence the full Hamiltonian has gap one and the unique ground
state is all zero. Yet
$\|h_j\Omega\|=\sqrt2|\lambda|$.

Keep just three consecutive terms in that row. The four sites carry

$$
 K=p_{j-1}+p_j+p_{j+1}+\lambda(X_{j-1}-X_{j+2}).
$$

The two end terms commute with $h_j$. On the middle sites the
generator is $p_j+p_{j+1}$. Relative to this generator, $p_j$ has
frequency zero and each $X$ in $h_j$ has frequencies $1$ and $-1$.
A filter that keeps zero and removes frequencies of magnitude at
least one returns **exactly** $p_j$. It now kills the ground vector.
The other rows of a square patch commute with this calculation.
It works unchanged across a periodic seam.

## 1. Keep the matrix fixed

At every side use the sum of all translates of one Hermitian term
$h$ on a $k\times k$ window, with $\|h\|\le J$. Write $u_j=E_j/j^2$
for the ground energy per anchor on side $j$. The unique ground
line implies $\langle h_x\rangle=u_j$ at every anchor. A possible
momentum phase of the ket cancels here.

Fix a gap lower bound $\Delta>0$. Use the
[QICLean frequency cutoff](https://github.com/LionSR/QICLean/blob/b377c35bc73a54198eeb635bb6d02d31f84430dd/QICLean/Analysis/FilterFunction/Cutoff.lean)
with $p=1$. The multiplier is
$\exp(1-1/(1-(\omega/\Delta)^2))$ inside $|\omega|<\Delta$ and zero
outside. Let $f$ be its time kernel. Put

$$
 F_K(A)=\int f(t)e^{itK} A e^{-itK}\,dt .
$$

For a displacement budget $d$, take a square of side $2d+k$.
Sum all translates of $h$ fitting in this open patch to obtain
$K_x$. The middle translate has anchor $x$. Set

$$
 B_x(e)=F_{K_x}(h_x)-eI,\qquad
 a_x(e)=\frac{|B_x(e)|}{c_*},\qquad
 c_*=\max(1,J(\|f\|_1+1)).
$$

For every $|e|\le J$ the probe $a_x(e)$ is a positive contraction.
This is one matrix computed in the patch. Placement preserves
exponentials, integrals and positive square roots. We can put
this same matrix into a square or rectangle of any size that fits
the patch, including systems with extra spectator registers.

**Cost of cutting.** Each term has diameter at most $k$ and at most
$k^2$ sites, with incident strength at most $k^2J$. If $(l+2)k\le d$
then a chain with $l$ propagation steps misses the removed terms.
The [factorial propagation bound](https://github.com/LionSR/QICLean/blob/b377c35bc73a54198eeb635bb6d02d31f84430dd/QICLean/ManyBody/Dynamics/FactorialPropagation.lean)
bounds the difference of the two evolutions by
$2\|h_x\|\min(1,\exp(v|t|-l))$. Integrating against the kernel gives

$$
 \|F_H(h_x)-F_{K_x}(h_x)\|\le \epsilon=CJ e^{-c\sqrt l}.
$$

The constants work for all squares. We only need a gap for the
original periodic Hamiltonians. The open patches can be gapless.

## 2. Use the center from the other square

On side $n$, choose $e=u_n$. The gap and the frequency cutoff give
$F_{H_n}(h_x)\Omega_n=u_n\Omega_n$. Therefore
$\|a_x(u_n)\Omega_n\|\le\epsilon/c_*$ since
$\||B|v\|=\|Bv\|$. A state matching this patch to trace norm error
$\mu$ pays at most $\epsilon/c_*+\mu$ in expectation.

Now take the larger side $N$ with **the same center** $u_n$.
Linearity and $F_{H_N}(H_N)=H_N$ show that the full filters sum to
$H_N$. The norm error costs at most $N^2\epsilon$ in operator order.
Use $B_x(e)\le |B_x(e)|$ and the gap on side $N$. In the other
direction use just $H_n\ge E_n I$. With

$$
 \kappa=N^2/n^2,\quad z=N^2(u_N-u_n)/c_*,
 \quad \beta_j=j^2\epsilon/c_*,\quad \gamma=\Delta/c_*
$$

we obtain both signed inequalities

$$
 \gamma(I-P_N)\le\sum_x a_x(u_n)+(\beta_N-z)I,\qquad
 (-z/\kappa-\beta_n)I\le\sum_x a'_x(u_N).
$$

Here $P_N$ projects onto the physical ground state and permits every
spectator state. These inequalities do not require that $z$ be small
or that it have a known sign.

## 3. What suffices to compare the two sizes

A chart matches the source on each designated patch of a trial
system. In the forward pair the source is side $n$ and the system has
side $N$. In the reverse pair the roles are exchanged.

Put $g=2(d+k)$ and $D_0=(2g+1)^2$. More distant probes commute,
so each probe fails to commute with at most $D_0$ others. For
$t\ge1$ rounds use a coordinate that changes by at most the sup
distance, for example distance from a seam. Require the bra to
match for coordinates below $b+2t(D_0+1)g$ and the ket for
coordinates at least $b$. Each pair may have its own coordinate,
threshold and spectators. The bra has norm at most one and the
ket norm one. Only one patch at a time must be matched to error
$\mu$. The [ordered sweep argument](torus-sweep.md) now applies with

$$
 E=(D_0+1)^2/t,\qquad
 \delta_j=\sqrt{2t j^2(\epsilon/c_*+\mu)},\qquad
 \tau=\sqrt{[E+\beta_N+\kappa(\beta_n+E/(r')^2)]/\gamma}.
$$

Suppose the reverse overlap is at least $r'+2\delta_n$ and
the forward overlap at least $r+2\delta_N+\tau$, where $r,r'>0$.
Let the forward ket match the chosen labelled test to error $\mu$
and also match a rectangular buffer of clearance $s$ around it
missing the left probe supports. At bounded $n/s$,
[transferred information](torus-information.md) and the sweep yield

$$
 \nu=L e^{-as}+12\sqrt{\mu/2}(1+n^2\log q),\qquad
 \|\rho_N-\rho_n\|_1\le
 \frac{4(\tau+\delta_N)+\sqrt{2\nu}}{r^2}+\mu.
$$

For fixed $k$ and fixed size ratio, taking $l$ of order $n^{1/32}$,
$d=(l+2)k$ and $t=l^8$ uses width $O(l^{11})$. With fixed surviving
overlaps, macroscopic clearance and superpolynomially small matching
errors this would give $O(l^{-2})$. Producing the two sets of charts
with these overlaps is a separate problem. This criterion alone
does not establish convergence of periodic ground states.

## Proof map

Build `TNLean.PEPS.Approximation.TorusConstraints.Squares`.
All names below are in `TNLean.PEPS.TorusConstraints`.

| Mathematical step | Lean declarations |
| --- | --- |
| Fixed model and its symmetries | `density_ground`, `density_eq`, `strip_input` |
| Open patch inside the torus | `anchors_cover`, `place_generator`, `place_probe`, `torusTest_eq` |
| One uniform cut estimate | `discarded_far`, `dynamics`, `two_filters`, `uniform` |
| Source and rectangular costs | `norm_probe`, `Accurate.source`, `Accurate.rectangle` |
| Target spectrum and spectators | `sum_probes`, `Accurate.placed_forward`, `Accurate.placed_reverse`, `exchange_shift` |
| Geometry supplies the experiments | `read_degree`, `read_range`, `Charts.experiment` |
| Compare original ground states | `Charts.controls`, `read_marginals`, `compare`, `two_squares` |
