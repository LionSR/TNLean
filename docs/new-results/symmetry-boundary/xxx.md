# The lowest energy at fixed momentum on a Heisenberg ring

A useful limit of the transfer argument is the spin-$1/2$
antiferromagnetic Heisenberg chain. Its two-row calculation gives
an inequality for **every vector of fixed momentum**. It does not
depend on the completeness of any proposed list of particles.

## Proposed finite-volume theorem

Let $N\ge4$ be even. Take the periodic chain, including the closing
bond, with periodic one-site shift $U$ and

$$
 H_N=\sum_{i\in\mathbb Z/N}
     \left(\mathbf S_i\cdot\mathbf S_{i+1}-\tfrac14\right)
      =\tfrac12\sum_i(P_{i,i+1}-1).
$$

Here $P$ exchanges the two spins. For $p\in(2\pi/N)\mathbb Z$
write $E_N(p)$ for the bottom in the entire $U=e^{ip}$ sector.
The following paper argument gives an absolute constant $C$ such
that

$$
   \boxed{\quad\left| E_N(p)+N\log2-\frac{\pi}{2}|\sin p|\right|
                 \le C/N \quad\text{uniformly in }p.\quad}         \tag{1}
$$

In particular $\min H_N=-N\log2+O(1/N)$. One can subtract the
actual ground energy in (1), increasing $C$. Translating the
momentum by the singlet ground momentum $N\pi/2$ leaves $|\sin p|$
unchanged. For every grid momentum except $N\pi/2\bmod 2\pi$
the upper bound is attained to this accuracy in **total spin one**.
At the remaining momentum the trial state has spin zero. This
proves convergence of the bottom along any sequence of grid
momenta tending to $p$, also for the spin-one bottom along sequences
avoiding the exceptional grid point.

The formula itself is classical. In
[des Cloizeaux and Pearson, Phys. Rev. 128, 2131 (1962)](https://doi.org/10.1103/PhysRev.128.2131)
the abstract explicitly distinguishes the spin-one construction
from a proof that no states lie lower. The argument here addresses
the finite-ring limit with a uniform error. It makes no claim of
priority, of a matching upper bound in every individual spin sector,
or of nonzero spectral weight of a particular local spin in the
infinite chain. Convergence of the lowest ring energies alone
would not prove the last assertion.

## Two independent estimates

1. [No state below the curve](xxx_lower.md). Use a transfer row
   interpolating between right and left shifts. Two rows at shifted
   arguments split into the identity and a complementary channel.
   The latter has an explicit norm bound on a complex strip.
   After a scalar correction its eigenvalues give contractive
   analytic functions. The two ends differ by $2|\sin p|$, so their
   slopes, which measure energy, cannot be too small. The estimate
   controls all momenta, magnetizations, total spins and possible
   complex-root states at once.
2. [A state near the curve](xxx_bethe.md). Use real Bethe roots
   with two holes. We prove a bounded error in the cumulative root
   count even at half filling by a short extremum argument with
   the Cauchy kernel. Dressing the energy and using midpoint
   integration gives an $O(1/N)$ error. Put one hole at an extreme
   allowed quantum number and move the other to select the exact
   momentum. We use only the existence of the eigenvalue for each
   required regular solution, with the precise input from
   [Mukhin–Tarasov–Varchenko, §12](https://arxiv.org/abs/0706.0688)
   given in [the finite root calculation](xxx_vector.md).

## A check on four spins

The all-up vector has momentum zero and energy zero. A single down
spin hops left and right with amplitude $1/2$, with diagonal entry
$-1$. Thus its plane waves have energy $\cos p-1$. The nonzero
momenta $\pi/2,\pi,3\pi/2$ give the three triplet energies
$-1,-2,-1$. The two singlets have momenta $0,\pi$ and energies
$-3,-1$ respectively. For example the two nearest-neighbor
singlet coverings are exchanged by translation with a consistent
choice of orientation, and summing the four cup projections on
their span gives eigenvalues $3,1$. Thus one must include the
singlet at zero, while the triplet gives the bottom at the other
three grid points. The theorem does not assert an exact sine curve
at this short length.
