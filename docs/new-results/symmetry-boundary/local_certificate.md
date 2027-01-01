# A finite test using the symmetric reduced state

How can the obstruction be measured without being able to insert
a charge ending on demand? A failed algebra test has a **finite
local certificate**. It needs the given symmetric state on a
finite interval, the local interaction and marked charge data.
It does not require preparing any of the extended states below.

Fix the setting of [the threshold theorem](classification.md).
For a connected commutative Q-system $B$ in the marked bulk use
$N$ for the symmetric net and $P=|B|$ for its local extension.
The state $\omega$ on $N$ is specified. Write $Y$ for one copy
of the sum of the simple bulk charges and $p$ for the projection
onto the local part of $YB$. These are **known tests** depending
on $B$, with no reference to the unknown absorption algebra $A$.
For a local field $v$ of $Y\otimes_N P$ put
$$
    D_\delta(v)=
       \operatorname{Re}\langle v,\partial v\rangle_P
              -\delta\langle v,(1-p)v\rangle_P .
$$
The real part is the Hermitian part. The commutator derivative
acts on both factors. Every term lies on an interval enlarged by
the interaction range. Use [the open interval data](intervals.md)
and the chosen extension multiplication for these calculations.

## Exactly what is tested

For $\delta>0$ the following conditions are equivalent.

1. $B$ embeds in [the algebra at resolution $\delta$](resolution.md).
2. Some state $\eta$ on $P$ extending $\omega$ satisfies
   $\eta(D_\delta(v))\ge0$ for every local $v$.
3. For every finite interval of allowed preparations, the matrix
   inequalities in condition 2 are feasible using a density matrix
   on the enlarged interval of $P$ with the prescribed symmetric
   marginal.
4. There is no finite list of fields $v_j$ and self-adjoint
   **symmetric** observable $a$ on a common enlarged interval with
   $$
              a\ \ge\ \sum_j D_\delta(v_j),\qquad \omega(a)<0 .  \tag{1}
   $$

For condition 3 one can take an increasing exhaustion by intervals
with a fixed origin. Use one matrix of polarized Hermitian tests
on a basis of all the local fields on that interval, and require
it to be positive semidefinite. This is linear in the trial density
matrix at fixed $\delta$. It is essential to include combinations
of different fields. The local projection is evaluated on free
module fields. A fixed localization and finite frames can be
included in the interval, enlarging it if needed.

## Why the test is complete

An embedding acts on the original Hilbert space by charge endings.
The floor on the complementary summands gives condition 2 by
[the free-module calculation](resolution_limit.md). Conversely
apply that calculation directly to any state in condition 2.
The proof starting at the map $Q$ needs just its restriction to
$N$ and these inequalities. The sum of simple charges suffices,
since the projection is natural under direct sums and the tests
for extra multiplicity copies simply add. The [algebraic
argument](resolution_algebra.md) then gives the embedding with
the required floor. In fact all the test states form a
[finite simplex](test_states.md).

Restriction gives condition 3. Conversely each local candidate
extends to some state of $P$ by positivity of state extension.
The subsets of the compact state space imposing both the local
marginal and the local tests are nested, closed and nonempty.
Their intersection gives condition 2.

Clearly (1) excludes condition 2. For the converse suppose a
finite interval test fails. On the compact set of local states
with the specified marginal, strict violations of individual
field tests form an open cover. Choose a finite subcover with
tests $D_i$. Take all density matrices $\sigma$ of the extended
interval, without restricting the marginal. The compact convex
set of vectors
$$
    \left(\sigma|_N-\omega|_N,\;(\sigma(D_i))_i\right)
$$
misses $\{0\}\times\mathbb R_+^m$. Strict separation gives
$h=h^*\in N$, $\lambda_i\ge0$, $\epsilon>0$ with
$$
          \sigma(h)-\omega(h)+\sum_i\lambda_i\sigma(D_i)
                            \le -\epsilon
$$
for every such $\sigma$. Nonnegativity of the coefficients follows
from the unbounded positive coordinates of the second set.
Consequently $a=(\omega(h)-\epsilon)1-h$ satisfies (1) after
scaling field $i$ by $\sqrt{\lambda_i}$. Decreasing the margin
slightly makes the matrix inequality strict as well. A witness
then tolerates small errors in both local terms and measured
expectations. These are statements at fixed marked local algebras.

## What finite data can and cannot decide

At each size one obtains an upper bound on
$$
 \lambda_B=\sup\left(\{0\}\cup
              \{\delta>0:B\hookrightarrow A_\delta\}\right)
$$
by taking the same supremum with the finite tests. These bounds
decrease to $\lambda_B$ by compactness and monotonicity in
$\delta$, allowing infinity. This gives no general convergence rate.
The largest algebra with $\lambda_B>0$ is the zero-set algebra,
by stabilization at one fixed state. A finite success alone
does not certify its existence.

**Certifying a path obstruction.** Suppose the tracked labels
are initially absent with a promised lower bound $g>0$ to be
maintained. Take $0<\delta<g/M$ with $M$ at least the maximum
sector rank. List the allowed vertices in the [path graph](paths.md)
that can reach a Lagrangian. The starting positive-resolution
algebra is allowed by [the finite length bound](resolution.md).
Its component contains a Lagrangian exactly when **some** vertex
on the list embeds in it. Indeed the embedding is an edge, and
the positive-resolution algebra itself can be used in the reverse
implication. The same holds with the [directed rule](persistent.md)
if the initial soft set is specified and the list is restricted
to vertices with that same tracked soft set. Take $\delta$ small
enough for the initial tracked absences. Reverse steps between
these initial vertices are then permitted.

Thus the graph obstruction holds if and only if each of finitely
many candidates admits a certificate (1). All may be taken on a
single sufficiently large interval. The promised initial charge
floor, count cap, microscopic identification and path conditions
remain part of the statement. In particular this does not certify
a lower spectral bound from a finite sample. Excluding every
candidate obstructs an actual path from the given model. Passing
one full test guarantees only the existence of connected
**representatives** at the corresponding vertices.

## Comparison

[Xu et al., Supplementary Definition 2.4 and Theorem 2.5](https://arxiv.org/abs/2606.03836)
prove a convergent hierarchy for upper bounds on the bulk gap,
using existence of a ground state with their gap property. Their
work already establishes the relevance of finite infeasibility
and the limitations of such searches. Here the marginal on the
symmetric algebra is prescribed. The unknown is a state on a
**specific finite-index extension**, and the bound applies to its
nonlocal charge components. The embedding and path conclusions
use that additional structure. [Chavda et al., §§5.3–5.4](https://arxiv.org/abs/2605.27193)
study algebras of order parameters and their multiplication. Our
test of a threshold asks about spectra in a specified state,
including when there is no neutral gap.
