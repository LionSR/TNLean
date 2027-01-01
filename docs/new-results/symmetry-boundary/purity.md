# A simpler test when few levels are present

The [general argument](residual.md) works at any entropy density.
One can use just a literal exterior swap when the interval purity
is large enough. This section records the direct finite-window test
and the reference energy bound also used for [duality](duality.md).

Let $H_r$ be the sum of terms entirely inside $r$ blocked sites of
the symmetric chain $B$. Count levels $M_r(W)$ through
$\min H_r+W$, with multiplicities, on the direct sum of the simple
blocks of $B([1,r])$, one copy each. Work in the same blocking and
with the same state as in [the general result](residual.md).

## Why few levels imply large enough purity

Let $J_0$ bound the sum of term norms meeting any one blocked site.
The ground-state expectation of $H_r$ is at most $\min H_r+C$ with
$C$ independent of $r$. To see this, surround the interval with one
site at each end. In each total simple sector of the enlarged interval
choose a vector with the interior in a minimizing block. In
$\mathcal C$ one can always do this. For interior simple $a$ and total
simple $b$, take a left cap containing $b\bar a$ as a subobject
of copies of the site, and the unit on the right. Equivalently choose
one simple summand $c\subset b\bar a$ with $b\subset ca$.
Reset each total block to such a vector. The Kraus operators $v_i$
are local in $B$ with $\sum v_i^*v_i=1$. Ground-state positivity
$\sum\omega(v_i^*[\mathcal H,v_i])\ge0$ compares the two energies.
Off the interior only terms meeting the caps or crossing a boundary
can change. Twice their summed norm works as $C$.

Take $W=2C+1$. The energy projection through $\min H_r+W$ has weight
at least $1/2$. On the direct sum of simple blocks of $D$ it has
rank at most $c M_r(W)$ for a fixed $c$. Indeed a simple $a$ of
$\mathcal C$ is replaced by the fixed object $a A$, regardless of
the interval length. Cauchy–Schwarz gives purity at least
$1/(4c M_r(W))$. Likewise the purity on $D$ is at least that on
$B$ divided by a fixed constant, by partial trace over these same
bounded multiplicities. With the [swap bound](swap.md) a subexponential count along any subsequence at this
one width rules out every positive residual threshold. No exact tensor description of the ground state is used.
